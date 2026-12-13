import Permanent.RealizationTransitions

/-! A continuation value attached to the actual merged label. Actual
marked representatives are chosen only to define the value, and the
invariance theorem removes any dependence on that choice. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

/-- Convert the stored zero-based natural row set to actual matrix row labels. -/
def coveredRows {n ℓ : ℕ} (st : State n ℓ) : Finset (Fin n) :=
  univ.filter fun i => i.val ∈ st.2.1

@[simp] theorem mem_coveredRows {n ℓ : ℕ} (st : State n ℓ) (i : Fin n) :
    i ∈ coveredRows st ↔ i.val ∈ st.2.1 := by simp [coveredRows]

theorem coveredRows_card {n ℓ : ℕ} (st : State n ℓ) (hSN : st.2.1 ⊆ range n) :
    (coveredRows st).card = st.2.1.card := by
  have he : (coveredRows st).image Fin.val = st.2.1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact (mem_coveredRows st x).mp hx
    · intro hi
      have hin := mem_range.mp (hSN hi)
      exact mem_image.mpr ⟨⟨i, hin⟩, (mem_coveredRows st ⟨i, hin⟩).mpr hi, rfl⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective] at hc
  exact hc

abbrev StateRealization {n ℓ : ℕ} (st : State n ℓ) :=
  MarkedRealization (coveredRows st) (fun j => (st.1 j).val)

/-- The original row and column types agree, so even the empty dimension
has a realization; positive dimensions use the slot-embedding theorem. -/
theorem state_realization_exists {n ℓ : ℕ} (st : State n ℓ)
    (hSN : st.2.1 ⊆ range n) (htotal : (∑ j, (st.1 j).val) ≤ st.2.1.card) :
    Nonempty (StateRealization st) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨⟨∅, id, empty_subset _, ?_⟩⟩
    intro j
    exact Fin.elim0 j
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply MarkedRealization.exists_of_total_le
    rw [coveredRows_card st hSN]
    exact htotal

theorem reachable_state_realization {n ℓ : ℕ} (D : ClassData n ℓ)
    (keep : State n ℓ → Prop) {st : State n ℓ} (h : D.Reachable keep st) :
    Nonempty (StateRealization st) := by
  obtain ⟨hSN, b, hb⟩ := D.reachable_history keep h
  exact state_realization_exists st hSN (reachable_card hb).1

/-- The suffix value depends only on the stored state label. -/
def stateContinuation {n ℓ : ℕ} {R : Type*} [CommRing R] (D : ClassData n ℓ)
    (st : State n ℓ) (A : Fin n → Fin n → R) : R :=
  if h : Nonempty (StateRealization st) then
    let T := Classical.choice h
    finiteMarkedClassSum D T.ground T.marked T.pin st.2.2 A
  else 0

theorem stateContinuation_eq_realization {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (T : StateRealization st) (A : Fin n → Fin n → R) :
    stateContinuation D st A = finiteMarkedClassSum D T.ground T.marked T.pin st.2.2 A := by
  unfold stateContinuation
  rw [dite_eq_left (show Nonempty (StateRealization st) from ⟨T⟩)]
  exact MarkedRealization.continuation_eq D _ T st.2.2 A

/-- The zero-endpoint source is represented by no marked rows at all. -/
def sourceRealization {n ℓ : ℕ} (D : ClassData n ℓ) : StateRealization D.initial where
  marked := ∅
  pin := id
  subset := empty_subset _
  fibre_card := by intro j; simp [ClassData.initial]

theorem sourceRealization_ground {n ℓ : ℕ} (D : ClassData n ℓ) :
    (sourceRealization D).ground = univ := by
  simp [MarkedRealization.ground, sourceRealization, coveredRows, ClassData.initial]

/-- At the source the stored-state continuation is exactly the filtered
Binet--Minc contribution promised for the class. -/
theorem stateContinuation_source {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (htests : ∀ s, D.tests s < D.cutoff) (A : Fin n → Fin n → R) :
    stateContinuation D D.initial A =
      ∑ P : CompletionPartition n,
        if largeStarCount D.cutoff P ≤ D.maxLarge ∧
            (∀ s, (D.threshold s).val < largeStarCount (D.tests s) P) then
          starForestWeight A P else 0 := by
  rw [stateContinuation_eq_realization D D.initial (sourceRealization D) A, sourceRealization_ground]
  change finiteMarkedClassSum D univ ∅ id D.initial.2.2 A = _
  rw [finiteMarkedClassSum_univ, marked_class_source D htests]
  apply sum_congr rfl
  intro P _
  by_cases hp : largeStarCount D.cutoff P ≤ D.maxLarge ∧
      (∀ s, (D.threshold s).val < largeStarCount (D.tests s) P)
  · rw [ite_eq_left hp, ite_eq_left hp]
    unfold starForestWeight
    congr 1
    calc
      (∏ B : P.parts, ∑ j : Fin n, ∏ x : B.val, A x.val j) =
          ∏ B : P.parts, ∑ j : Fin n, ∏ x ∈ B.val, A x j := by
        apply prod_congr rfl
        intro B _
        apply sum_congr rfl
        intro j _
        exact prod_coe_sort B.val (fun x => A x j)
      _ = _ := prod_coe_sort P.parts (fun B => ∑ j : Fin n, ∏ x ∈ B, A x j)
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- At a terminal stored state the only remaining leaves are the marked
representatives, and the continuation is their compatible large-forest sum. -/
theorem stateContinuation_terminal {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (T : StateRealization st)
    (hfull : st.2.1 = range n) (A : Fin n → Fin n → R) :
    stateContinuation D st A =
      ∑ P : Finpartition T.marked,
        if (∀ B ∈ P.parts, D.cutoff < B.card) ∧ ConstantOnParts P T.pin ∧
            P.parts.card ≤ D.maxLarge ∧ (∀ s, (st.2.2 s).val ≤ P.parts.card) then
          Monomial.binetMincCoefficient (R := R) P else 0 := by
  have hc : coveredRows st = univ := by
    ext i
    simp [coveredRows, hfull]
  have hg : T.ground = T.marked := by simp [MarkedRealization.ground, hc]
  rw [stateContinuation_eq_realization D st T A, hg]
  exact finite_marked_class_terminal D T.marked T.pin st.2.2 A

end
end Permanent
