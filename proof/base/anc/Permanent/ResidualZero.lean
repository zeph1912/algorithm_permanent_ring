import Permanent.DirectGraphCorrect

/-! Safe residual pruning as an algebraic zero-continuation identity,
followed by correctness of the actual pruned residual class graph. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

variable {n ℓ : ℕ}

/-- Every accepted forest in a state realization passes the weighted
retention test. Its actual future small blocks fit in the unused rows. -/
theorem accepted_realization_mass_bound (D : ClassData n ℓ) (st : State n ℓ)
    (T : StateRealization st) (hSN : st.2.1 ⊆ range n)
    (β : Fin ℓ → ℕ) (k : ℕ) (hβ : ∑ s, β s = k)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ b)
    (P : Finpartition T.ground) (hc : ClassPartitionValid D P st.2.2)
    (f : Fin n → Fin n) (hv : FiniteMarkedValid D.cutoff P T.marked T.pin f) :
    D.requirementMass β st ≤ n - st.2.1.card + k * D.maxLarge := by
  let F := P.parts.filter (fun B => B.card ≤ D.cutoff)
  have hFdis : (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro B hB C hC hBC
    exact P.disjoint (mem_filter.mp hB).1 (mem_filter.mp hC).1 hBC
  have hFunused : F.biUnion id ⊆ univ \ coveredRows st := by
    intro i hi
    obtain ⟨B, hB, hiB⟩ := mem_biUnion.mp hi
    obtain ⟨hBP, hsmall⟩ := mem_filter.mp hB
    have hd := small_block_disjoint_marks D.cutoff P hBP hsmall T.marked T.pin f hv
    have hg : i ∈ T.ground \ T.marked :=
      mem_sdiff.mpr ⟨P.subset hBP hiB, fun hm => disjoint_left.mp hd hiB hm⟩
    exact T.ground_unmarked ▸ hg
  have hleaves : (∑ B : F, B.val.card) ≤ n - st.2.1.card := by
    rw [sum_coe_sort]
    have he : (F.biUnion id).card = ∑ B ∈ F, B.card := by simpa using card_biUnion hFdis
    rw [← he]
    calc
      _ ≤ (univ \ coveredRows st).card := card_le_card hFunused
      _ = n - st.2.1.card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, coveredRows_card st hSN]
  have hsup (s : Fin ℓ) : (∑ B : F, if D.tests s < B.val.card then 1 else 0) = remainingSmallCount D P s := by
    rw [sum_coe_sort F (fun B : Finset (Fin n) => if D.tests s < B.card then (1 : ℕ) else 0),
      ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    change (F.filter (fun B => D.tests s < B.card)).card = remainingSmallCount D P s
    unfold F remainingSmallCount
    rw [filter_filter]
  apply safe_pruning β (fun s => (st.2.2 s).val)
    (fun B : F => fun s => if D.tests s < B.val.card then 1 else 0)
    (fun B : F => B.val.card) (largeStarCount D.cutoff P) D.maxLarge (n - st.2.1.card) k hβ
  · intro s
    rw [hsup]
    have hh := hc.2 s
    omega
  · intro B
    exact hmass B.val.card
  · exact hleaves
  · exact hc.1

/-- A state failing the residual mass test has zero continuation in every ring. -/
theorem stateContinuation_zero_of_mass {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (A : Fin n → Fin n → R)
    (hSN : st.2.1 ⊆ range n) (β : Fin ℓ → ℕ) (k : ℕ) (hβ : ∑ s, β s = k)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ b)
    (hbad : n + k * D.maxLarge < st.2.1.card + D.requirementMass β st) :
    stateContinuation D st A = 0 := by
  by_cases hr : Nonempty (StateRealization st)
  · let T := Classical.choice hr
    rw [stateContinuation_eq_realization D st T A]
    unfold finiteMarkedClassSum
    apply sum_eq_zero
    intro P _
    by_cases hc : ClassPartitionValid D P st.2.2
    · rw [ite_eq_left hc]
      have hz : finiteMarkedAssignmentSum D.cutoff P T.marked T.pin A = 0 := by
        unfold finiteMarkedAssignmentSum
        apply sum_eq_zero
        intro f _
        apply ite_eq_right
        intro hv
        have hh := accepted_realization_mass_bound D st T hSN β k hβ hmass P hc f hv
        have hs := card_le_card hSN
        simp only [card_range] at hs
        omega
      rw [hz, mul_zero]
    · exact ite_eq_right hc
  · simp [stateContinuation, hr]

namespace ClassData

/-- The pruned residual graph computes its filtered Binet--Minc sum,
including graphs whose source is pruned and whose output is zero. -/
theorem residual_class_graph_correct {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (htests : ∀ s, D.tests s < D.cutoff)
    (β : Fin ℓ → ℕ) (k : ℕ) (hβ : ∑ s, β s = k)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ b)
    (A : Fin n → Fin n → R) :
    D.evaluate A (D.directGraph (D.retainResidual β k)).output =
      ∑ P : CompletionPartition n,
        if largeStarCount D.cutoff P ≤ D.maxLarge ∧
            (∀ s, (D.threshold s).val < largeStarCount (D.tests s) P) then
          starForestWeight A P else 0 := by
  apply (D.direct_graph_correct_of_rejection (D.retainResidual β k) A ?_).trans
    (stateContinuation_source D htests A)
  intro st hr hbad
  obtain ⟨hSN, _⟩ := D.reachable_history (fun _ => True) hr
  by_cases hs : (endpointSupport st.1).card ≤ D.maxLarge
  · have hm : n + k * D.maxLarge < st.2.1.card + D.requirementMass β st := by
      by_contra hh
      exact hbad ⟨hs, by omega⟩
    exact stateContinuation_zero_of_mass D st A hSN β k hβ hmass hm
  · exact stateContinuation_zero_of_support D st A (Nat.lt_of_not_ge hs)

end ClassData
end
end Permanent
