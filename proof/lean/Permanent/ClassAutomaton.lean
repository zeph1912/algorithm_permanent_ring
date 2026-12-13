import Permanent.StateCounting
import Permanent.CutoffMass
import Permanent.ABP

/-! Each state retains only covered leaves, endpoint counts and capped
charges. Choice labels are independent of the matrix. Direct stars carry
polynomial weights.
Reachability is structural and includes arbitrary state-label pruning. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

/-- The first successful charge test, parameterized by an ordered set of fees. -/
structure ClassData (n ℓ : ℕ) where
  cutoff : ℕ
  idx : Fin ℓ
  fee : Fin ℓ → ℕ → ℕ
  late : Fin ℓ → ℕ
  budget : Fin ℓ → ℕ
  budgetBound : ∀ s, budget s ≤ 654958*n
  tailFee : ∀ s u, cutoff < u → fee s u = late s

namespace ClassData
variable {n ℓ : ℕ}

def initial (_D : ClassData n ℓ) : State n ℓ :=
  (fun _ => 0, (∅, fun _ => 0))

def keep (D : ClassData n ℓ) (st : State n ℓ) : Prop :=
  (st.2.2 D.idx).val + D.late D.idx * (endpointSupport st.1).card ≤ D.budget D.idx

def advance (D : ClassData n ℓ) (a : Fin ℓ → Fin (654958*n + 2)) (u : ℕ) :
    Fin ℓ → Fin (654958*n + 2) :=
  fun s => ⟨min (D.budget s + 1) ((a s).val + D.fee s u), by
    have := D.budgetBound s
    omega⟩

def accepts (D : ClassData n ℓ) (a : Fin ℓ → Fin (654958*n + 2)) (extra : Fin ℓ → ℕ) : Prop :=
  (a D.idx).val + extra D.idx ≤ D.budget D.idx ∧
    ∀ s < D.idx, D.budget s < (a s).val + extra s

def acceptsCount (D : ClassData n ℓ) (a : Fin ℓ → Fin (654958*n + 2)) (h : ℕ) : Prop :=
  D.accepts a (fun s => D.late s * h)

/-- Bounded small-star choices; marked choices include their row and column. -/
abbrev Choice (D : ClassData n ℓ) :=
  {B : Finset ℕ // B ∈ (range n).powerset.filter (fun B => B.card ≤ D.cutoff)} ⊕
    (Fin n × Fin n)

/-- Charge one direct block, clamping at the first value above each budget. -/
def smallTarget (D : ClassData n ℓ) (st : State n ℓ) (B : Finset ℕ) : State n ℓ :=
  (st.1, (st.2.1 ∪ B, D.advance st.2.2 B.card))

/-- Endpoint increment; the enabledness condition rules out saturation. -/
def markedTarget (_D : ClassData n ℓ) (st : State n ℓ) (i j : Fin n) : State n ℓ :=
  (Function.update st.1 j ⟨min n ((st.1 j).val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩,
    (st.2.1 ∪ {i.val}, st.2.2))

def target (D : ClassData n ℓ) (st : State n ℓ) : D.Choice → State n ℓ
  | .inl B => D.smallTarget st B.val
  | .inr ij => D.markedTarget st ij.1 ij.2

/-- Enabled choices use precisely the least uncovered row. -/
def Enabled (D : ClassData n ℓ) (st : State n ℓ) : D.Choice → Prop
  | .inl B => CanonicalStep st.2.1 B.val
  | .inr ij => CanonicalStep st.2.1 {ij.1.val} ∧ (st.1 ij.2).val < n

/-- Reachability never tests or evaluates the matrix entries. -/
inductive Reachable (D : ClassData n ℓ) (keep : State n ℓ → Prop) : State n ℓ → Prop
  | initial : keep D.initial → Reachable D keep D.initial
  | step {st : State n ℓ} (c : D.Choice) : Reachable D keep st →
      D.Enabled st c → keep (D.target st c) → Reachable D keep (D.target st c)

theorem reachable_kept (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    {st : State n ℓ} (h : D.Reachable keep st) : keep st := by
  cases h with
  | initial hk => exact hk
  | step _ _ _ hk => exact hk

/-- An initial label rejected by pruning has no reachable descendants. -/
theorem reachable_source_kept (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    {st : State n ℓ} (h : D.Reachable keep st) : keep D.initial := by
  induction h with
  | initial hk => exact hk
  | step c hr hen hk ih => exact ih

def markedTotal (_D : ClassData n ℓ) (st : State n ℓ) : ℕ := ∑ j, (st.1 j).val

theorem smallTarget_total (D : ClassData n ℓ) (st : State n ℓ) (B : Finset ℕ) :
    D.markedTotal (D.smallTarget st B) = D.markedTotal st := rfl

theorem markedTarget_total (D : ClassData n ℓ) (st : State n ℓ) (i j : Fin n)
    (hj : (st.1 j).val < n) :
    D.markedTotal (D.markedTarget st i j) = D.markedTotal st + 1 := by
  unfold markedTotal markedTarget
  simp only [Function.update_apply]
  have he : (∑ k : Fin n, if k = j then min n ((st.1 j).val + 1) else (st.1 k).val) =
      (∑ k : Fin n, (st.1 k).val) + 1 := by
    rw [min_eq_right (by omega : (st.1 j).val + 1 ≤ n)]
    calc
      _ = ∑ k : Fin n, ((st.1 k).val + if k = j then 1 else 0) := by
        apply sum_congr rfl
        intro k _
        by_cases hk : k = j <;> simp [hk]
      _ = _ := by rw [sum_add_distrib]; simp
  convert he using 1
  apply sum_congr rfl
  intro k _
  split_ifs <;> rfl

/-- Every concrete automaton history induces a canonical covering history. -/
theorem reachable_history (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    {st : State n ℓ} (h : D.Reachable keep st) :
    st.2.1 ⊆ range n ∧ ∃ b, Permanent.Reachable D.cutoff st.2.1 (D.markedTotal st) b := by
  induction h with
  | initial hk => exact ⟨empty_subset _, 0, by simpa [initial, markedTotal] using
      (Permanent.Reachable.initial (r := D.cutoff))⟩
  | @step st c h hen hk ih =>
    obtain ⟨hSN, b, hb⟩ := ih
    cases c with
    | inl B =>
      have hB := mem_filter.mp B.property
      refine ⟨union_subset hSN (mem_powerset.mp hB.1), b + 1, ?_⟩
      exact Permanent.Reachable.small hb hen hB.2
    | inr ij =>
      obtain ⟨i, j⟩ := ij
      refine ⟨union_subset hSN (singleton_subset_iff.mpr (mem_range.mpr i.isLt)), b, ?_⟩
      rw [target, markedTarget_total D st i j hen.2]
      exact Permanent.Reachable.marked hb hen.1

/-- Only bounded labels are structurally reachable; thus merging produces
an actual finite collection of states. -/
def allStates (_D : ClassData n ℓ) : Finset (State n ℓ) :=
  (univ : Finset (Fin n → Fin (n + 1))).product
    ((range n).powerset.product (univ : Finset (Fin ℓ → Fin (654958*n + 2))))

def states (D : ClassData n ℓ) (keep : State n ℓ → Prop) : Finset (State n ℓ) :=
  D.allStates.filter (D.Reachable keep)

theorem mem_states (D : ClassData n ℓ) (keep : State n ℓ → Prop) (st : State n ℓ) :
    st ∈ D.states keep ↔ D.Reachable keep st := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨?_, h⟩
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_powerset.mpr (D.reachable_history keep h).1, mem_univ _⟩⟩

theorem states_empty_of_source_failed (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (h : ¬ keep D.initial) : D.states keep = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro st hst
  exact h (D.reachable_source_kept keep ((D.mem_states keep st).mp hst))

abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℤ

/-- A row index outside the input range has weight zero; enabled choices
only ever use indices in range. -/
def entry (_D : ClassData n ℓ) (i : ℕ) (j : Fin n) : Poly n :=
  if hi : i < n then MvPolynomial.X (⟨i, hi⟩, j) else 0

def blockCoefficient (B : Finset ℕ) : ℤ :=
  (-1) ^ (B.card - 1) * ((B.card - 1).factorial : ℤ)

def smallWeight (D : ClassData n ℓ) (B : Finset ℕ) : Poly n :=
  MvPolynomial.C (blockCoefficient B) * ∑ j : Fin n, ∏ i ∈ B, D.entry i j

def choiceWeight (D : ClassData n ℓ) : D.Choice → Poly n
  | .inl B => D.smallWeight B.val
  | .inr ij => D.entry ij.1.val ij.2

/-- Every enabled edge increases the number of covered leaves strictly. -/
theorem target_card_increases (D : ClassData n ℓ) (st : State n ℓ) (c : D.Choice)
    (hc : D.Enabled st c) : st.2.1.card < (D.target st c).2.1.card := by
  cases c with
  | inl B =>
    change st.2.1.card < (st.2.1 ∪ B.val).card
    rw [card_union_of_disjoint hc.1]
    obtain ⟨i, hi, _⟩ := hc.2
    have : 0 < B.val.card := card_pos.mpr ⟨i, hi⟩
    omega
  | inr ij =>
    change st.2.1.card < (st.2.1 ∪ {ij.1.val}).card
    rw [card_union_of_disjoint hc.1.1, card_singleton]
    omega

end ClassData
end
end Permanent
