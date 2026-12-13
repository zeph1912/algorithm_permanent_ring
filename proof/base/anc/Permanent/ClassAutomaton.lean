import Permanent.StateCounting
import Permanent.CutoffMass
import Permanent.ABP

/-! The actual merged state transitions of Section 3. Each state retains
only covered leaves, endpoint counts, and saturated requirements. Choice
labels are independent of the matrix; small stars carry polynomial weights.
Reachability is structural and includes arbitrary state-label pruning. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

/-- Fixed cutoff data for one class, at a given matrix dimension. -/
structure ClassData (n ℓ : ℕ) where
  cutoff : ℕ
  tests : Fin ℓ → ℕ
  threshold : Fin ℓ → Fin (n + 1)
  maxLarge : ℕ

namespace ClassData
variable {n ℓ : ℕ}

/-- The source label has empty covered set, zero endpoints and H_s+1 requirements. -/
def initial (D : ClassData n ℓ) : State n ℓ :=
  (fun _ => 0, (∅, fun s => ⟨(D.threshold s).val + 1, by
    have := (D.threshold s).isLt; omega⟩))

/-- Bounded small-star choices; marked choices include their row and column. -/
abbrev Choice (D : ClassData n ℓ) :=
  {B : Finset ℕ // B ∈ (range n).powerset.filter (fun B => B.card ≤ D.cutoff)} ⊕
    (Fin n × Fin n)

/-- Saturated requirement update for one chosen small star. -/
def smallTarget (D : ClassData n ℓ) (st : State n ℓ) (B : Finset ℕ) : State n ℓ :=
  (st.1, (st.2.1 ∪ B, fun s =>
    ⟨(st.2.2 s).val - if D.tests s < B.card then 1 else 0,
      (Nat.sub_le _ _).trans_lt (st.2.2 s).isLt⟩))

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

/-- The requirement vector stores exactly H_s+1 minus the number of
already selected small stars exceeding s, with saturation at zero. -/
theorem reachable_requirements (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    {st : State n ℓ} (h : D.Reachable keep st) :
    ∃ hsmall : Fin ℓ → ℕ, ∀ s,
      (st.2.2 s).val = (D.threshold s).val + 1 - hsmall s := by
  induction h with
  | initial hk => exact ⟨fun _ => 0, fun s => by simp [initial]⟩
  | @step st c hr hen hk ih =>
    obtain ⟨hsmall, hh⟩ := ih
    cases c with
    | inl B =>
      refine ⟨fun s => hsmall s + if D.tests s < B.val.card then 1 else 0, ?_⟩
      intro s
      change (st.2.2 s).val - (if D.tests s < B.val.card then 1 else 0) = _
      rw [hh s]
      exact Nat.sub_sub _ _ _
    | inr ij => exact ⟨hsmall, hh⟩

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
    ((range n).powerset.product (univ : Finset (Fin ℓ → Fin (n + 2))))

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

/-- The support restriction alone gives exactly the hypotheses of the
checked early-state counting bound. -/
theorem states_early_admissible (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (hsupport : ∀ st, keep st → (endpointSupport st.1).card ≤ D.maxLarge)
    (st : State n ℓ) (hst : st ∈ D.states keep) : EarlyAdmissible D.cutoff D.maxLarge st := by
  have hr := (D.mem_states keep st).mp hst
  obtain ⟨hSN, b, hb⟩ := D.reachable_history keep hr
  exact ⟨hSN, hsupport st (D.reachable_kept keep hr), b, hb⟩

/-- Concrete early class labels satisfy the full finite vertex-count bound. -/
theorem states_early_bound (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (hsupport : ∀ st, keep st → (endpointSupport st.1).card ≤ D.maxLarge)
    (hr : 1 ≤ D.cutoff) (c z : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (D.cutoff - 1)) (hz : 0 < z) (hz1 : z ≤ 1) :
    ((D.states keep).card : ℝ) ≤ (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) * c ^ n *
      (1 + z / (c - 1)) ^ n / z ^ D.maxLarge :=
  early_state_bound n ℓ D.cutoff D.maxLarge hr (D.states keep)
    (D.states_early_admissible keep hsupport) c z hc hc2 hroot hz hz1

/-- Remaining weighted requirements at a merged vertex. -/
def requirementMass (_D : ClassData n ℓ) (β : Fin ℓ → ℕ) (st : State n ℓ) : ℕ :=
  ∑ s, β s * (st.2.2 s).val

/-- The exact weighted decrease when choosing a small star. -/
def requirementDrop (D : ClassData n ℓ) (β : Fin ℓ → ℕ)
    (st : State n ℓ) (B : Finset ℕ) : ℕ :=
  ∑ s, β s * ((st.2.2 s).val -
    ((st.2.2 s).val - if D.tests s < B.card then 1 else 0))

theorem requirementMass_update (D : ClassData n ℓ) (β : Fin ℓ → ℕ)
    (st : State n ℓ) (B : Finset ℕ) :
    D.requirementMass β st = D.requirementMass β (D.smallTarget st B) +
      D.requirementDrop β st B := by
  unfold requirementMass requirementDrop smallTarget
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  dsimp only
  rw [← Nat.mul_add]
  congr 1
  omega

theorem requirementDrop_le (D : ClassData n ℓ) (β : Fin ℓ → ℕ)
    (st : State n ℓ) (B : Finset ℕ) :
    D.requirementDrop β st B ≤ ∑ s, β s * (if D.tests s < B.card then 1 else 0) := by
  apply sum_le_sum
  intro s _
  apply Nat.mul_le_mul_left
  split_ifs <;> omega

/-- Concrete transitions satisfy the measured-history invariants. -/
theorem reachable_measured (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (β : Fin ℓ → ℕ) (k : ℕ)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ min b k)
    {st : State n ℓ} (h : D.Reachable keep st) :
    ∃ b P, MeasuredReachable D.cutoff k st.2.1 (D.markedTotal st) b P ∧
      P + D.requirementMass β st = D.requirementMass β D.initial := by
  induction h with
  | initial hk => exact ⟨0, 0, by simpa [initial, markedTotal] using
      (MeasuredReachable.initial (r := D.cutoff) (k := k)), by simp⟩
  | @step st c h hen hk ih =>
    obtain ⟨b, P, hb, he⟩ := ih
    cases c with
    | inl B =>
      have hdrop := (D.requirementDrop_le β st B.val).trans (hmass B.val.card)
      have hB := (mem_filter.mp B.property).2
      refine ⟨b + 1, P + D.requirementDrop β st B.val,
        MeasuredReachable.small hb hen hB (hdrop.trans (min_le_left _ _))
          (hdrop.trans (min_le_right _ _)), ?_⟩
      change P + D.requirementDrop β st B.val +
        D.requirementMass β (D.smallTarget st B.val) = _
      have hupdate := D.requirementMass_update β st B.val
      omega
    | inr ij =>
      obtain ⟨i, j⟩ := ij
      refine ⟨b, P, ?_, he⟩
      rw [target, markedTarget_total D st i j hen.2]
      exact MeasuredReachable.marked hb hen.1

/-- The residual source-to-vertex decrease, together with the retention
test, yields exactly the stronger counted state family. -/
theorem states_residual_admissible (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (β : Fin ℓ → ℕ) (k Δ : ℕ)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ min b k)
    (hsupport : ∀ st, keep st → (endpointSupport st.1).card ≤ D.maxLarge)
    (hkeep : ∀ st, keep st → st.2.1.card + D.requirementMass β st ≤
      Δ + D.requirementMass β D.initial)
    (st : State n ℓ) (hst : st ∈ D.states keep) :
    ResidualAdmissible D.cutoff k D.maxLarge Δ st := by
  have hr := (D.mem_states keep st).mp hst
  obtain ⟨hSN, _⟩ := D.reachable_history keep hr
  obtain ⟨b, P, hb, he⟩ := D.reachable_measured keep β k hmass hr
  have hk := D.reachable_kept keep hr
  refine ⟨hSN, hsupport st hk, b, P, hb, ?_⟩
  have hret := hkeep st hk
  omega

/-- The paper's residual test is the same as the algebraic retention test
above when Δ=n+kQ-D0 and the source has enough capacity. -/
theorem residual_keep_equiv (n k Q D0 mass covered : ℕ)
    (hcovered : covered ≤ n) (hsource : D0 ≤ n + k * Q) :
    mass ≤ n - covered + k * Q ↔
      covered + mass ≤ (n + k * Q - D0) + D0 := by
  omega

theorem states_residual_bound (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (β : Fin ℓ → ℕ) (k Δ : ℕ) (hk : 1 ≤ k)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ min b k)
    (hsupport : ∀ st, keep st → (endpointSupport st.1).card ≤ D.maxLarge)
    (hkeep : ∀ st, keep st → st.2.1.card + D.requirementMass β st ≤
      Δ + D.requirementMass β D.initial)
    (c z : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) (hz : 0 < z) (hz1 : z ≤ 1) :
    ((D.states keep).card : ℝ) ≤ (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) * c ^ n *
      (1 + z * (c - 1)) ^ n / ((c - 1) ^ Δ * z ^ D.maxLarge) :=
  residual_state_bound n ℓ D.cutoff k D.maxLarge Δ hk (D.states keep)
    (D.states_residual_admissible keep β k Δ hmass hsupport hkeep) c z hc hc2 hroot hz hz1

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
