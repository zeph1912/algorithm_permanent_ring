import Permanent.ClassGraph
import Monomial.BinetMinc
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Perm

/-! Terminal integer weights defined as finite sums over large-star
partitions. Their L1 bound is factorial, so the eventual elementary-label
expansion needs only polynomially many bits per integer weight. No
precomputation or algorithmic recurrence is part of these definitions. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

local instance completionDecidableEq (d : ℕ) : DecidableEq (Fin d) :=
  fun a b => Classical.propDecidable (a = b)

/-- Partitions of a finite label set of the prescribed cardinality. -/
abbrev CompletionPartition (d : ℕ) :=
  letI : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a = b)
  Finpartition (univ : Finset (Fin d))

/-- Binet--Minc coefficient for a completion partition. -/
def completionCoefficient {d : ℕ} (P : CompletionPartition d) : ℤ :=
  (-1) ^ (d - P.parts.card) * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℤ)

/-- Summing absolute Binet--Minc coefficients counts all permutations. -/
theorem completion_coefficient_L1 (d : ℕ) :
    ∑ P : CompletionPartition d, |completionCoefficient P| = (d.factorial : ℤ) := by
  have hcoeff : ∀ P : CompletionPartition d,
      |completionCoefficient P| = (Fintype.card (Monomial.BlockCycleData P) : ℤ) := by
    intro P
    rw [Monomial.card_blockCycleData]
    simp [completionCoefficient, abs_mul, abs_pow, Nat.cast_prod]
    positivity
  simp_rw [hcoeff]
  rw [← Nat.cast_sum, ← Fintype.card_sigma]
  have hc := Fintype.card_congr (Monomial.blockCyclesEquivPerm (α := Fin d))
  rw [hc]
  simp [Fintype.card_perm]

/-- A tuple of large-star partitions, one for each occupied right image. -/
abbrev CompletionTuple {n : ℕ} (d : Fin n → Fin (n + 1)) :=
  (j : Fin n) → CompletionPartition (d j).val

def completionStarCount {n : ℕ} {d : Fin n → Fin (n + 1)}
    (P : CompletionTuple d) : ℕ := ∑ j, (P j).parts.card

def validCompletion {n ℓ : ℕ} (D : ClassData n ℓ) (d : Fin n → Fin (n + 1))
    (a : Fin ℓ → Fin (n + 2)) (P : CompletionTuple d) : Prop :=
  (∀ j, ∀ B ∈ (P j).parts, D.cutoff < B.card) ∧
  completionStarCount P ≤ D.maxLarge ∧ ∀ s, (a s).val ≤ completionStarCount P

/-- Every occupied marked image needs a nonempty completion partition;
hence at least one large star. This is the support-pruning justification. -/
theorem completion_support_le {n : ℕ} (d : Fin n → Fin (n + 1))
    (P : CompletionTuple d) : (endpointSupport d).card ≤ completionStarCount P := by
  have hcard : (endpointSupport d).card = ∑ j : Fin n, if d j ≠ 0 then 1 else 0 := by
    simp only [endpointSupport, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : d j = 0 <;> simp [hj]
  rw [hcard]
  apply sum_le_sum
  intro j _
  by_cases hj : d j ≠ 0
  · rw [ite_eq_left hj]
    have hpos : 0 < (d j).val := by
      by_contra hneg
      apply hj
      apply Fin.ext
      change (d j).val = 0
      omega
    obtain ⟨B, hB, _⟩ := (P j).exists_mem (mem_univ (⟨0, hpos⟩ : Fin (d j).val))
    exact card_pos.mpr ⟨B, hB⟩
  · simp [hj]

/-- Accepted completions automatically satisfy the endpoint support bound. -/
theorem valid_completion_support {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2)) (P : CompletionTuple d)
    (h : validCompletion D d a P) : (endpointSupport d).card ≤ D.maxLarge :=
  (completion_support_le d P).trans h.2.1

/-- Disjoint large stars use at least r+1 leaves apiece. -/
theorem large_partition_count_bound (r d : ℕ) (P : CompletionPartition d)
    (hlarge : ∀ B ∈ P.parts, r < B.card) : P.parts.card * (r + 1) ≤ d := by
  calc
    P.parts.card * (r + 1) = ∑ _B ∈ P.parts, (r + 1) := by simp
    _ ≤ ∑ B ∈ P.parts, B.card := by
      apply sum_le_sum
      intro B hB
      have := hlarge B hB
      omega
    _ = d := by simpa using P.sum_card_parts

theorem completion_large_count_bound {n : ℕ} (r : ℕ)
    (d : Fin n → Fin (n + 1)) (P : CompletionTuple d)
    (hlarge : ∀ j, ∀ B ∈ (P j).parts, r < B.card) :
    completionStarCount P * (r + 1) ≤ ∑ j, (d j).val := by
  unfold completionStarCount
  rw [sum_mul]
  exact sum_le_sum fun j _ => large_partition_count_bound r (d j).val (P j) (hlarge j)

/-- The universal residual cap follows from disjointness, rather than
restricting center images to be distinct. -/
theorem completion_residual_cap {n : ℕ} (r : ℕ)
    (d : Fin n → Fin (n + 1)) (P : CompletionTuple d)
    (hlarge : ∀ j, ∀ B ∈ (P j).parts, r < B.card)
    (hd : (∑ j, (d j).val) ≤ n) : completionStarCount P ≤ n / (r + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).2
  exact (completion_large_count_bound r d P hlarge).trans hd

/-- Exact expanded form of the terminal coefficient interval. -/
def ClassData.completion {n ℓ : ℕ} (D : ClassData n ℓ) : ClassData.Completion n ℓ :=
  fun d a => ∑ P : CompletionTuple d,
    if validCompletion D d a P then ∏ j, completionCoefficient (P j) else 0

/-- An endpoint vector rejected by the support test has zero terminal
multiplier, since it admits no accepted completion. -/
theorem completion_zero_of_support {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2))
    (h : D.maxLarge < (endpointSupport d).card) : D.completion d a = 0 := by
  unfold ClassData.completion
  apply sum_eq_zero
  intro P _
  have hn : ¬ validCompletion D d a P := by
    intro hp
    have hh := valid_completion_support D d a P hp
    omega
  rw [ite_eq_right hn]

/-- All completion weights have L1 bounded by the product of digit factorials. -/
theorem completion_abs_le {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2)) :
    |D.completion d a| ≤ (∏ j, ((d j).val).factorial : ℕ) := by
  unfold ClassData.completion
  calc
    |∑ P : CompletionTuple d,
        if validCompletion D d a P then ∏ j, completionCoefficient (P j) else 0| ≤
        ∑ P : CompletionTuple d,
          |if validCompletion D d a P then ∏ j, completionCoefficient (P j) else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ P : CompletionTuple d, ∏ j, |completionCoefficient (P j)| := by
      apply sum_le_sum
      intro P _
      split_ifs
      · rw [abs_prod]
      · simp only [abs_zero]
        positivity
    _ = ∏ j : Fin n, ∑ P : CompletionPartition (d j).val, |completionCoefficient P| := by
      rw [Fintype.prod_sum]
    _ = _ := by simp [completion_coefficient_L1]

/-- Reachable terminal states have total marked count at most n; their
integer completion labels therefore have absolute value at most n!. -/
theorem completion_abs_le_factorial {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2))
    (hd : (∑ j, (d j).val) ≤ n) : |D.completion d a| ≤ (n.factorial : ℤ) := by
  apply (completion_abs_le D d a).trans
  have hp : (∏ j, ((d j).val).factorial) ≤ (∑ j, (d j).val).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum univ _)
  have hn := hp.trans (Nat.factorial_le hd)
  exact_mod_cast hn

/-- The now fully specified class graph uses the actual terminal integer
weights, rather than an unspecified completion function. -/
def ClassData.completedGraph {n ℓ : ℕ} (D : ClassData n ℓ) (keep : State n ℓ → Prop) :=
  D.graph keep D.completion

theorem completed_graph_output {n ℓ : ℕ} (D : ClassData n ℓ)
    (keep : State n ℓ → Prop) :
    (D.completedGraph keep).output = ∑ v : D.Node keep,
      if v.val.2.1 = range n then
        MvPolynomial.C (D.completion v.val.1 v.val.2.2) *
          (D.completedGraph keep).value (.inr (.inl v)) else 0 :=
  D.graph_output_completed keep D.completion

end
end Permanent
