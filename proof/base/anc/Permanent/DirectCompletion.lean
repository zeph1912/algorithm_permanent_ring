import Permanent.StateRealizationTransitions
import Mathlib.Data.Fintype.Powerset

/-! Terminal edges for the nonalgorithmic ABP existence proof. Their labels
are the defining finite integer sums; no precomputation recurrence is used.
A coarse polynomial-bit magnitude bound is sufficient for label expansion. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

/-- The actual integer terminal sum attached to endpoint/requirement data. -/
def ClassData.directCompletion {n ℓ : ℕ} (D : ClassData n ℓ) : ClassData.Completion n ℓ :=
  fun d a => stateContinuation D (d, (range n, a)) (fun _ _ => (1 : ℤ))

theorem binet_coefficient_intCast {α R : Type*} [DecidableEq α] [CommRing R]
    {S : Finset α} (P : Finpartition S) :
    ((Monomial.binetMincCoefficient (R := ℤ) P : ℤ) : R) = Monomial.binetMincCoefficient (R := R) P := by
  simp [Monomial.binetMincCoefficient]

/-- The finite terminal integer specializes to the actual terminal
continuation in every commutative ring. -/
theorem stateContinuation_terminal_cast {n ℓ : ℕ} {R : Type*} [CommRing R]
    (D : ClassData n ℓ) (st : State n ℓ) (hfull : st.2.1 = range n)
    (A : Fin n → Fin n → R) :
    stateContinuation D st A = ((D.directCompletion st.1 st.2.2 : ℤ) : R) := by
  rcases st with ⟨d, S, a⟩
  change S = range n at hfull
  subst S
  by_cases hr : Nonempty (StateRealization (d, (range n, a)))
  · let T := Classical.choice hr
    rw [stateContinuation_terminal D _ T rfl A]
    unfold ClassData.directCompletion
    rw [stateContinuation_terminal D _ T rfl (fun _ _ => (1 : ℤ))]
    simp only [Int.cast_sum]
    apply sum_congr rfl
    intro P _
    split_ifs <;> simp only [Int.cast_zero, binet_coefficient_intCast]
  · simp [stateContinuation, ClassData.directCompletion, hr]

/-- A partition is determined by the function assigning every ambient
row to its block (and assigning the empty block outside its ground set). -/
theorem partition_part_injective {n : ℕ} (S : Finset (Fin n)) :
    Function.Injective (fun P : Finpartition S => fun i : Fin n => P.part i) := by
  intro P Q h
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
    have he : Q.part i = B := (congrFun h i).symm.trans (P.part_eq_of_mem hB hi)
    rw [← he]
    exact (Q.part_mem).mpr (P.subset hB hi)
  · intro hB
    obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hB
    have he : P.part i = B := (congrFun h i).trans (Q.part_eq_of_mem hB hi)
    rw [← he]
    exact (P.part_mem).mpr (Q.subset hB hi)

/-- There are at most 2^(n^2) partitions of any subset of the n rows.
This intentionally coarse bound still has polynomial binary length. -/
theorem subset_partition_card_bound {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (Finpartition S) ≤ 2 ^ (n * n) := by
  have h := Fintype.card_le_of_injective (fun P : Finpartition S => fun i : Fin n => P.part i) (partition_part_injective S)
  simpa [Fintype.card_fun, Fintype.card_finset, ← pow_mul] using h

theorem subset_coefficient_abs_bound {n : ℕ} {S : Finset (Fin n)} (P : Finpartition S) :
    |Monomial.binetMincCoefficient (R := ℤ) P| ≤ (n.factorial : ℤ) := by
  have ha : |Monomial.binetMincCoefficient (R := ℤ) P| =
      ((∏ B ∈ P.parts, (B.card - 1).factorial : ℕ) : ℤ) := by
    simp [Monomial.binetMincCoefficient, abs_mul, abs_pow, Nat.cast_prod]
    positivity
  rw [ha]
  have hsum : (∑ B ∈ P.parts, (B.card - 1)) ≤ n := by
    calc
      _ ≤ ∑ B ∈ P.parts, B.card := sum_le_sum (fun B _ => Nat.sub_le _ _)
      _ = S.card := P.sum_card_parts
      _ ≤ n := card_finset_fin_le S
  have hp : (∏ B ∈ P.parts, (B.card - 1).factorial) ≤
      (∑ B ∈ P.parts, (B.card - 1)).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum P.parts _)
  exact_mod_cast hp.trans (Nat.factorial_le hsum)

/-- A direct terminal integer has polynomially many bits, even without
using the sharper factorial-only bound of the W-polynomial construction. -/
theorem directCompletion_abs_bound {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2)) :
    |D.directCompletion d a| ≤ ((2 ^ (n * n) * n.factorial : ℕ) : ℤ) := by
  unfold ClassData.directCompletion
  by_cases hr : Nonempty (StateRealization (d, (range n, a)))
  · let T := Classical.choice hr
    rw [stateContinuation_terminal D _ T rfl (fun _ _ => (1 : ℤ))]
    calc
      _ ≤ ∑ P : Finpartition T.marked,
          |if (∀ B ∈ P.parts, D.cutoff < B.card) ∧ ConstantOnParts P T.pin ∧
              P.parts.card ≤ D.maxLarge ∧ (∀ s, (a s).val ≤ P.parts.card) then
            Monomial.binetMincCoefficient (R := ℤ) P else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _P : Finpartition T.marked, (n.factorial : ℤ) := by
        apply sum_le_sum
        intro P _
        split_ifs
        · exact subset_coefficient_abs_bound P
        · simp
      _ = (Fintype.card (Finpartition T.marked) : ℤ) * n.factorial := by simp
      _ ≤ (2 ^ (n * n) : ℕ) * (n.factorial : ℤ) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast subset_partition_card_bound T.marked
        · positivity
      _ = _ := by simp
  · simp [stateContinuation, hr]

/-- A simple explicit exponent bounds all terminal-label magnitudes,
ready for a binary constant gadget with polynomially many stages. -/
theorem directCompletion_abs_two_pow {n ℓ : ℕ} (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (n + 2)) :
    |D.directCompletion d a| ≤ ((2 ^ (2 * n * n) : ℕ) : ℤ) := by
  have hn : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  have hf : n.factorial ≤ 2 ^ (n * n) := by
    calc
      n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := pow_le_pow_left' hn n
      _ = _ := (pow_mul _ _ _).symm
  apply (directCompletion_abs_bound D d a).trans
  have hh := Nat.mul_le_mul_left (2 ^ (n * n)) hf
  rw [← pow_add] at hh
  have he : n * n + n * n = 2 * n * n := by ring
  rw [he] at hh
  exact_mod_cast hh

/-- The class graph with directly defined terminal integer labels. -/
def ClassData.directGraph {n ℓ : ℕ} (D : ClassData n ℓ) (keep : State n ℓ → Prop) :=
  D.graph keep D.directCompletion

end
end Permanent
