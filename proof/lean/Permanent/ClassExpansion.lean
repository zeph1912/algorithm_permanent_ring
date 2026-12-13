import Permanent.ProgramOperations
import Permanent.DirectCompletion
import Permanent.ClassGraphSize

/-! Elementary-label expansion of every concrete class graph. Terminal
integers and star coefficients use the checked binary Horner gadget. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

/-- A uniform bound for every expanded edge label, including terminal edges. -/
def classLabelSize (n : ℕ) : ℕ := 18 * n * n + 5 * n + 15

theorem natAbs_lt_next_pow {z : ℤ} {m : ℕ} (h : |z| ≤ ((2 ^ m : ℕ) : ℤ)) :
    z.natAbs < 2 ^ (m + 1) := by
  rw [← Int.natCast_natAbs] at h
  have hh : z.natAbs ≤ 2 ^ m := by exact_mod_cast h
  have hp : 0 < 2 ^ m := by positivity
  rw [pow_succ]
  omega

namespace ClassData
variable {n ℓ : ℕ}

theorem entry_realizable (D : ClassData n ℓ) (i : ℕ) (j : Fin n) :
    Realizable (D.entry i j) 3 := by
  unfold entry
  split_ifs with hi
  · exact realizable_variable ⟨i, hi⟩ j
  · exact realizable_zero n

theorem blockCoefficient_abs_bound (B : Finset ℕ) (hB : B ⊆ range n) :
    |blockCoefficient B| ≤ ((2 ^ (2 * n * n) : ℕ) : ℤ) := by
  have hc : B.card ≤ n := by simpa using card_le_card hB
  have he : |blockCoefficient B| = (((B.card - 1).factorial : ℕ) : ℤ) := by
    simp [blockCoefficient, abs_mul, abs_pow]
  rw [he]
  have hn : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  have hf : (B.card - 1).factorial ≤ 2 ^ (2 * n * n) := by
    calc
      _ ≤ n.factorial := Nat.factorial_le (by omega)
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := pow_le_pow_left' hn n
      _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right' (by omega) (by nlinarith)
  exact_mod_cast hf

theorem smallWeight_realizable (D : ClassData n ℓ) (B : Finset ℕ)
    (hB : B ⊆ range n) : Realizable (D.smallWeight B) (classLabelSize n) := by
  have hc : B.card ≤ n := by simpa using card_le_card hB
  have hp (j : Fin n) : Realizable (∏ i ∈ B, D.entry i j) (10 * n + 3) := by
    exact realizable_mono (realizable_finset_prod B (fun i => D.entry i j) 3
      (fun i _ => D.entry_realizable i j)) (by omega)
  have hs := realizable_sum (fun j : Fin n => ∏ i ∈ B, D.entry i j) (10 * n + 3) hp
  have hz := realizable_integer n (blockCoefficient B) (2 * n * n + 1)
    (natAbs_lt_next_pow (blockCoefficient_abs_bound B hB))
  have hh := realizable_mul hz hs
  have he : 4 * (2 * n * n + 1) + 2 + (2 + Fintype.card (Fin n) * (10 * n + 3 + 2)) + 7 = classLabelSize n := by
    simp only [Fintype.card_fin, classLabelSize]
    ring
  rw [he] at hh
  exact hh

theorem directCompletion_realizable (D : ClassData n ℓ)
    (d : Fin n → Fin (n + 1)) (a : Fin ℓ → Fin (654958*n + 2)) :
    Realizable (n := n) (MvPolynomial.C (D.directCompletion d a)) (classLabelSize n) := by
  have hh := realizable_integer n (D.directCompletion d a) (2 * n * n + 1)
    (natAbs_lt_next_pow (directCompletion_abs_two_pow D d a))
  exact realizable_mono hh (by dsimp [classLabelSize]; nlinarith)

theorem graphLabel_realizable (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (e : D.Edge keep) :
    Realizable ((D.directGraph keep).label e) (classLabelSize n) := by
  rcases e with e | (e | e)
  · exact realizable_mono (realizable_one n) (by dsimp [classLabelSize]; omega)
  · change Realizable (D.choiceWeight e.val.2) (classLabelSize n)
    rcases e.val.2 with B | ij
    · exact D.smallWeight_realizable B.val (mem_powerset.mp (mem_filter.mp B.property).1)
    · exact realizable_mono (D.entry_realizable ij.1.val ij.2) (by dsimp [classLabelSize]; omega)
  · exact D.directCompletion_realizable e.val.val.1 e.val.val.2.2

/-- The complete polynomial-weight class graph has an elementary program
with polynomial overhead per retained vertex and choice. -/
theorem directGraph_realizable (D : ClassData n ℓ) (keep : State n ℓ → Prop) :
    Realizable (D.directGraph keep).output
      (((D.states keep).card + 1) *
        ((D.cutoff + 1) * (n + 1) ^ D.cutoff + n ^ 2 + 3) *
        (classLabelSize n + 2)) := by
  have hh := realizable_weighted_output (D.directGraph keep) (classLabelSize n)
    (D.graphLabel_realizable keep)
  apply realizable_mono hh
  have hg := D.graph_size_le keep
  calc
    Fintype.card (D.Vertex keep) + Fintype.card (D.Edge keep) * (classLabelSize n + 2) ≤
        (Fintype.card (D.Vertex keep) + Fintype.card (D.Edge keep)) * (classLabelSize n + 2) := by
      nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ hg

end ClassData
end
end Permanent
