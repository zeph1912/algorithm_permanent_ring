import Permanent.PolynomialOverhead
import TerminalBridge
import CompletionDP

/- A single elementary program works simultaneously over every commutative
ring. The explicit degree here charges enumeration of whole direct blocks.
The incremental implementation in the paper has a smaller polynomial cost. -/
namespace Permanent
open Finset
noncomputable section
set_option maxHeartbeats 1500000

private theorem combine (g B F S : ℝ) (hBF : 1 ≤ B*F)
    (hg : g ≤ 2+S) (hs : S ≤ 3*(4*(B*F))) :
    g ≤ 14*(B*F) := by linarith

private theorem boundMetadata (x E : ℝ) (hx : 0 ≤ x) (he : 1 ≤ E) :
    (x+1)^2*(654958*x+2)^3*E ≤ (x+1)^2*(654958^3*(x+1)^3)*E := by
  rw [← mul_pow]
  have : 0 ≤ E := by linarith
  gcongr
  linarith

theorem explicit_abp (n : ℕ) : ∃ G : ABP n,
    (∀ (R : Type) [CommRing R] (A : Fin n → Fin n → R), G.output A = permanent A) ∧
    (G.size : ℝ) ≤ (14 * 40 * 603 * 654958^3 : ℝ) * (n+1:ℝ)^607 *
       (2:ℝ)^((988737/1000000:ℝ)*n) := by
  obtain ⟨G,hcorrect,hsize⟩ := three_policy_abp n
  refine ⟨G,hcorrect,?_⟩
  let E := (2:ℝ)^((988737/1000000:ℝ)*n)
  let B := (n+1:ℝ)^2 * (654958*n+2:ℝ)^3 * E
  let F := 40*((↑(598:ℕ))+5:ℝ)*(n+1:ℝ)^(598+4:ℕ)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hE : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))) hE
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  have hBF := one_le_mul_of_one_le_of_one_le hB hF
  have ht (i : Fin 3) : ((policySize n i + 2 : ℕ):ℝ) ≤ 4*(B*F) := by
    apply bounded_class_term _ _ B F (policy_bound n i) ?_ hB hF
    have hlim : limit i ≤ 598 := by fin_cases i <;> decide
    exact classSizeFactor_bound_real n (limit i) 598 hlim
  have hs : (∑ i : Fin 3, ((policySize n i + 2:ℕ):ℝ)) ≤ 3*(4*(B*F)) := by
    calc
      _ ≤ ∑ _i : Fin 3, 4*(B*F) := sum_le_sum fun i _ => ht i
      _ = _ := by simp
  have hg : (G.size : ℝ) ≤ 2 + ∑ i : Fin 3, ((policySize n i + 2:ℕ):ℝ) := by
    exact_mod_cast hsize
  have hb := boundMetadata (n:ℝ) E hn hE
  calc
    (G.size : ℝ) ≤ 14 * (B*F) := combine _ _ _ _ hBF hg hs
    _ ≤ 14 * (((n+1:ℝ)^2 * ((654958:ℝ)^3 * (n+1:ℝ)^3) * E)*F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (le_trans zero_le_one hF)) (by norm_num)
    _ = _ := by
      have hp : (n+1:ℝ)^607 = (n+1:ℝ)^2 * (n+1:ℝ)^3 * (n+1:ℝ)^(598+4:ℕ) := by
        rw [← pow_add, ← pow_add]
      rw [hp]
      dsimp only [E,F]
      rw [show ((↑(598:ℕ))+5:ℝ) = 603 by norm_num]
      ac_rfl

theorem main_abp : MainABPStatement :=
  ⟨14*40*603*654958^3,607,by positivity,explicit_abp⟩

#print axioms main_abp
#print MainABPStatement
end
end Permanent
