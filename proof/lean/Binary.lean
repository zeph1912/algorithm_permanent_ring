import Permanent.MainTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log

namespace Permanent
open Finset
noncomputable section

/-- The natural representative of the desired answer. -/
def binaryTotal {n : ℕ} (X : Fin n → Fin n → ℕ) :=
  ∑ p : Equiv.Perm (Fin n), ∏ i, X i (p i)

theorem binaryTotal_le {n : ℕ} (X : Fin n → Fin n → ℕ)
    (h : ∀ i j, X i j ≤ 1) : binaryTotal X ≤ n.factorial := by
  calc
    binaryTotal X ≤ ∑ _p : Equiv.Perm (Fin n), (1:ℕ) := by
      apply sum_le_sum
      intro p _
      exact prod_le_one₀ (fun _ _ => Nat.zero_le _) (fun i _ => h i (p i))
    _ = _ := by simp [Fintype.card_perm]

def modulus (n : ℕ) : ℕ := 2^(Nat.log 2 n.factorial + 1)

theorem binary_recovery (n : ℕ) : ∃ G : ABP n,
    (G.size : ℝ) ≤ (14*40*603*654958^3:ℝ)*(n+1:ℝ)^607 *
      (2:ℝ)^((988737/1000000:ℝ)*n) ∧
    ∀ X : Fin n → Fin n → ℕ, (∀ i j, X i j ≤ 1) →
      (G.output (fun i j => (X i j : ZMod (modulus n)))).val = binaryTotal X := by
  obtain ⟨G,hg,hs⟩ := explicit_abp n
  refine ⟨G,hs,?_⟩
  intro X hX
  have ht : binaryTotal X < modulus n :=
    lt_of_le_of_lt (binaryTotal_le X hX) (Nat.lt_pow_succ_log_self (by decide) _)
  have he : permanent (fun i j => (X i j : ZMod (modulus n))) =
      (binaryTotal X : ZMod (modulus n)) := by
    simp [permanent,binaryTotal]
  rw [hg,he]
  exact ZMod.val_natCast_of_lt ht

theorem ring_abp.{u} (n : ℕ) : ∃ G : ABP n,
    (∀ (R : Type u) [CommRing R] (A : Fin n → Fin n → R),
      G.output A = permanent A) ∧
    (G.size : ℝ) ≤ (14*40*603*654958^3:ℝ)*(n+1:ℝ)^607 *
      (2:ℝ)^((988737/1000000:ℝ)*n) := by
  obtain ⟨G,hg,hs⟩ := explicit_abp n
  refine ⟨G,?_,hs⟩
  intro R _ X
  apply correct_in_every_ring
  exact hg _ _

#print axioms binary_recovery
#print axioms ring_abp
end
end Permanent
