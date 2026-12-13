import Permanent.Counting
import Permanent.Canonical
import Mathlib.Data.Nat.Find

/-! The complete prefix-constrained subset estimate (`lem:subset`).
We cover the family by all possible forced prefix lengths. Unlike the
paper's disjoint first-missing-element decomposition, this cover need not
require the next leaf to be missing; the same N+1 bound still applies. -/
namespace Permanent
open Finset

/-- Sets contained in `[0,N)` with a specified forced prefix. -/
def prefixSlice (N B k p : ℕ) : Finset (Finset ℕ) :=
  (range N).powerset.filter fun S => range p ⊆ S ∧ S.card ≤ B + k * p

/-- Removing a fixed prefix is injective on sets containing it. -/
theorem strip_prefix_injective (P S T : Finset ℕ)
    (hS : P ⊆ S) (hT : P ⊆ T) (h : S \ P = T \ P) : S = T := by
  ext x
  by_cases hx : x ∈ P
  · exact iff_of_true (hS hx) (hT hx)
  · have he := Finset.ext_iff.mp h x
    simpa [hx] using he

/-- The remaining leaves form a small subset of the remaining ground set. -/
theorem prefix_slice_card_le (N B k p : ℕ) (_hp : p ≤ N) (hk : 1 ≤ k) :
    (prefixSlice N B k p).card ≤
      (((range N \ range p).powerset).filter fun T => T.card ≤ B + (k - 1) * p).card := by
  apply card_le_card_of_injOn (fun S : Finset ℕ => S \ range p)
  · intro S hS
    obtain ⟨hSN, hprefix, hsize⟩ := mem_filter.mp hS
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      exact sdiff_subset_sdiff (mem_powerset.mp hSN) (Subset.refl _)
    · rw [card_sdiff_of_subset hprefix, card_range]
      have hkp : k * p = p + (k - 1) * p := by
        have := Nat.sub_add_cancel hk
        nlinarith
      omega
  · intro S hS T hT he
    exact strip_prefix_injective _ _ _ (mem_filter.mp hS).2.1
      (mem_filter.mp hT).2.1 he

/-- The analytic bound for one prefix, before eliminating its length. -/
theorem prefix_slice_bound (N B k p : ℕ) (hp : p ≤ N) (hk : 1 ≤ k)
    (c : ℝ) (hc : 1 < c) (hc2 : c < 2) :
    ((prefixSlice N B k p).card : ℝ) ≤
      c ^ (N - p) / (c - 1) ^ (B + (k - 1) * p) := by
  have hcard : (range N \ range p).card = N - p := by
    rw [card_sdiff_of_subset (range_mono hp), card_range, card_range]
  calc
    ((prefixSlice N B k p).card : ℝ) ≤
        ((((range N \ range p).powerset).filter
          fun T => T.card ≤ B + (k - 1) * p).card : ℝ) := by
      exact_mod_cast prefix_slice_card_le N B k p hp hk
    _ ≤ (1 + (c - 1)) ^ (range N \ range p).card /
        (c - 1) ^ (B + (k - 1) * p) :=
      small_subsets_bound _ _ _ (by linarith) (by linarith)
    _ = _ := by rw [hcard]; congr 2; ring

/-- The growth condition absorbs all dependence on the prefix length. -/
theorem prefix_rate_bound (N B k p : ℕ) (hp : p ≤ N)
    (c : ℝ) (hc : 1 < c) (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) :
    c ^ (N - p) / (c - 1) ^ (B + (k - 1) * p) ≤
      c ^ N / (c - 1) ^ B := by
  have ht : 0 < c - 1 := by linarith
  have hcp : 0 ≤ c ^ (N - p) := pow_nonneg (by linarith) _
  have htp : 0 ≤ (c - 1) ^ B := pow_nonneg ht.le _
  have hh : 1 ≤ c ^ p * (c - 1) ^ ((k - 1) * p) := by
    have hh := one_le_pow₀ hroot (n := p)
    simpa [mul_pow, pow_mul] using hh
  apply (div_le_div_iff₀ (pow_pos ht _) (pow_pos ht _)).2
  calc
    c ^ (N - p) * (c - 1) ^ B ≤
        (c ^ (N - p) * (c - 1) ^ B) *
          (c ^ p * (c - 1) ^ ((k - 1) * p)) :=
      le_mul_of_one_le_right (mul_nonneg hcp htp) hh
    _ = c ^ N * (c - 1) ^ (B + (k - 1) * p) := by
      have hN : c ^ N = c ^ (N - p) * c ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hp]
      rw [hN, pow_add]
      ring

/-- Prefix length, truncated at the size of the ground set. -/
def coveredPrefix (N : ℕ) (S : Finset ℕ) : ℕ :=
  Nat.findGreatest (fun p => range p ⊆ S) N

theorem coveredPrefix_le (N : ℕ) (S : Finset ℕ) : coveredPrefix N S ≤ N :=
  Nat.findGreatest_le _

theorem coveredPrefix_subset (N : ℕ) (S : Finset ℕ) : range (coveredPrefix N S) ⊆ S :=
  Nat.findGreatest_spec (P := fun p => range p ⊆ S) (m := 0)
    (Nat.zero_le N) (by simp)

/-- Exactly the family counted in the paper's prefix-constrained lemma. -/
def prefixConstrained (N B k : ℕ) : Finset (Finset ℕ) :=
  (range N).powerset.filter fun S => S.card ≤ B + k * coveredPrefix N S

theorem prefixConstrained_covered (N B k : ℕ) :
    prefixConstrained N B k ⊆ (range (N + 1)).biUnion (prefixSlice N B k) := by
  intro S hS
  obtain ⟨hSN, hsize⟩ := mem_filter.mp hS
  apply mem_biUnion.mpr
  refine ⟨coveredPrefix N S, mem_range.mpr (by have := coveredPrefix_le N S; omega), ?_⟩
  exact mem_filter.mpr ⟨hSN, coveredPrefix_subset N S, hsize⟩

/-- `lem:subset`, with t=c-1 and a natural power in the denominator. -/
theorem prefix_constrained_bound (N B k : ℕ) (hk : 1 ≤ k)
    (c : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) :
    ((prefixConstrained N B k).card : ℝ) ≤
      (N + 1 : ℝ) * c ^ N / (c - 1) ^ B := by
  calc
    ((prefixConstrained N B k).card : ℝ) ≤
        (((range (N + 1)).biUnion (prefixSlice N B k)).card : ℝ) := by
      exact_mod_cast card_le_card (prefixConstrained_covered N B k)
    _ ≤ ∑ p ∈ range (N + 1), ((prefixSlice N B k p).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ range (N + 1), c ^ N / (c - 1) ^ B := by
      apply sum_le_sum
      intro p hp
      have hpN : p ≤ N := by have := mem_range.mp hp; omega
      exact (prefix_slice_bound N B k p hpN hk c hc hc2).trans
        (prefix_rate_bound N B k p hpN c hc hroot)
    _ = _ := by simp; ring

end Permanent
