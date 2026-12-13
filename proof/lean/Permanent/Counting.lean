import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted subset counting, the binomial generating-function step used
in the proof of the prefix-constrained subset estimate. -/
namespace Permanent
open Finset

/-- The generating function for subsets of a finite set. -/
theorem subset_generating {α : Type*} [DecidableEq α] (s : Finset α) (t : ℝ) :
    ∑ u ∈ s.powerset, t ^ u.card = (1 + t) ^ s.card := by
  have h := Finset.prod_add (fun _ : α => t) (fun _ : α => (1 : ℝ)) s
  simpa [add_comm] using h.symm

/-- A binomial lower-tail bound, expressed directly as a count of subsets.
This requires no entropy or approximation to logarithms. -/
theorem small_subsets_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (L : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (((s.powerset.filter fun u => u.card ≤ L).card : ℕ) : ℝ) ≤
      (1 + t) ^ s.card / t ^ L := by
  have htL : 0 < t ^ L := pow_pos ht _
  apply (le_div_iff₀ htL).2
  calc
    ((s.powerset.filter fun u => u.card ≤ L).card : ℝ) * t ^ L =
        ∑ u ∈ s.powerset.filter (fun u => u.card ≤ L), t ^ L := by simp
    _ ≤ ∑ u ∈ s.powerset.filter (fun u => u.card ≤ L), t ^ u.card := by
      apply sum_le_sum
      intro u hu
      exact pow_le_pow_of_le_one ht.le ht1 (mem_filter.mp hu).2
    _ ≤ ∑ u ∈ s.powerset, t ^ u.card := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro u _ _
      positivity
    _ = (1 + t) ^ s.card := subset_generating s t

/-- Summing uniform bounds over possible prefix lengths produces the
polynomial overhead in the prefix-constrained subset estimate. -/
theorem prefix_slices_bound (N : ℕ) (counts : Fin (N + 1) → ℕ) (M : ℝ)
    (h : ∀ p, (counts p : ℝ) ≤ M) :
    (∑ p, (counts p : ℝ)) ≤ (N + 1 : ℝ) * M := by
  calc
    ∑ p, (counts p : ℝ) ≤ ∑ _p : Fin (N + 1), M :=
      sum_le_sum fun p _ => h p
    _ = _ := by simp

end Permanent
