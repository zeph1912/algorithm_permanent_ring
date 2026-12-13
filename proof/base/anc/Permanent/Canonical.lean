import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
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

/-! Canonical construction and pruning, independent of matrix entries.
This file proves the combinatorial invariants in lemmas `prefix`, `safe`,
and `pruned` of permanent-multiscale-v2.tex. -/
namespace Permanent
open Finset

/-- The first `p` leaf indices (numbered from zero) have been covered. -/
def HasPrefix (S : Finset ℕ) (p : ℕ) : Prop := range p ⊆ S

/-- A step covers a nonempty set containing the least uncovered index. -/
def CanonicalStep (S B : Finset ℕ) : Prop :=
  Disjoint S B ∧ ∃ i ∈ B, ∀ j < i, j ∈ S

theorem prefix_step {S B : Finset ℕ} {p : ℕ}
    (hp : HasPrefix S p) (hs : CanonicalStep S B) :
    HasPrefix (S ∪ B) (p + 1) := by
  obtain ⟨hd, i, hi, hleast⟩ := hs
  have hpi : p ≤ i := by
    by_contra h
    have : i ∈ S := hp (mem_range.mpr (by omega))
    exact (disjoint_left.mp hd) this hi
  intro j hj
  have hjp : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases hjS : j ∈ S
  · exact mem_union_left B hjS
  · have hji : j = i := by
      by_contra hne
      exact hjS (hleast j (by omega))
    exact mem_union_right S (hji ▸ hi)

/-- Reachability records marked steps and small-star steps separately.
All chosen sets are fresh; small stars use at most `r` leaves. -/
inductive Reachable (r : ℕ) : Finset ℕ → ℕ → ℕ → Prop
  | initial : Reachable r ∅ 0 0
  | marked {S : Finset ℕ} {m b i : ℕ} : Reachable r S m b →
      CanonicalStep S {i} → Reachable r (S ∪ {i}) (m + 1) b
  | small {S B : Finset ℕ} {m b : ℕ} : Reachable r S m b →
      CanonicalStep S B → B.card ≤ r → Reachable r (S ∪ B) m (b + 1)

/-- Every step extends the covered prefix by at least one leaf. -/
theorem reachable_prefix {r m b : ℕ} {S : Finset ℕ}
    (h : Reachable r S m b) : HasPrefix S (m + b) := by
  induction h with
  | initial => simp [HasPrefix]
  | marked h hs ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (prefix_step ih hs)
  | small h hs hb ih => simpa [Nat.add_assoc] using (prefix_step ih hs)

/-- Marked steps use exactly one leaf; each small step uses at most `r`. -/
theorem reachable_card {r m b : ℕ} {S : Finset ℕ}
    (h : Reachable r S m b) : m ≤ S.card ∧ S.card ≤ m + r * b := by
  induction h with
  | initial => simp
  | marked h hs ih =>
    rw [card_union_of_disjoint hs.1]
    simp only [card_singleton]
    omega
  | small h hs hb ih =>
    rw [card_union_of_disjoint hs.1]
    constructor
    · omega
    · nlinarith

/-- The ceiling-free form of the paper's prefix inequality:
`s - m ≤ r * (p - m)` with `p = m + b`. -/
theorem reachable_prefix_bound {r m b : ℕ} {S : Finset ℕ}
    (h : Reachable r S m b) :
    HasPrefix S (m + b) ∧ S.card - m ≤ r * b := by
  exact ⟨reachable_prefix h, by have := reachable_card h; omega⟩

/-- Safe pruning, expressed with arbitrary finite cutoff and future-star
index sets. Each future star supplies at most its number of leaves. -/
theorem safe_pruning {ι τ : Type*} [Fintype ι] [Fintype τ]
    (β a : ι → ℕ) (supplies : τ → ι → ℕ) (leaves : τ → ℕ)
    (q Q unused k : ℕ)
    (hβ : ∑ j, β j = k)
    (htests : ∀ j, a j ≤ (∑ t, supplies t j) + q)
    (hmass : ∀ t, ∑ j, β j * supplies t j ≤ leaves t)
    (hleaves : ∑ t, leaves t ≤ unused) (hq : q ≤ Q) :
    ∑ j, β j * a j ≤ unused + k * Q := by
  calc
    ∑ j, β j * a j ≤ ∑ j, β j * ((∑ t, supplies t j) + q) :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (htests j)
    _ = (∑ t, ∑ j, β j * supplies t j) + k * q := by
      simp_rw [Nat.mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm]
      simp [← sum_mul, hβ]
    _ ≤ (∑ t, leaves t) + k * Q :=
      Nat.add_le_add (sum_le_sum fun t _ => hmass t) (Nat.mul_le_mul_left _ hq)
    _ ≤ unused + k * Q := Nat.add_le_add_right hleaves _

/-- The algebraic core of the stronger residual prefix inequality.
Natural subtraction is used only after proving `m ≤ Δ`. -/
theorem pruned_bound (s m b P Δ k : ℕ)
    (hm : m ≤ s) (hleaves : P ≤ s - m) (hsteps : P ≤ k * b)
    (hkeep : s ≤ Δ + P) :
    m ≤ Δ ∧ s - m ≤ (Δ - m) + k * b := by
  constructor
  · omega
  · omega

/-- Combining safe retention with canonical reachability gives a forced
prefix and the residual covered-set bound, without asymptotic notation. -/
theorem reachable_pruned {r m b : ℕ} {S : Finset ℕ}
    (h : Reachable r S m b) (P Δ k : ℕ)
    (hleaves : P ≤ S.card - m) (hsteps : P ≤ k * b)
    (hkeep : S.card ≤ Δ + P) :
    HasPrefix S (m + b) ∧ m ≤ Δ ∧ S.card - m ≤ (Δ - m) + k * b := by
  exact ⟨reachable_prefix h,
    pruned_bound _ _ _ _ _ _ (reachable_card h).1 hleaves hsteps hkeep⟩

/-- State histories tracking their actual decrease in weighted requirements.
Each small star contributes at most its leaf count and at most `k` units. -/
inductive MeasuredReachable (r k : ℕ) : Finset ℕ → ℕ → ℕ → ℕ → Prop
  | initial : MeasuredReachable r k ∅ 0 0 0
  | marked {S : Finset ℕ} {m b P i : ℕ} : MeasuredReachable r k S m b P →
      CanonicalStep S {i} → MeasuredReachable r k (S ∪ {i}) (m + 1) b P
  | small {S B : Finset ℕ} {m b P δ : ℕ} : MeasuredReachable r k S m b P →
      CanonicalStep S B → B.card ≤ r → δ ≤ B.card → δ ≤ k →
      MeasuredReachable r k (S ∪ B) m (b + 1) (P + δ)

theorem measured_invariants {r k m b P : ℕ} {S : Finset ℕ}
    (h : MeasuredReachable r k S m b P) :
    Reachable r S m b ∧ P ≤ S.card - m ∧ P ≤ k * b := by
  induction h with
  | initial => exact ⟨.initial, by simp, by simp⟩
  | marked h hs ih =>
    refine ⟨.marked ih.1 hs, ?_, ih.2.2⟩
    rw [card_union_of_disjoint hs.1]
    simp only [card_singleton]
    omega
  | small h hs hb hδ hk ih =>
    refine ⟨.small ih.1 hs hb, ?_, ?_⟩
    · rw [card_union_of_disjoint hs.1]
      have := (reachable_card ih.1).1
      omega
    · nlinarith [ih.2.2]

/-- The residual invariant with cumulative mass bounds derived from the
history, rather than supplied as extra assumptions. -/
theorem measured_pruned {r k m b P Δ : ℕ} {S : Finset ℕ}
    (h : MeasuredReachable r k S m b P) (hkeep : S.card ≤ Δ + P) :
    HasPrefix S (m + b) ∧ m ≤ Δ ∧ S.card - m ≤ (Δ - m) + k * b := by
  obtain ⟨hr, hl, hs⟩ := measured_invariants h
  exact reachable_pruned hr P Δ k hl hs hkeep

/-- Saturated requirement updates depend only on the current requirement. -/
theorem requirement_update (H h e : ℕ) : (H + 1 - h) - e = H + 1 - (h + e) := by
  omega

/-- The terminal interval is exactly the test on the number of stars. -/
theorem terminal_test (H h q : ℕ) : H + 1 - h ≤ q ↔ H < h + q := by
  omega

end Permanent
