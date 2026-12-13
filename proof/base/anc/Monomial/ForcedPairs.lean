import Mathlib.Order.Partition.Finpartition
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

/-! The singleton/pair counting argument in the key extraction lemma.
The theorem is independent of all polynomial and complexity infrastructure. -/

namespace Monomial

open Finset

variable {α : Type*} [DecidableEq α] {s S : Finset α}

/-- In the extremal block count, forbidding singleton blocks on `S` forces every
block to be either an outside singleton or a pair contained in `S`.
This checks the counting step of `lem:reduction-to-blow-up-matchings-to-mbl`. -/
theorem forced_singletons_and_pairs (P : Finpartition s)
    (hforbid : ∀ x ∈ S, ({x} : Finset α) ∉ P.parts)
    (hcount : 2 * P.parts.card = s.card + (s \ S).card) :
    ∀ I ∈ P.parts,
      (I.card = 1 ∧ Disjoint I S) ∨ (I.card = 2 ∧ I ⊆ S) := by
  classical
  have hinter : ∑ I ∈ P.parts, (I ∩ (s \ S)).card = (s \ S).card := by
    have h := (P.restrict (show s \ S ≤ s from sdiff_subset)).sum_card_parts
    rw [P.sum_restrict (show s \ S ≤ s from sdiff_subset) card rfl] at h
    exact h
  have hlower : ∀ I ∈ P.parts, 2 ≤ I.card + (I ∩ (s \ S)).card := by
    intro I hI
    by_cases hi : I.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hi
      have hx : x ∉ S := fun hx => hforbid x hx hI
      have hxs : x ∈ s := P.subset hI (mem_singleton_self x)
      simp [hxs, hx]
    · have hp := (P.nonempty_of_mem_parts hI).card_pos
      omega
  have htotal : ∑ I ∈ P.parts, (I.card + (I ∩ (s \ S)).card) =
      2 * P.parts.card := by
    rw [sum_add_distrib, P.sum_card_parts, hinter, hcount]
  have heq : ∀ I ∈ P.parts, I.card + (I ∩ (s \ S)).card = 2 := by
    intro I hI
    by_contra hne
    have hlt := sum_lt_sum hlower ⟨I, hI, lt_of_le_of_ne (hlower I hI) (Ne.symm hne)⟩
    rw [htotal] at hlt
    simp [mul_comm] at hlt
  intro I hI
  have hcard := heq I hI
  have hpos := (P.nonempty_of_mem_parts hI).card_pos
  by_cases hi : I.card = 1
  · left
    refine ⟨hi, ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp hi
    exact disjoint_singleton_left.mpr (fun hx => hforbid x hx hI)
  · right
    have hi2 : I.card = 2 := by omega
    refine ⟨hi2, ?_⟩
    have hempty : I ∩ (s \ S) = ∅ := card_eq_zero.mp (by omega)
    intro x hx
    by_contra hxS
    have : x ∈ I ∩ (s \ S) := mem_inter.mpr
      ⟨hx, mem_sdiff.mpr ⟨P.subset hI hx, hxS⟩⟩
    simp [hempty] at this

/-- Every position outside `S` occurs as its own singleton block. -/
theorem outside_singleton_mem (P : Finpartition s)
    (hforbid : ∀ x ∈ S, ({x} : Finset α) ∉ P.parts)
    (hcount : 2 * P.parts.card = s.card + (s \ S).card)
    {x : α} (hxs : x ∈ s) (hxS : x ∉ S) : {x} ∈ P.parts := by
  obtain ⟨I, hI, hxI⟩ := P.exists_mem hxs
  rcases forced_singletons_and_pairs P hforbid hcount I hI with h | h
  · obtain ⟨y, rfl⟩ := card_eq_one.mp h.1
    have hxy : x = y := mem_singleton.mp hxI
    simpa [hxy] using hI
  · exact (hxS (h.2 hxI)).elim

/-- The same statement with the paper's block count `k - W/2` and even `W`. -/
theorem forced_singletons_and_pairs_of_even (P : Finpartition s)
    (hS : S ⊆ s) (hW : Even S.card)
    (hforbid : ∀ x ∈ S, ({x} : Finset α) ∉ P.parts)
    (hdegree : P.parts.card = s.card - S.card / 2) :
    ∀ I ∈ P.parts,
      (I.card = 1 ∧ Disjoint I S) ∨ (I.card = 2 ∧ I ⊆ S) := by
  apply forced_singletons_and_pairs P hforbid
  obtain ⟨w, hw⟩ := hW
  have hle := card_le_card hS
  have hdiff := card_sdiff_of_subset hS
  omega

end Monomial
