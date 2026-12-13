import Permanent.RealizationInvariant

/-! Concrete transformations of marked realizations mirror the merged
state transitions: small blocks remove only unused rows, while marking
moves one unused row into the prescribed endpoint fibre. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

namespace MarkedRealization
variable {α β : Type*} [Fintype α] [Fintype β] {covered : Finset α} {d : β → ℕ}

omit [Fintype α] in
theorem marked_card (T : MarkedRealization covered d) : T.marked.card = ∑ j, d j := by
  have hh : T.marked.card = ∑ j : β, (T.marked.filter fun x => T.pin x = j).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  simpa only [T.fibre_card] using hh

omit [Fintype α] in
theorem total_le_covered (T : MarkedRealization covered d) : (∑ j, d j) ≤ covered.card := by
  rw [← T.marked_card]
  exact card_le_card T.subset

/-- The same marked rows remain valid after covering an unmarked small block. -/
def coverBlock (T : MarkedRealization covered d) (B : Finset α) :
    MarkedRealization (covered ∪ B) d where
  marked := T.marked
  pin := T.pin
  subset := T.subset.trans subset_union_left
  fibre_card := T.fibre_card

omit [Fintype β] in
theorem coverBlock_ground (T : MarkedRealization covered d) (B : Finset α)
    (hB : Disjoint B covered) : (T.coverBlock B).ground = T.ground \ B := by
  have hBM : Disjoint B T.marked := hB.mono_right T.subset
  ext x
  by_cases hxB : x ∈ B
  · have hxM : x ∉ T.marked := fun h => disjoint_left.mp hBM hxB h
    simp [ground, coverBlock, hxB, hxM]
  · simp [ground, coverBlock, hxB]

/-- Natural endpoint counts after one new marked edge. -/
def incrementEndpoint (d : β → ℕ) (j : β) : β → ℕ :=
  fun k => d k + if k = j then 1 else 0

def markRow (T : MarkedRealization covered d) (i : α) (hi : i ∉ covered) (j : β) :
    MarkedRealization (insert i covered) (incrementEndpoint d j) where
  marked := insert i T.marked
  pin := Function.update T.pin i j
  subset := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (T.subset hx)
  fibre_card := by
    intro k
    have hiM : i ∉ T.marked := fun h => hi (T.subset h)
    have he : T.marked.filter (fun x => (Function.update T.pin i j) x = k) =
        T.marked.filter (fun x => T.pin x = k) := by
      apply filter_congr
      intro x hx
      have hxi : x ≠ i := fun hh => hiM (hh ▸ hx)
      simp [hxi]
    rw [filter_insert, he]
    have hii : (Function.update T.pin i j) i = j := by simp
    rw [hii]
    by_cases hjk : j = k
    · rw [ite_eq_left hjk, card_insert_of_notMem (fun h => hiM (mem_filter.mp h).1), T.fibre_card]
      simp [incrementEndpoint, hjk]
    · rw [ite_eq_right hjk, T.fibre_card]
      simp [incrementEndpoint, Ne.symm hjk]

omit [Fintype β] in
theorem markRow_ground (T : MarkedRealization covered d) (i : α) (hi : i ∉ covered) (j : β) :
    (T.markRow i hi j).ground = T.ground := by
  ext x
  by_cases hxi : x = i
  · subst x
    simp [ground, markRow, hi]
  · simp [ground, markRow, hxi]

end MarkedRealization
end
end Permanent
