import Permanent.ClassGraph
import Mathlib.Data.Nat.Choose.Bounds

/-! Polynomial overhead for the actual sparse class graph. These bounds
count edges as well as vertices, and do not require an algorithm for
constructing or evaluating the graph. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

/-- There are polynomially many bounded-size small-star choices. -/
theorem bounded_subset_choices (n r : ℕ) :
    ((range n).powerset.filter fun B => B.card ≤ r).card ≤ (r + 1) * (n + 1) ^ r := by
  have hsub : ((range n).powerset.filter fun B => B.card ≤ r) ⊆
      (range (r + 1)).biUnion (fun k => (range n).powersetCard k) := by
    intro B hB
    obtain ⟨hBN, hsize⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨B.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hBN, rfl⟩⟩
  calc
    _ ≤ ((range (r + 1)).biUnion fun k => (range n).powersetCard k).card := card_le_card hsub
    _ ≤ ∑ k ∈ range (r + 1), ((range n).powersetCard k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (r + 1), (n + 1) ^ r := by
      apply sum_le_sum
      intro k hk
      rw [card_powersetCard, card_range]
      calc
        n.choose k ≤ n ^ k := Nat.choose_le_pow _ _
        _ ≤ (n + 1) ^ k := pow_le_pow_left' (Nat.le_succ n) _
        _ ≤ (n + 1) ^ r := pow_le_pow_right' (by omega) (by have := mem_range.mp hk; omega)
    _ = _ := by simp

namespace ClassData
variable {n ℓ : ℕ}

theorem choice_card_le (D : ClassData n ℓ) :
    Fintype.card D.Choice ≤ (D.cutoff + 1) * (n + 1) ^ D.cutoff + n ^ 2 := by
  have h := bounded_subset_choices n D.cutoff
  simp only [Choice, Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- Size of the concrete polynomial-labelled graph: reachable state count
multiplied by a fixed-degree polynomial in n, plus constant overhead. -/
theorem graph_size_le (D : ClassData n ℓ) (keep : State n ℓ → Prop) :
    Fintype.card (D.Vertex keep) + Fintype.card (D.Edge keep) ≤
      ((D.states keep).card + 1) *
        ((D.cutoff + 1) * (n + 1) ^ D.cutoff + n ^ 2 + 3) := by
  have he := D.edge_card_le keep
  have hc := D.choice_card_le
  rw [D.vertex_card keep]
  nlinarith

end ClassData
end
end Permanent
