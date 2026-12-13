import Permanent.MarkedRealization

/-! The continuation value of a merged state is independent of the actual
covered rows used to represent its endpoint counts. All unused rows are
fixed by the matching permutation, preserving their matrix-entry factors. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

namespace MarkedRealization
variable {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    {covered : Finset α} {d : β → ℕ}

theorem continuation_eq {n ℓ : ℕ} (D : ClassData n ℓ)
    (T U : MarkedRealization covered d) (a : Fin ℓ → Fin (654958*n + 2)) (A : α → β → R) :
    finiteMarkedClassSum D T.ground T.marked T.pin a A =
      finiteMarkedClassSum D U.ground U.marked U.pin a A := by
  obtain ⟨e, hfix, hmarked, hpin⟩ := T.exists_matching_perm U
  have hunused : (univ \ covered).map e.toEmbedding = univ \ covered := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := mem_map.mp hy
      have hh := hfix x (mem_sdiff.mp hx).2
      change e x = y at hxy
      have heq : x = y := hh.symm.trans hxy
      exact heq ▸ hx
    · intro hy
      exact mem_map.mpr ⟨y, hy, hfix y (mem_sdiff.mp hy).2⟩
  have hground : T.ground.map e.toEmbedding = U.ground := by
    simp only [ground, map_union, hunused, hmarked]
  have hpins : ∀ y ∈ U.marked, T.pin (e.symm y) = U.pin y := by
    intro y hy
    have hpre : y ∈ T.marked.map e.toEmbedding := hmarked.symm ▸ hy
    obtain ⟨x, hx, hxy⟩ := mem_map.mp hpre
    change e x = y at hxy
    subst y
    simpa using (hpin x hx).symm
  have hentries : ∀ y ∈ U.ground \ U.marked, ∀ j, A (e.symm y) j = A y j := by
    intro y hy j
    have hyu : y ∈ univ \ covered := U.ground_unmarked ▸ hy
    have hh := hfix y (mem_sdiff.mp hyu).2
    have he : e.symm y = y := by
      apply e.injective
      rw [e.apply_symm_apply, hh]
    rw [he]
  have hr := finite_marked_class_relabel D e T.ground T.marked T.pin a A
  rw [hground, hmarked] at hr
  calc
    _ = finiteMarkedClassSum D U.ground U.marked (fun y => T.pin (e.symm y)) a
        (fun y j => A (e.symm y) j) := hr
    _ = finiteMarkedClassSum D U.ground U.marked U.pin a (fun y j => A (e.symm y) j) :=
      finite_marked_class_pin_congr D U.ground U.marked U.marked_subset_ground _ _ hpins a
        (fun y j => A (e.symm y) j)
    _ = _ := finite_marked_class_entry_congr D U.ground U.marked U.pin a _ _ hentries

end MarkedRealization
end
end Permanent
