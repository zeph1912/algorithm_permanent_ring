import Permanent.FiniteRelabel
import Mathlib.Logic.Equiv.Fintype

/-! Realize the endpoint counts by actual covered rows. Equality of
endpoint counts will imply equality of continuation values, independently
of which covered row names are chosen as the representatives. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

variable {α β : Type*} [Fintype α] [Fintype β]

structure MarkedRealization (covered : Finset α) (d : β → ℕ) where
  marked : Finset α
  pin : α → β
  subset : marked ⊆ covered
  fibre_card : ∀ j, (marked.filter (fun x => pin x = j)).card = d j

namespace MarkedRealization
variable {covered : Finset α} {d : β → ℕ}

def ground (T : MarkedRealization covered d) : Finset α := (univ \ covered) ∪ T.marked

omit [Fintype β] in
theorem marked_subset_ground (T : MarkedRealization covered d) : T.marked ⊆ T.ground :=
  subset_union_right

omit [Fintype β] in
theorem ground_unmarked (T : MarkedRealization covered d) : T.ground \ T.marked = univ \ covered := by
  ext x
  have hsub := T.subset
  simp only [ground, mem_sdiff, mem_union, mem_univ, true_and]
  constructor
  · intro h
    rcases h.1 with hx | hx
    · exact hx
    · exact False.elim (h.2 hx)
  · intro hx
    exact ⟨Or.inl hx, fun hm => hx (hsub hm)⟩

/-- Enumerating the slots of one endpoint fibre. -/
def slotFibreEquiv (d : β → ℕ) (j : β) :
    {p : (k : β) × Fin (d k) // p.1 = j} ≃ Fin (d j) where
  toFun p := p.property ▸ p.val.2
  invFun k := ⟨⟨j, k⟩, rfl⟩
  left_inv p := by rcases p with ⟨⟨k, a⟩, h⟩; cases h; rfl
  right_inv k := rfl

omit [Fintype α] in
/-- Enough covered rows suffice to realize every prescribed endpoint
count. The unused covered rows are simply absent from the remaining forest. -/
theorem exists_of_total_le [Nonempty β] (covered : Finset α) (d : β → ℕ)
    (hd : (∑ j, d j) ≤ covered.card) : Nonempty (MarkedRealization covered d) := by
  let Slots := (j : β) × Fin (d j)
  have hcard : Fintype.card Slots ≤ covered.card := by simpa [Slots] using hd
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  let pin (x : α) : β := if h : ∃ p : Slots, f p = x then (Classical.choose h).1 else Classical.choice ‹Nonempty β›
  have hpin (p : Slots) : pin (f p) = p.1 := by
    have hx : ∃ q : Slots, f q = f p := ⟨p, rfl⟩
    dsimp only [pin]
    rw [dite_eq_left hx]
    exact congrArg Sigma.fst (f.injective (Classical.choose_spec hx))
  refine ⟨⟨(univ : Finset Slots).map f, pin, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨p, rfl⟩
  · intro j
    rw [filter_map, card_map]
    change ((univ : Finset Slots).filter (fun p => pin (f p) = j)).card = d j
    simp_rw [hpin]
    have hc := Fintype.card_congr (slotFibreEquiv d j)
    simpa [Fintype.card_subtype] using hc

/-- The subtype of marked representatives in one column is its filtered set. -/
def fibreSubtypeEquiv (T : MarkedRealization covered d) (j : β) :
    {x : T.marked // T.pin x.val = j} ≃ (T.marked.filter (fun x => T.pin x = j)) where
  toFun x := ⟨x.val.val, mem_filter.mpr ⟨x.val.property, x.property⟩⟩
  invFun x := ⟨⟨x.val, (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equal fibre counts yield an equivalence of marked sets preserving pins. -/
def markedEquiv (T U : MarkedRealization covered d) : T.marked ≃ U.marked :=
  Equiv.ofFiberEquiv (fun j => Fintype.equivOfCardEq (by
    have hT : Fintype.card {x : T.marked // T.pin x.val = j} = d j := by
      rw [Fintype.card_congr (fibreSubtypeEquiv T j)]
      exact (Fintype.card_coe (T.marked.filter (fun x => T.pin x = j))).trans (T.fibre_card j)
    have hU : Fintype.card {x : U.marked // U.pin x.val = j} = d j := by
      rw [Fintype.card_congr (fibreSubtypeEquiv U j)]
      exact (Fintype.card_coe (U.marked.filter (fun x => U.pin x = j))).trans (U.fibre_card j)
    exact hT.trans hU.symm))

omit [Fintype α] [Fintype β] in
theorem markedEquiv_pin (T U : MarkedRealization covered d) (x : T.marked) :
    U.pin (T.markedEquiv U x).val = T.pin x.val := by
  unfold markedEquiv
  exact Equiv.ofFiberEquiv_map (f := fun x : T.marked => T.pin x.val)
    (g := fun x : U.marked => U.pin x.val) _ x

omit [Fintype α] [Fintype β] in
/-- Extend the marked-set matching within the covered set, then extend
it by the identity on all uncovered rows. -/
theorem exists_matching_perm (T U : MarkedRealization covered d) :
    ∃ e : Equiv.Perm α,
      (∀ x ∉ covered, e x = x) ∧
      (T.marked.map e.toEmbedding = U.marked) ∧
      (∀ x ∈ T.marked, U.pin (e x) = T.pin x) := by
  let f : T.marked → covered := fun x => ⟨x.val, T.subset x.property⟩
  let g : T.marked → covered := fun x => ⟨(T.markedEquiv U x).val, U.subset (T.markedEquiv U x).property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : covered => z.val) h
  have hg : Function.Injective g := by
    intro x y h
    apply (T.markedEquiv U).injective
    apply Subtype.ext
    exact congrArg (fun z : covered => z.val) h
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let e : Equiv.Perm α := p.extendDomain (Equiv.refl covered)
  have he (x : T.marked) : e x.val = (T.markedEquiv U x).val := by
    change p.extendDomain (Equiv.refl covered) x.val = _
    rw [Equiv.Perm.extendDomain_apply_subtype p (Equiv.refl covered) (T.subset x.property)]
    exact congrArg (fun z : covered => z.val) (hp x)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x hx
    exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hx
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      change e x ∈ U.marked
      rw [he ⟨x, hx⟩]
      exact (T.markedEquiv U ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := (T.markedEquiv U).surjective ⟨y, hy⟩
      exact mem_map.mpr ⟨x.val, x.property, (he x).trans (congrArg Subtype.val hx)⟩
  · intro x hx
    rw [he ⟨x, hx⟩]
    exact T.markedEquiv_pin U ⟨x, hx⟩

end MarkedRealization
end
end Permanent
