import Permanent.WeightedDAG

/-! Elementary-labelled graphs on arbitrary finite types, and their lossless
conversion to the concrete natural-number-indexed ABP representation. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] instDecidableEqFin

abbrev ElementaryDAG (n : ℕ) (V E : Type*) := WeightedDAG V E (Label n)

namespace ElementaryDAG
variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

def weighted (G : ElementaryDAG n V E) {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) : WeightedDAG V E R where
  source := G.source
  sink := G.sink
  tail := G.tail
  head := G.head
  label := fun e => (G.label e).eval A
  rank := G.rank
  increasing := G.increasing

/-- Compress the supplied natural ranks without adding vertices. -/
def rankIndex (G : ElementaryDAG n V E) (v : V) : ℕ :=
  (univ.filter (fun w => G.rank w < G.rank v)).card

omit [Fintype E] in
theorem rankIndex_lt (G : ElementaryDAG n V E) (v : V) :
    G.rankIndex v < Fintype.card V := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
  intro he
  have hv : v ∈ univ.filter (fun w => G.rank w < G.rank v) := he.symm ▸ mem_univ v
  exact (Nat.lt_irrefl _ (mem_filter.mp hv).2)

omit [Fintype E] in
theorem rankIndex_increasing (G : ElementaryDAG n V E) (e : E) :
    G.rankIndex (G.tail e) < G.rankIndex (G.head e) := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.trans (G.increasing e)⟩
  · intro he
    have hv : G.tail e ∈ univ.filter (fun w => G.rank w < G.rank (G.head e)) :=
      mem_filter.mpr ⟨mem_univ _, G.increasing e⟩
    rw [← he] at hv
    exact Nat.lt_irrefl _ (mem_filter.mp hv).2

/-- Relabel finite vertices/edges by Fin, preserving the number of both. -/
def toABP (G : ElementaryDAG n V E) : ABP n where
  vertices := Fintype.card V
  edges := Fintype.card E
  source := Fintype.equivFin V G.source
  sink := Fintype.equivFin V G.sink
  tail := fun e => Fintype.equivFin V (G.tail ((Fintype.equivFin E).symm e))
  head := fun e => Fintype.equivFin V (G.head ((Fintype.equivFin E).symm e))
  label := fun e => G.label ((Fintype.equivFin E).symm e)
  rank := fun v => ⟨G.rankIndex ((Fintype.equivFin V).symm v), G.rankIndex_lt _⟩
  increasing := fun e => by
    change G.rankIndex ((Fintype.equivFin V).symm (Fintype.equivFin V (G.tail ((Fintype.equivFin E).symm e)))) < _
    simpa only [Equiv.symm_apply_apply] using G.rankIndex_increasing ((Fintype.equivFin E).symm e)

@[simp] theorem toABP_size (G : ElementaryDAG n V E) :
    G.toABP.size = Fintype.card V + Fintype.card E := rfl

/-- Conversion preserves path-sum semantics in every commutative ring. -/
theorem toABP_output (G : ElementaryDAG n V E) {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) : G.toABP.output A = (G.weighted A).output := by
  let H := G.weighted A
  let f : Fin (Fintype.card V) → R := fun v => H.value ((Fintype.equivFin V).symm v)
  have hf (v : Fin (Fintype.card V)) :
      f v = (if v = G.toABP.source then 1 else 0) +
        ∑ e, if G.toABP.head e = v then
          (G.toABP.label e).eval A * f (G.toABP.tail e) else 0 := by
    rw [show f v = H.value ((Fintype.equivFin V).symm v) from rfl, H.value_recurrence]
    congr 1
    · congr 1
      simp only [H, weighted, toABP]
      exact propext (Equiv.symm_apply_eq (Fintype.equivFin V))
    · refine Fintype.sum_equiv (Fintype.equivFin E) _ _ (fun e => ?_)
      simp only [H, weighted, toABP, f, Equiv.symm_apply_apply]
      by_cases h : G.head e = (Fintype.equivFin V).symm v
      · have h' : Fintype.equivFin V (G.head e) = v := by rw [h, Equiv.apply_symm_apply]
        simp only [h, Equiv.apply_symm_apply, ite_true]
      · have h' : ¬Fintype.equivFin V (G.head e) = v := by
          intro hh
          exact h ((Equiv.eq_symm_apply _).mpr hh)
        simp only [h, h', ite_false]
  have hout := G.toABP.output_eq_of_recurrence A f
  have hrec : G.toABP.output A = f G.toABP.sink := by
    apply hout
    intro v
    have hv := hf v
    convert hv using 1
    congr 1
    · split_ifs <;> first | rfl | contradiction
    · apply sum_congr rfl
      intro e _
      split_ifs <;> first | rfl | contradiction
  rw [hrec]
  simp only [f, toABP, Equiv.symm_apply_apply]
  rfl

end ElementaryDAG
end
end Permanent
