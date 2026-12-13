import Permanent.ElementaryDAG

/-! Replace each weighted edge by an elementary gadget, with shared original
vertices. Correctness uses vertex equations and does not enumerate paths. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

namespace WeightedDAG
variable {n : ℕ} {V E R : Type*} [Fintype V] [Fintype E] [CommRing R]
variable {W F : E → Type*} [∀ e, Fintype (W e)] [∀ e, Fintype (F e)]

abbrev ExpandedVertex (V : Type*) {E : Type*} (W : E → Type*) := V ⊕ (Σ e, W e)
abbrev ExpandedEdge {E : Type*} (F : E → Type*) := (Σ e, F e) ⊕ (E ⊕ E)

def expandEdges (G : WeightedDAG V E R) (H : ∀ e, ElementaryDAG n (W e) (F e))
    (B : ℕ) (hB : ∀ e v, (H e).rank v < B) :
    ElementaryDAG n (ExpandedVertex V W) (ExpandedEdge F) where
  source := .inl G.source
  sink := .inl G.sink
  tail := fun c => match c with
    | .inl ⟨e, a⟩ => .inr ⟨e, (H e).tail a⟩
    | .inr (.inl e) => .inl (G.tail e)
    | .inr (.inr e) => .inr ⟨e, (H e).sink⟩
  head := fun c => match c with
    | .inl ⟨e, a⟩ => .inr ⟨e, (H e).head a⟩
    | .inr (.inl e) => .inr ⟨e, (H e).source⟩
    | .inr (.inr e) => .inl (G.head e)
  label := fun c => match c with | .inl ⟨e, a⟩ => (H e).label a | .inr _ => .one
  rank := fun v => match v with
    | .inl v => (B + 1) * G.rank v
    | .inr ⟨e, w⟩ => (B + 1) * G.rank (G.tail e) + (H e).rank w + 1
  increasing := fun c => by
    rcases c with ⟨e, a⟩ | (e | e)
    · dsimp
      have := (H e).increasing a
      omega
    · dsimp
      omega
    · dsimp
      have hh := hB e (H e).sink
      have hi := G.increasing e
      nlinarith

/-- Polynomial overhead counts both internal and connecting edges. -/
theorem expandEdges_size (G : WeightedDAG V E R)
    (H : ∀ e, ElementaryDAG n (W e) (F e)) (B : ℕ) (hB : ∀ e v, (H e).rank v < B) :
    (G.expandEdges H B hB).toABP.size =
      Fintype.card V + (∑ e, (Fintype.card (W e) + Fintype.card (F e) + 2)) := by
  simp only [ElementaryDAG.toABP_size, ExpandedVertex, ExpandedEdge,
    Fintype.card_sum, Fintype.card_sigma, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul]
  ring

theorem expandEdges_size_le (G : WeightedDAG V E R)
    (H : ∀ e, ElementaryDAG n (W e) (F e)) (B L : ℕ)
    (hB : ∀ e v, (H e).rank v < B)
    (hL : ∀ e, Fintype.card (W e) + Fintype.card (F e) ≤ L) :
    (G.expandEdges H B hB).toABP.size ≤ Fintype.card V + Fintype.card E * (L + 2) := by
  rw [G.expandEdges_size]
  gcongr
  calc
    (∑ e, (Fintype.card (W e) + Fintype.card (F e) + 2)) ≤ ∑ _e : E, (L + 2) :=
      sum_le_sum (fun e _ => Nat.add_le_add_right (hL e) 2)
    _ = _ := by simp

/-- Gadget substitution preserves the output when each gadget computes
the weight of its original edge. This also covers parallel edges. -/
theorem expandEdges_output (G : WeightedDAG V E R)
    (H : ∀ e, ElementaryDAG n (W e) (F e)) (B : ℕ) (hB : ∀ e v, (H e).rank v < B)
    (A : Fin n → Fin n → R)
    (hH : ∀ e, ((H e).weighted A).output = G.label e) :
    ((G.expandEdges H B hB).weighted A).output = G.output := by
  classical
  let K := (G.expandEdges H B hB).weighted A
  let f : ExpandedVertex V W → R := fun v => match v with
    | .inl v => G.value v
    | .inr ⟨e, w⟩ => G.value (G.tail e) * ((H e).weighted A).value w
  change K.output = f K.sink
  apply K.output_eq_of_recurrence f
  intro v
  cases v with
  | inl v =>
    simp only [f, K, ElementaryDAG.weighted, expandEdges, Sum.inl.injEq]
    rw [G.value_recurrence]
    congr 1
    simp only [ExpandedEdge, Fintype.sum_sum_type, Fintype.sum_sigma,
      K, ElementaryDAG.weighted, expandEdges, Sum.inr_ne_inl, ite_false,
      sum_const_zero, zero_add, Sum.inl.injEq, show (Label.one : Label n).eval A = 1 from rfl, one_mul, f]
    apply sum_congr rfl
    intro e _
    by_cases he : G.head e = v
    · simp only [he, ite_true]
      change G.label e * G.value (G.tail e) = G.value (G.tail e) * ((H e).weighted A).output
      rw [hH e]
      ring
    · simp only [he, ite_false]
  | inr v =>
    rcases v with ⟨e, w⟩
    simp only [ExpandedEdge, Fintype.sum_sum_type, Fintype.sum_sigma,
      K, ElementaryDAG.weighted, expandEdges, Sum.inr_ne_inl, Sum.inl_ne_inr,
      ite_false, sum_const_zero, add_zero, zero_add, Sum.inr.injEq, show (Label.one : Label n).eval A = 1 from rfl, one_mul, f]
    have hint : (∑ a, ∑ b, if (⟨a, (H a).head b⟩ : Sigma W) = ⟨e, w⟩ then
          ((H a).label b).eval A * (G.value (G.tail a) * ((H a).weighted A).value ((H a).tail b)) else 0) =
        G.value (G.tail e) * ∑ b, if (H e).head b = w then
          ((H e).label b).eval A * ((H e).weighted A).value ((H e).tail b) else 0 := by
      rw [sum_eq_single e]
      · rw [mul_sum]
        apply sum_congr rfl
        intro b _
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        split_ifs <;> ring
      · intro a _ hae
        apply sum_eq_zero
        intro b _
        have hh : ¬(⟨a, (H a).head b⟩ : Sigma W) = ⟨e, w⟩ := by
          intro hh
          exact hae (congrArg Sigma.fst hh)
        simp only [hh, ite_false]
      · simp
    have hin : (∑ a, if (⟨a, (H a).source⟩ : Sigma W) = ⟨e, w⟩ then G.value (G.tail a) else 0) =
        if w = (H e).source then G.value (G.tail e) else 0 := by
      rw [sum_eq_single e]
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        by_cases hh : (H e).source = w
        · simp only [hh, eq_self_iff_true, ite_true]
        · have hh' : ¬ w = (H e).source := Ne.symm hh
          simp only [hh, hh', ite_false]
      · intro a _ hae
        have hh : ¬(⟨a, (H a).source⟩ : Sigma W) = ⟨e, w⟩ := by
          intro hh
          exact hae (congrArg Sigma.fst hh)
        simp only [hh, ite_false]
      · simp
    change G.value (G.tail e) * ((H e).weighted A).value w =
      (∑ a, ∑ b, if (⟨a, (H a).head b⟩ : Sigma W) = ⟨e, w⟩ then
        ((H a).label b).eval A * (G.value (G.tail a) * ((H a).weighted A).value ((H a).tail b)) else 0) +
      (∑ a, if (⟨a, (H a).source⟩ : Sigma W) = ⟨e, w⟩ then G.value (G.tail a) else 0)
    rw [hint, hin, ((H e).weighted A).value_recurrence]
    dsimp only [ElementaryDAG.weighted]
    by_cases hw : w = (H e).source
    · simp only [hw, ite_true, mul_one, mul_add]; ring
    · simp only [hw, ite_false, mul_zero, mul_add, add_zero, zero_add]
      congr 1

end WeightedDAG
end
end Permanent
