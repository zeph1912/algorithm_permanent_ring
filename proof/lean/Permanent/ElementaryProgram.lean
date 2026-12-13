import Permanent.EdgeExpansion
import Permanent.BinaryConstant

/-! A bundled elementary graph and nonalgorithmic closure under weighted-edge
substitution. The integer-polynomial identity suffices for all rings. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

abbrev InputPolynomial (n : ℕ) := MvPolynomial (Fin n × Fin n) ℤ

def genericMatrix (n : ℕ) (i j : Fin n) : InputPolynomial n := MvPolynomial.X (i, j)

structure ElementaryProgram (n : ℕ) where
  Vertex : Type
  Edge : Type
  finiteVertex : Fintype Vertex
  finiteEdge : Fintype Edge
  graph : ElementaryDAG n Vertex Edge

attribute [instance] ElementaryProgram.finiteVertex ElementaryProgram.finiteEdge

namespace ElementaryProgram
variable {n : ℕ}

def size (G : ElementaryProgram n) : ℕ := Fintype.card G.Vertex + Fintype.card G.Edge

def polynomial (G : ElementaryProgram n) : InputPolynomial n :=
  (G.graph.weighted (genericMatrix n)).output

def toABP (G : ElementaryProgram n) : ABP n := G.graph.toABP

@[simp] theorem toABP_size (G : ElementaryProgram n) : G.toABP.size = G.size := rfl

@[simp] theorem toABP_polynomial (G : ElementaryProgram n) :
    G.toABP.output (genericMatrix n) = G.polynomial := G.graph.toABP_output _

end ElementaryProgram

/-- An elementary program for an integer polynomial within a given size. -/
def Realizable {n : ℕ} (p : InputPolynomial n) (L : ℕ) : Prop :=
  ∃ G : ElementaryProgram n, G.size ≤ L ∧ G.polynomial = p

/-- A finite weighted graph whose individual edge weights have bounded
programs can be expanded with a linear factor in its edge count. -/
theorem realizable_weighted_output_sum {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : WeightedDAG V E (InputPolynomial n)) (L : E → ℕ)
    (h : ∀ e, Realizable (G.label e) (L e)) :
    Realizable G.output (Fintype.card V + ∑ e, (L e + 2)) := by
  choose P hsize hout using h
  let W : E → Type := fun e => (P e).Vertex
  let F : E → Type := fun e => (P e).Edge
  let H : ∀ e, ElementaryDAG n (W e) (F e) := fun e => (P e).graph
  let B := (univ : Finset (Sigma W)).sup (fun x => (H x.1).rank x.2) + 1
  have hB (e : E) (w : W e) : (H e).rank w < B := by
    have hh := le_sup (f := fun x : Sigma W => (H x.1).rank x.2) (mem_univ ⟨e, w⟩)
    change (H e).rank w ≤ _ at hh
    dsimp [B]
    omega
  let Q : ElementaryProgram n := {
    Vertex := WeightedDAG.ExpandedVertex V W
    Edge := WeightedDAG.ExpandedEdge F
    finiteVertex := inferInstance
    finiteEdge := inferInstance
    graph := G.expandEdges H B hB }
  refine ⟨Q, ?_, ?_⟩
  · change (G.expandEdges H B hB).toABP.size ≤ _
    rw [G.expandEdges_size]
    exact Nat.add_le_add_left (sum_le_sum (fun e _ => Nat.add_le_add_right (hsize e) 2)) _
  · change ((G.expandEdges H B hB).weighted (genericMatrix n)).output = G.output
    exact G.expandEdges_output H B hB _ hout

theorem realizable_mono {n : ℕ} {p : InputPolynomial n} {L M : ℕ}
    (h : Realizable p L) (hLM : L ≤ M) : Realizable p M := by
  obtain ⟨G, hG, he⟩ := h
  exact ⟨G, hG.trans hLM, he⟩

theorem realizable_weighted_output {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : WeightedDAG V E (InputPolynomial n)) (L : ℕ)
    (h : ∀ e, Realizable (G.label e) L) :
    Realizable G.output (Fintype.card V + Fintype.card E * (L + 2)) := by
  simpa using realizable_weighted_output_sum G (fun _ => L) h

/-- Binary constants have program size linear in their bit bound. -/
theorem realizable_integer (n : ℕ) (z : ℤ) (m : ℕ) (hz : z.natAbs < 2 ^ m) :
    Realizable (n := n) (MvPolynomial.C z) (4 * m + 2) := by
  let G : ElementaryProgram n := {
    Vertex := ConstantVertex m
    Edge := ConstantEdge m
    finiteVertex := inferInstance
    finiteEdge := inferInstance
    graph := binaryConstant n z m }
  refine ⟨G, ?_, ?_⟩
  · dsimp [G, ElementaryProgram.size, ConstantVertex, ConstantEdge]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
    omega
  · change ((binaryConstant n z m).weighted (genericMatrix n)).output = MvPolynomial.C z
    rw [binaryConstant_output z hz]
    simp

end
end Permanent
