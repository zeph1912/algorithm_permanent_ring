import Permanent.ClassAutomaton
import Permanent.WeightedDAG

/-! The finite merged-state class graph with polynomial edge labels.
This is an intermediate graph: elementary-label expansion is still required
before it can witness the final ABP theorem. Start and completion edges are
explicit, and no matrix value is used to select vertices or edges. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

namespace ClassData
variable {n ℓ : ℕ}

abbrev Node (D : ClassData n ℓ) (keep : State n ℓ → Prop) := {st // st ∈ D.states keep}
abbrev Vertex (D : ClassData n ℓ) (keep : State n ℓ → Prop) := Unit ⊕ (D.Node keep ⊕ Unit)
abbrev StartEdge (D : ClassData n ℓ) (keep : State n ℓ → Prop) :=
  {_u : Unit // D.Reachable keep D.initial}
abbrev StepEdge (D : ClassData n ℓ) (keep : State n ℓ → Prop) :=
  {p : D.Node keep × D.Choice // D.Enabled p.1.val p.2 ∧ keep (D.target p.1.val p.2)}
abbrev FinishEdge (D : ClassData n ℓ) (keep : State n ℓ → Prop) :=
  {v : D.Node keep // v.val.2.1 = range n}
abbrev Edge (D : ClassData n ℓ) (keep : State n ℓ → Prop) :=
  D.StartEdge keep ⊕ (D.StepEdge keep ⊕ D.FinishEdge keep)

/-- The target label is merged by equality, independently of its history. -/
def nextNode (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (e : D.StepEdge keep) : D.Node keep :=
  ⟨D.target e.val.1.val e.val.2, (D.mem_states keep _).mpr
    (.step _ ((D.mem_states keep _).mp e.val.1.property) e.property.1 e.property.2)⟩

def initialNode (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (h : D.Reachable keep D.initial) : D.Node keep :=
  ⟨D.initial, (D.mem_states keep _).mpr h⟩

def graphTail (D : ClassData n ℓ) (keep : State n ℓ → Prop) : D.Edge keep → D.Vertex keep
  | .inl _ => .inl ()
  | .inr (.inl e) => .inr (.inl e.val.1)
  | .inr (.inr e) => .inr (.inl e.val)

def graphHead (D : ClassData n ℓ) (keep : State n ℓ → Prop) : D.Edge keep → D.Vertex keep
  | .inl e => .inr (.inl (D.initialNode keep e.property))
  | .inr (.inl e) => .inr (.inl (D.nextNode keep e))
  | .inr (.inr _) => .inr (.inr ())

def graphRank (D : ClassData n ℓ) (keep : State n ℓ → Prop) : D.Vertex keep → ℕ
  | .inl _ => 0
  | .inr (.inl v) => v.val.2.1.card + 1
  | .inr (.inr _) => n + 2

theorem node_card_le (D : ClassData n ℓ) (keep : State n ℓ → Prop) (v : D.Node keep) :
    v.val.2.1.card ≤ n := by
  have h := (D.reachable_history keep ((D.mem_states keep _).mp v.property)).1
  simpa using card_le_card h

theorem graph_increasing (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (e : D.Edge keep) : D.graphRank keep (D.graphTail keep e) <
      D.graphRank keep (D.graphHead keep e) := by
  rcases e with e | (e | e)
  · simp [graphTail, graphHead, graphRank, initialNode, initial]
  · have h := D.target_card_increases e.val.1.val e.val.2 e.property.1
    change e.val.1.val.2.1.card + 1 < (D.target e.val.1.val e.val.2).2.1.card + 1
    omega
  · have h := D.node_card_le keep e.val
    change e.val.val.2.1.card + 1 < n + 2
    omega

/-- Completion depends only on endpoint and charge labels, precisely
as in the abbreviated terminal edges in Section 3. -/
abbrev Completion (n ℓ : ℕ) := (Fin n → Fin (n + 1)) → (Fin ℓ → Fin (654958*n + 2)) → ℤ

def graphLabel (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (completion : Completion n ℓ) : D.Edge keep → Poly n
  | .inl _ => 1
  | .inr (.inl e) => D.choiceWeight e.val.2
  | .inr (.inr e) => MvPolynomial.C (completion e.val.val.1 e.val.val.2.2)

/-- The concrete class graph, before replacing polynomial/integer labels. -/
def graph (D : ClassData n ℓ) (keep : State n ℓ → Prop) (completion : Completion n ℓ) :
    WeightedDAG (D.Vertex keep) (D.Edge keep) (Poly n) where
  source := .inl ()
  sink := .inr (.inr ())
  tail := D.graphTail keep
  head := D.graphHead keep
  label := D.graphLabel keep completion
  rank := D.graphRank keep
  increasing := D.graph_increasing keep

theorem vertex_card (D : ClassData n ℓ) (keep : State n ℓ → Prop) :
    Fintype.card (D.Vertex keep) = (D.states keep).card + 2 := by
  simp [Vertex, Node]
  omega

theorem edge_card_le (D : ClassData n ℓ) (keep : State n ℓ → Prop) :
    Fintype.card (D.Edge keep) ≤
      1 + (D.states keep).card * Fintype.card D.Choice + (D.states keep).card := by
  have hs : Fintype.card (D.StartEdge keep) ≤ 1 := by
    simpa using Fintype.card_subtype_le (fun _ : Unit => D.Reachable keep D.initial)
  have hm : Fintype.card (D.StepEdge keep) ≤ (D.states keep).card * Fintype.card D.Choice := by
    simpa [StepEdge, Node] using Fintype.card_subtype_le
      (fun p : D.Node keep × D.Choice => D.Enabled p.1.val p.2 ∧ keep (D.target p.1.val p.2))
  have hf : Fintype.card (D.FinishEdge keep) ≤ (D.states keep).card := by
    simpa [FinishEdge, Node] using Fintype.card_subtype_le (fun v : D.Node keep => v.val.2.1 = range n)
  simp only [Edge, Choice, Fintype.card_sum] at hm ⊢
  omega

/-- The graph's output is exactly its completed terminal table. The
incoming path sum at each merged node already adds all histories. -/
theorem graph_output_completed (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (completion : Completion n ℓ) :
    (D.graph keep completion).output = ∑ v : D.Node keep,
      if v.val.2.1 = range n then
        MvPolynomial.C (completion v.val.1 v.val.2.2) * (D.graph keep completion).value (.inr (.inl v)) else 0 := by
  change (D.graph keep completion).value (.inr (.inr ())) = _
  rw [WeightedDAG.value_recurrence]
  simp only [graph, graphHead, graphTail, graphLabel, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, zero_add,
    Fintype.sum_sum_type, ite_true]
  simp only [sum_const_zero, zero_add]
  rw [← sum_filter]
  exact (Finset.sum_subtype (p := fun v : D.Node keep => v.val.2.1 = range n)
    (univ.filter fun v : D.Node keep => v.val.2.1 = range n)
    (fun v => by simp)
    (fun v => MvPolynomial.C (completion v.val.1 v.val.2.2) *
      (D.graph keep completion).value (.inr (.inl v)))).symm

/-- If the source fails a structural pruning test, the entire class graph
has no state vertices and computes zero. -/
theorem graph_output_zero_of_source_failed (D : ClassData n ℓ)
    (keep : State n ℓ → Prop) (completion : Completion n ℓ)
    (hsource : ¬ keep D.initial) : (D.graph keep completion).output = 0 := by
  have : IsEmpty (D.Node keep) := ⟨fun v =>
    hsource (D.reachable_source_kept keep ((D.mem_states keep v.val).mp v.property))⟩
  rw [D.graph_output_completed keep completion]
  simp

end ClassData
end
end Permanent
