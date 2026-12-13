import Permanent.DirectCompletion
import Permanent.StateChoiceRecurrence
import Permanent.WeightedDAGMap

/-! A local continuation certificate proves correctness of the actual
finite class graph, including structural retention and completion edges. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

namespace ClassData
variable {n ℓ : ℕ} {R : Type*} [CommRing R]

def vertexContinuation (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (f : State n ℓ → R) : D.Vertex keep → R
  | .inl _ => f D.initial
  | .inr (.inl v) => f v.val
  | .inr (.inr _) => 1

private theorem outgoing_steps (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (f : State n ℓ → R) (A : Fin n → Fin n → R) (v : D.Node keep) :
    (∑ e : D.StepEdge keep, if e.val.1 = v then
      D.choiceValue A e.val.2 * f (D.target e.val.1.val e.val.2) else 0) =
      ∑ c : D.Choice, if D.Enabled v.val c ∧ keep (D.target v.val c) then
        D.choiceValue A c * f (D.target v.val c) else 0 := by
  rw [sum_subtype_indicator
    (fun p : D.Node keep × D.Choice => D.Enabled p.1.val p.2 ∧ keep (D.target p.1.val p.2))
    (fun p => p.1 = v) (fun p => D.choiceValue A p.2 * f (D.target p.1.val p.2)),
    Fintype.sum_prod_type, sum_eq_single v]
  · apply sum_congr rfl
    intro c _
    simp
  · intro u _ huv
    apply sum_eq_zero
    intro c _
    simp [huv]
  · simp

private theorem outgoing_finish (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (completion : Completion n ℓ) (v : D.Node keep) :
    (∑ e : D.FinishEdge keep, if e.val = v then (completion e.val.val.1 e.val.val.2.2 : R) else 0) =
      if v.val.2.1 = range n then (completion v.val.1 v.val.2.2 : R) else 0 := by
  rw [sum_subtype_indicator (fun u : D.Node keep => u.val.2.1 = range n)
    (fun u => u = v) (fun u => (completion u.val.1 u.val.2.2 : R)), sum_eq_single v]
  · simp
  · intro u _ huv
    simp [huv]
  · simp

/-- Check only the actual outgoing vertex equations. This theorem handles
all finite graph indexing and source/sink wiring. -/
theorem graph_correct_of_continuation (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (completion : Completion n ℓ) (A : Fin n → Fin n → R) (f : State n ℓ → R)
    (hsource : ¬ keep D.initial → f D.initial = 0)
    (hrec : ∀ st ∈ D.states keep,
      f st = (if st.2.1 = range n then (completion st.1 st.2.2 : R) else 0) +
        ∑ c : D.Choice, if D.Enabled st c ∧ keep (D.target st c) then
          D.choiceValue A c * f (D.target st c) else 0) :
    D.evaluate A (D.graph keep completion).output = f D.initial := by
  rw [WeightedDAG.output_map]
  apply WeightedDAG.forward_backward _ (D.vertexContinuation keep f)
  intro v
  rcases v with u | (v | u)
  · cases u
    simp only [WeightedDAG.map, graph, graphTail, graphHead, graphLabel,
      vertexContinuation, Fintype.sum_sum_type, reduceCtorEq, ite_true, ite_false,
      map_one, one_mul, sum_const_zero, add_zero, zero_add]
    by_cases hk : keep D.initial
    · have : Unique (D.StartEdge keep) :=
        ⟨⟨(), ClassData.Reachable.initial hk⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
      simp [initialNode]
    · have : IsEmpty (D.StartEdge keep) :=
        ⟨fun e => hk (D.reachable_source_kept keep e.property)⟩
      simp [hsource hk]
  · simp only [WeightedDAG.map, graph, graphTail, graphHead, graphLabel,
      vertexContinuation, Fintype.sum_sum_type, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, ite_false, sum_const_zero, zero_add, nextNode, evaluate_C, mul_one]
    change f v.val =
      (∑ e : D.StepEdge keep, if e.val.1 = v then
        D.choiceValue A e.val.2 * f (D.target e.val.1.val e.val.2) else 0) +
      (∑ e : D.FinishEdge keep, if e.val = v then
        (completion e.val.val.1 e.val.val.2.2 : R) else 0)
    rw [outgoing_steps, outgoing_finish]
    exact (hrec v.val v.property).trans (add_comm _ _)
  · cases u
    simp [WeightedDAG.map, graph, graphTail, graphHead, graphLabel,
      vertexContinuation, Fintype.sum_sum_type]

end ClassData
end
end Permanent
