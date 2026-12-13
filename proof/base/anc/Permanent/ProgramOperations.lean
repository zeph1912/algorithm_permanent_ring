import Permanent.ElementaryProgram

/-! Size-controlled closure under finite sums and products. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

def parallelGraph {E R : Type*} (p : E → R) : WeightedDAG (Fin 2) E R where
  source := 0
  sink := 1
  tail := fun _ => 0
  head := fun _ => 1
  label := p
  rank := Fin.val
  increasing := fun _ => by decide

theorem parallelGraph_output {E R : Type*} [Fintype E] [CommRing R] (p : E → R) :
    (parallelGraph p).output = ∑ e, p e := by
  let f : Fin 2 → R := fun v => if v = 0 then ∑ e, p e else 1
  change (parallelGraph p).output = f 0
  apply WeightedDAG.forward_backward _ f
  intro v
  fin_cases v <;> simp [f, parallelGraph]

def twoStepGraph {R : Type*} (p q : R) : WeightedDAG (Fin 3) Bool R where
  source := 0
  sink := 2
  tail := fun e => if e then 1 else 0
  head := fun e => if e then 2 else 1
  label := fun e => if e then q else p
  rank := Fin.val
  increasing := fun e => by cases e <;> decide

theorem twoStepGraph_output {R : Type*} [CommRing R] (p q : R) :
    (twoStepGraph p q).output = p * q := by
  let f : Fin 3 → R := ![p * q, q, 1]
  change (twoStepGraph p q).output = f 0
  apply WeightedDAG.forward_backward _ f
  intro v
  fin_cases v <;> simp [f, twoStepGraph]

/-- Each permitted elementary label is already a one-edge program. -/
theorem realizable_label {n : ℕ} (l : Label n) :
    Realizable (l.eval (genericMatrix n)) 3 := by
  let G : ElementaryProgram n := {
    Vertex := Fin 2
    Edge := Unit
    finiteVertex := inferInstance
    finiteEdge := inferInstance
    graph := parallelGraph (fun _ : Unit => l) }
  refine ⟨G, by simp [G, ElementaryProgram.size], ?_⟩
  change (ElementaryDAG.weighted (parallelGraph (fun _ : Unit => l)) (genericMatrix n)).output = _
  have he : ElementaryDAG.weighted (parallelGraph (fun _ : Unit => l)) (genericMatrix n) =
      parallelGraph (fun _ : Unit => l.eval (genericMatrix n)) := rfl
  rw [he, parallelGraph_output]
  simp

theorem realizable_one (n : ℕ) : Realizable (n := n) 1 3 := realizable_label .one

theorem realizable_zero (n : ℕ) : Realizable (n := n) 0 3 := realizable_label .zero

theorem realizable_variable {n : ℕ} (i j : Fin n) :
    Realizable (n := n) (MvPolynomial.X (i, j)) 3 := realizable_label (.variable i j)

/-- Parallel insertion of a finite family of programs. -/
theorem realizable_sum {n : ℕ} {E : Type} [Fintype E]
    (p : E → InputPolynomial n) (L : ℕ) (h : ∀ e, Realizable (p e) L) :
    Realizable (∑ e, p e) (2 + Fintype.card E * (L + 2)) := by
  have hh := realizable_weighted_output (parallelGraph p) L h
  simpa only [parallelGraph_output, Fintype.card_fin] using hh

/-- Serial insertion of two programs has additive size overhead. -/
theorem realizable_mul {n : ℕ} {p q : InputPolynomial n} {L M : ℕ}
    (hp : Realizable p L) (hq : Realizable q M) : Realizable (p * q) (L + M + 7) := by
  have hh := realizable_weighted_output_sum (twoStepGraph p q)
    (fun e => if e then M else L) (by intro e; cases e <;> assumption)
  simpa [twoStepGraph_output, Fintype.sum_bool, add_assoc, add_comm, add_left_comm] using hh

theorem realizable_finset_prod {n : ℕ} {ι : Type} (s : Finset ι)
    (p : ι → InputPolynomial n) (L : ℕ) (h : ∀ i ∈ s, Realizable (p i) L) :
    Realizable (∏ i ∈ s, p i) ((L + 7) * s.card + 3) := by
  induction s using Finset.cons_induction with
  | empty => simpa using realizable_one n
  | cons i s hi ih =>
    rw [prod_cons, card_cons]
    have hp := h i (mem_cons_self _ _)
    have hq := ih (fun j hj => h j (mem_cons_of_mem hj))
    exact realizable_mono (realizable_mul hp hq) (by nlinarith)

theorem realizable_finset_sum {n : ℕ} {ι : Type} (s : Finset ι)
    (p : ι → InputPolynomial n) (L : ℕ) (h : ∀ i ∈ s, Realizable (p i) L) :
    Realizable (∑ i ∈ s, p i) (2 + s.card * (L + 2)) := by
  have hh := realizable_sum (fun i : s => p i.val) L (fun i : s => h i.val i.property)
  simpa only [sum_coe_sort, Fintype.card_coe] using hh

end
end Permanent
