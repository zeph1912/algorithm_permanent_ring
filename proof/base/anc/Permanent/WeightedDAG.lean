import Permanent.ABP

/-! Finite acyclic multigraphs with arbitrary ring weights. This intermediate
model is used only for the polynomial-weighted class graphs; the requested
MainABPStatement still uses the elementary labels of Permanent.ABP. -/
namespace Permanent
open Finset

structure WeightedDAG (V E R : Type*) where
  source : V
  sink : V
  tail : E → V
  head : E → V
  label : E → R
  rank : V → ℕ
  increasing : ∀ e, rank (tail e) < rank (head e)

namespace WeightedDAG
variable {V E R : Type*} [Fintype V] [Fintype E] [CommRing R]
noncomputable section
open scoped Classical

/-- Sum of weights of all source-to-v paths of length at most fuel. -/
def paths (G : WeightedDAG V E R) : ℕ → V → R
  | 0, v => if v = G.source then 1 else 0
  | fuel + 1, v => (if v = G.source then 1 else 0) +
      ∑ e : E, if G.head e = v then G.label e * paths G fuel (G.tail e) else 0

def height (G : WeightedDAG V E R) : ℕ := (univ : Finset V).sup G.rank + 1

omit [Fintype E] [CommRing R] in
theorem rank_lt_height (G : WeightedDAG V E R) (v : V) : G.rank v < G.height := by
  have h := le_sup (f := G.rank) (mem_univ v)
  unfold height
  omega

omit [Fintype V] in
theorem paths_stable (G : WeightedDAG V E R) (fuel : ℕ) (v : V)
    (h : G.rank v < fuel) : G.paths (fuel + 1) v = G.paths fuel v := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    change (if v = G.source then 1 else 0) +
        (∑ e : E, if G.head e = v then G.label e * G.paths (fuel + 1) (G.tail e) else 0) =
      (if v = G.source then 1 else 0) +
        (∑ e : E, if G.head e = v then G.label e * G.paths fuel (G.tail e) else 0)
    apply congrArg (fun x => (if v = G.source then 1 else 0) + x)
    apply sum_congr rfl
    intro e _
    by_cases he : G.head e = v
    · rw [ite_eq_left he, ite_eq_left he]
      have hi := G.increasing e
      rw [he] at hi
      rw [ih (G.tail e) (by omega)]
    · rw [ite_eq_right he, ite_eq_right he]

/-- Vertex values after all possible directed paths have been included. -/
def value (G : WeightedDAG V E R) (v : V) : R := G.paths G.height v

def output (G : WeightedDAG V E R) : R := G.value G.sink

theorem value_recurrence (G : WeightedDAG V E R) (v : V) :
    G.value v = (if v = G.source then 1 else 0) +
      ∑ e : E, if G.head e = v then G.label e * G.value (G.tail e) else 0 := by
  unfold value
  rw [← G.paths_stable G.height v (G.rank_lt_height v)]
  rfl

omit [Fintype V] in
/-- A local vertex invariant suffices to prove the graph's output. -/
theorem paths_eq_of_recurrence (G : WeightedDAG V E R) (f : V → R)
    (hf : ∀ v, f v = (if v = G.source then 1 else 0) +
      ∑ e : E, if G.head e = v then G.label e * f (G.tail e) else 0)
    (fuel : ℕ) (v : V) (h : G.rank v < fuel) : G.paths fuel v = f v := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    rw [paths, hf v]
    apply congrArg (fun x => (if v = G.source then 1 else 0) + x)
    apply sum_congr rfl
    intro e _
    by_cases he : G.head e = v
    · rw [ite_eq_left he, ite_eq_left he]
      have hi := G.increasing e
      rw [he] at hi
      rw [ih (G.tail e) (by omega)]
    · rw [ite_eq_right he, ite_eq_right he]

theorem output_eq_of_recurrence (G : WeightedDAG V E R) (f : V → R)
    (hf : ∀ v, f v = (if v = G.source then 1 else 0) +
      ∑ e : E, if G.head e = v then G.label e * f (G.tail e) else 0) :
    G.output = f G.sink := G.paths_eq_of_recurrence f hf _ _ (G.rank_lt_height _)

/-- Backward continuation weights also certify the output. This is useful
when a completion invariant is most naturally expressed on unused leaves. -/
theorem forward_backward (G : WeightedDAG V E R) (f : V → R)
    (hf : ∀ v, f v = (if v = G.sink then 1 else 0) +
      ∑ e : E, if G.tail e = v then G.label e * f (G.head e) else 0) :
    G.output = f G.source := by
  have hsum : (∑ v : V, G.value v * f v) =
      f G.source + ∑ e : E, G.label e * G.value (G.tail e) * f (G.head e) := by
    calc
      _ = ∑ v : V, ((if v = G.source then 1 else 0) +
          ∑ e : E, if G.head e = v then G.label e * G.value (G.tail e) else 0) * f v := by
        apply sum_congr rfl
        intro v _
        rw [G.value_recurrence]
      _ = _ := by
        simp_rw [add_mul, sum_add_distrib, sum_mul]
        rw [sum_comm]
        simp [ite_mul, mul_assoc]
  have hsum' : (∑ v : V, G.value v * f v) =
      G.output + ∑ e : E, G.label e * G.value (G.tail e) * f (G.head e) := by
    calc
      _ = ∑ v : V, G.value v * ((if v = G.sink then 1 else 0) +
          ∑ e : E, if G.tail e = v then G.label e * f (G.head e) else 0) := by
        apply sum_congr rfl
        intro v _
        rw [hf]
      _ = _ := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        rw [sum_comm]
        simp [mul_ite, output, mul_comm, mul_left_comm]
  exact add_right_cancel (hsum'.symm.trans hsum)

end
end WeightedDAG
end Permanent
