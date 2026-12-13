import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite acyclic multigraph ABPs with exactly the paper's elementary labels.
The rank certificate rules out cycles, while allowing shared states and parallel
edges. Semantics is the sum of path weights, by bounded path-length recursion. -/
namespace Permanent
open Finset

inductive Label (n : ℕ)
  | variable : Fin n → Fin n → Label n
  | zero : Label n
  | one : Label n
  | negOne : Label n
  deriving DecidableEq

def Label.eval {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) : Label n → R
  | .variable i j => A i j
  | .zero => 0
  | .one => 1
  | .negOne => -1

/-- A concrete finite directed multigraph, with a strict topological rank. -/
structure ABP (n : ℕ) where
  vertices : ℕ
  edges : ℕ
  source : Fin vertices
  sink : Fin vertices
  tail : Fin edges → Fin vertices
  head : Fin edges → Fin vertices
  label : Fin edges → Label n
  rank : Fin vertices → Fin vertices
  increasing : ∀ e, rank (tail e) < rank (head e)

namespace ABP
variable {n : ℕ}

def size (G : ABP n) : ℕ := G.vertices + G.edges

/-- Sum of weights of paths of length at most `fuel` from the source to `v`.
The zero-length source path has weight one. -/
noncomputable def paths {R : Type*} [CommRing R] (G : ABP n)
    (A : Fin n → Fin n → R) : ℕ → Fin G.vertices → R
  | 0, v => if v = G.source then 1 else 0
  | fuel + 1, v => (if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Label.eval A (G.label e) * paths G A fuel (G.tail e) else 0

/-- A strict rank bounds the length of every incoming path. -/
theorem paths_stable {R : Type*} [CommRing R] (G : ABP n)
    (A : Fin n → Fin n → R) (fuel : ℕ) (v : Fin G.vertices)
    (h : (G.rank v).val < fuel) :
    G.paths A (fuel + 1) v = G.paths A fuel v := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    change (if v = G.source then 1 else 0) +
        (∑ e : Fin G.edges, if G.head e = v then
          Label.eval A (G.label e) * G.paths A (fuel + 1) (G.tail e) else 0) =
      (if v = G.source then 1 else 0) +
        (∑ e : Fin G.edges, if G.head e = v then
          Label.eval A (G.label e) * G.paths A fuel (G.tail e) else 0)
    apply congrArg (fun x => (if v = G.source then 1 else 0) + x)
    apply sum_congr rfl
    intro e _
    by_cases he : G.head e = v
    · rw [ite_eq_left he, ite_eq_left he]
      have hi := G.increasing e
      rw [he] at hi
      have hlt : (G.rank (G.tail e)).val < fuel := by
        change (G.rank (G.tail e)).val < (G.rank v).val at hi
        omega
      rw [ih (G.tail e) hlt]
    · rw [ite_eq_right he, ite_eq_right he]

/-- `vertices` is a sufficient path-length bound for every vertex. -/
noncomputable def output {R : Type*} [CommRing R] (G : ABP n)
    (A : Fin n → Fin n → R) : R := G.paths A G.vertices G.sink

theorem label_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Fin n → Fin n → R) (l : Label n) :
    f (l.eval A) = l.eval (fun i j => f (A i j)) := by
  cases l <;> simp [Label.eval]

/-- ABP semantics commutes with every homomorphism of commutative rings. -/
theorem paths_map {R S : Type*} [CommRing R] [CommRing S]
    (G : ABP n) (f : R →+* S) (A : Fin n → Fin n → R)
    (fuel : ℕ) (v : Fin G.vertices) :
    f (G.paths A fuel v) = G.paths (fun i j => f (A i j)) fuel v := by
  induction fuel generalizing v with
  | zero => simp [paths]
  | succ fuel ih =>
    simp only [paths, map_add, map_sum]
    congr 1
    · split_ifs <;> simp
    · apply sum_congr rfl
      intro e _
      split_ifs <;> simp [map_mul, label_map, ih]

theorem output_map {R S : Type*} [CommRing R] [CommRing S]
    (G : ABP n) (f : R →+* S) (A : Fin n → Fin n → R) :
    f (G.output A) = G.output (fun i j => f (A i j)) :=
  paths_map G f A _ _

/-- A valuation satisfying the vertex recurrence equals the path sum once
there is sufficient fuel. This allows correctness of shared-state graphs
to be proved by a local invariant rather than by enumerating all paths. -/
theorem paths_eq_of_recurrence {R : Type*} [CommRing R]
    (G : ABP n) (A : Fin n → Fin n → R) (value : Fin G.vertices → R)
    (hvalue : ∀ v, value v = (if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Label.eval A (G.label e) * value (G.tail e) else 0)
    (fuel : ℕ) (v : Fin G.vertices) (h : (G.rank v).val < fuel) :
    G.paths A fuel v = value v := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    rw [paths, hvalue v]
    apply congrArg (fun x => (if v = G.source then 1 else 0) + x)
    apply sum_congr rfl
    intro e _
    by_cases he : G.head e = v
    · rw [ite_eq_left he, ite_eq_left he]
      have hi := G.increasing e
      rw [he] at hi
      have hlt : (G.rank (G.tail e)).val < fuel := by
        change (G.rank (G.tail e)).val < (G.rank v).val at hi
        omega
      rw [ih (G.tail e) hlt]
    · rw [ite_eq_right he, ite_eq_right he]

/-- The local vertex equations suffice to identify an ABP's output. -/
theorem output_eq_of_recurrence {R : Type*} [CommRing R]
    (G : ABP n) (A : Fin n → Fin n → R) (value : Fin G.vertices → R)
    (hvalue : ∀ v, value v = (if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Label.eval A (G.label e) * value (G.tail e) else 0) :
    G.output A = value G.sink :=
  paths_eq_of_recurrence G A value hvalue _ _ (G.rank G.sink).isLt

/-- A finite acyclic graph has a unique solution to its vertex equations. -/
theorem recurrence_unique {R : Type*} [CommRing R]
    (G : ABP n) (A : Fin n → Fin n → R)
    (value value' : Fin G.vertices → R)
    (hvalue : ∀ v, value v = (if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Label.eval A (G.label e) * value (G.tail e) else 0)
    (hvalue' : ∀ v, value' v = (if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Label.eval A (G.label e) * value' (G.tail e) else 0) : value = value' := by
  funext v
  exact (paths_eq_of_recurrence G A value hvalue G.vertices v (G.rank v).isLt).symm.trans
    (paths_eq_of_recurrence G A value' hvalue' G.vertices v (G.rank v).isLt)

end ABP

/-- The paper's row-indexed permanent convention. -/
noncomputable def permanent {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) : R := ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)

/-- A single integer polynomial certifies correctness in all characteristics. -/
theorem correct_in_every_ring {n : ℕ} (G : ABP n)
    (h : G.output (fun i j => MvPolynomial.X (i, j)) =
      permanent (R := MvPolynomial (Fin n × Fin n) ℤ)
        (fun i j => MvPolynomial.X (i, j)))
    {R : Type*} [CommRing R] (A : Fin n → Fin n → R) :
    G.output A = permanent A := by
  let f : MvPolynomial (Fin n × Fin n) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2)
  have hh := congrArg f h
  rw [ABP.output_map] at hh
  simpa [f, permanent] using hh

/-- The size and correctness statement, proved by `Permanent.main_abp` in
`Permanent.MainTheorem`. `(n+1)^d` absorbs the polynomial factors in the
paper's O-star notation. -/
def MainABPStatement : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n : ℕ, ∃ G : ABP n,
    (∀ (R : Type) [CommRing R] (A : Fin n → Fin n → R),
      G.output A = permanent A) ∧
    (G.size : ℝ) ≤ C * (n + 1 : ℝ) ^ d * (2 : ℝ) ^ ((988737 / 1000000 : ℝ) * n)

end Permanent
