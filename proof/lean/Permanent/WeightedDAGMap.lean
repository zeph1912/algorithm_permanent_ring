import Permanent.WeightedDAG

/-! Ring specialization of finite weighted graph outputs. -/
namespace Permanent.WeightedDAG
open Finset
noncomputable section
open scoped Classical

variable {V E R S : Type*} [Fintype V] [Fintype E] [CommRing R] [CommRing S]

def map (G : WeightedDAG V E R) (f : R →+* S) : WeightedDAG V E S where
  source := G.source
  sink := G.sink
  tail := G.tail
  head := G.head
  label := fun e => f (G.label e)
  rank := G.rank
  increasing := G.increasing

theorem paths_map (G : WeightedDAG V E R) (f : R →+* S) (fuel : ℕ) (v : V) :
    f (G.paths fuel v) = (G.map f).paths fuel v := by
  induction fuel generalizing v with
  | zero => by_cases hv : v = G.source <;> simp [paths, map, hv]
  | succ fuel ih =>
    change f ((if v = G.source then 1 else 0) +
      ∑ e : E, if G.head e = v then G.label e * G.paths fuel (G.tail e) else 0) = _
    rw [map_add, map_sum]
    change f (if v = G.source then 1 else 0) +
      (∑ e : E, f (if G.head e = v then G.label e * G.paths fuel (G.tail e) else 0)) =
      (if v = G.source then 1 else 0) +
        ∑ e : E, if G.head e = v then f (G.label e) * (G.map f).paths fuel (G.tail e) else 0
    congr 1
    · split_ifs <;> simp
    · apply sum_congr rfl
      intro e _
      split_ifs <;> simp [map_mul, ih]

theorem output_map (G : WeightedDAG V E R) (f : R →+* S) : f G.output = (G.map f).output := by
  exact paths_map G f G.height G.sink

end
end Permanent.WeightedDAG
