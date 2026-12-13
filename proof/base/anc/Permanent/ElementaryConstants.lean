import Permanent.ABP

/-! One-edge elementary programs, including the empty permanent. -/
namespace Permanent
noncomputable section
open Finset

/-- A single edge labelled by any permitted elementary label. -/
def oneEdge (n : ℕ) (l : Label n) : ABP n where
  vertices := 2
  edges := 1
  source := 0
  sink := 1
  tail := fun _ => 0
  head := fun _ => 1
  label := fun _ => l
  rank := id
  increasing := fun _ => by decide

theorem oneEdge_size (n : ℕ) (l : Label n) : (oneEdge n l).size = 3 := rfl

theorem oneEdge_output {n : ℕ} (l : Label n) {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) : (oneEdge n l).output A = l.eval A := by
  classical
  simp [ABP.output, oneEdge, ABP.paths]

/-- The n=0 case of the main theorem has a unit-edge witness of size three. -/
theorem empty_permanent_abp : ∃ G : ABP 0, G.size = 3 ∧
    ∀ (R : Type) [CommRing R] (A : Fin 0 → Fin 0 → R), G.output A = permanent A := by
  refine ⟨oneEdge 0 .one, rfl, ?_⟩
  intro R _ A
  rw [oneEdge_output]
  simp [Label.eval, permanent]

end
end Permanent
