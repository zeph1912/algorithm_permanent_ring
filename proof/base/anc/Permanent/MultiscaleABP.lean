import Permanent.ClassExpansion
import Permanent.ClassAssembly

/-! A concrete elementary ABP for the complete multiscale identity, with an
explicit bound in the retained-state counts. The numerical rate certificate
is a separate final step. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

@[simp] theorem ClassData.evaluate_generic {n ℓ : ℕ} (D : ClassData n ℓ)
    (p : Poly n) : D.evaluate (genericMatrix n) p = p := by
  have hc : Int.castRingHom (Poly n) = MvPolynomial.C := by ext z; simp
  change MvPolynomial.eval₂ (Int.castRingHom (Poly n)) MvPolynomial.X p = p
  rw [hc]
  exact MvPolynomial.eval₂_eta p

/-- The polynomial overhead for one class, multiplying its retained labels. -/
def classSizeFactor (n r : ℕ) : ℕ :=
  ((r + 1) * (n + 1) ^ r + n ^ 2 + 3) * (classLabelSize n + 2)

/-- Every fixed cutoff scheme has a single elementary ABP computing the
permanent over all commutative rings. Its bound counts vertices and edges;
no algorithmic claims are asserted. -/
theorem multiscale_abp {n ℓ : ℕ} (cutoffs : Fin ℓ → ℕ) (H : Fin ℓ → Fin (n + 1))
    (hstrict : StrictMono cutoffs) (cap : ℕ) (hcap : ∀ j, cutoffs j < cap)
    (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (htests : ∀ s : Fin ℓ, cutoffs s + 1 = t (s.val + 1)) :
    ∃ G : ABP n,
      (∀ (R : Type) [CommRing R] (A : Fin n → Fin n → R), G.output A = permanent A) ∧
      G.size ≤
        2 + (∑ i : Fin ℓ,
          ((((ClassData.earlyData cutoffs H i).states
            (ClassData.earlyData cutoffs H i).retainSupport).card + 1) *
              classSizeFactor n (cutoffs i) + 2)) +
        (((ClassData.residualData cutoffs H cap).states
          ((ClassData.residualData cutoffs H cap).retainResidual (scheduleWeights t ℓ) (t ℓ))).card + 1) *
            classSizeFactor n cap + 2 := by
  let D := ClassData.residualData cutoffs H cap
  let early (i : Fin ℓ) := ClassData.earlyData cutoffs H i
  let p : Option (Fin ℓ) → InputPolynomial n := fun c => match c with
    | none => (D.directGraph (D.retainResidual (scheduleWeights t ℓ) (t ℓ))).output
    | some i => ((early i).directGraph (early i).retainSupport).output
  let L : Option (Fin ℓ) → ℕ := fun c => match c with
    | none => ((D.states (D.retainResidual (scheduleWeights t ℓ) (t ℓ))).card + 1) * classSizeFactor n cap
    | some i => (((early i).states (early i).retainSupport).card + 1) * classSizeFactor n (cutoffs i)
  have hp (c : Option (Fin ℓ)) : Realizable (p c) (L c) := by
    cases c with
    | none =>
      simpa only [p, L, D, classSizeFactor, ClassData.residualData, mul_assoc] using
        (ClassData.residualData cutoffs H cap).directGraph_realizable
          ((ClassData.residualData cutoffs H cap).retainResidual (scheduleWeights t ℓ) (t ℓ))
    | some i =>
      simpa only [p, L, early, classSizeFactor, ClassData.earlyData, mul_assoc] using
        (ClassData.earlyData cutoffs H i).directGraph_realizable (ClassData.earlyData cutoffs H i).retainSupport
  have hsum := realizable_weighted_output_sum (parallelGraph p) L hp
  rw [parallelGraph_output] at hsum
  have he : (∑ c, p c) = permanent (genericMatrix n) := by
    rw [Fintype.sum_option]
    have hh := permanent_eq_class_graph_outputs (genericMatrix n) cutoffs H hstrict cap hcap t ht h0 htests
    simp only [ClassData.evaluate_generic] at hh
    simpa only [p, D, early, add_comm] using hh.symm
  rw [he] at hsum
  obtain ⟨P, hsize, hpoly⟩ := hsum
  refine ⟨P.toABP, ?_, ?_⟩
  · intro R _ A
    apply correct_in_every_ring
    exact P.toABP_polynomial.trans hpoly
  · rw [ElementaryProgram.toABP_size]
    have hl : Fintype.card (Fin 2) + (∑ c, (L c + 2)) =
        2 + (∑ i : Fin ℓ,
          ((((early i).states (early i).retainSupport).card + 1) * classSizeFactor n (cutoffs i) + 2)) +
        ((D.states (D.retainResidual (scheduleWeights t ℓ) (t ℓ))).card + 1) * classSizeFactor n cap + 2 := by
      rw [Fintype.card_fin, Fintype.sum_option]
      dsimp [L]
      omega
    exact hl ▸ hsize

end
end Permanent
