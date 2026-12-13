import Permanent.ClassExpansion
import Permanent.DirectGraphCorrect
import Strategies

/-! A concrete elementary ABP for the three-strategy partition sum, with an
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


theorem permanent_eq_policy_sum {n : ℕ} {R : Type} [CommRing R] (A : Fin n → Fin n → R) :
    permanent A = ∑ i : Fin 3, (policy n i).evaluate A
        ((policy n i).directGraph (policy n i).keep).output := by
  have hbinet : permanent A = ∑ P : CompletionPartition n, starForestWeight A P :=
    binet_minc A
  rw [hbinet]
  simp_rw [ClassData.charge_graph_correct, policy_source]
  rw [sum_comm (s := (univ : Finset (Fin 3)))]
  apply sum_congr rfl
  intro P _
  have nores : ¬ ResidualClass (fits P) := by
    obtain ⟨i,hi⟩ := policies_cover P
    exact fun h => h i hi
  have h := class_indicator_sum (fits P) (starForestWeight A P)
  rw [ite_eq_right nores, add_zero] at h
  exact h.symm

def policySize (n : ℕ) (i : Fin 3) : ℕ :=
  (((policy n i).states (policy n i).keep).card+1) * classSizeFactor n (limit i)

/-- Assemble the three disjoint contributions using elementary labels. -/
theorem three_policy_abp (n : ℕ) :
    ∃ G : ABP n,
      (∀ (R : Type) [CommRing R] (A : Fin n → Fin n → R), G.output A = permanent A) ∧
      G.size ≤ 2 + ∑ i : Fin 3, (policySize n i + 2) := by
  let p : Fin 3 → InputPolynomial n := fun i =>
    ((policy n i).directGraph (policy n i).keep).output
  have hp (i : Fin 3) : Realizable (p i) (policySize n i) := by
    unfold p policySize classSizeFactor
    rw [← mul_assoc]
    exact (policy n i).directGraph_realizable (policy n i).keep
  have hsum := realizable_weighted_output_sum (parallelGraph p) (policySize n) hp
  rw [parallelGraph_output] at hsum
  have he : (∑ i, p i) = permanent (genericMatrix n) := by
    simpa only [p, ClassData.evaluate_generic] using (permanent_eq_policy_sum (genericMatrix n)).symm
  rw [he] at hsum
  obtain ⟨P,hsize,hpoly⟩ := hsum
  refine ⟨P.toABP, ?_, ?_⟩
  · intro R _ A
    apply correct_in_every_ring
    exact P.toABP_polynomial.trans hpoly
  · rw [ElementaryProgram.toABP_size]
    simpa only [Fintype.card_fin] using hsize

end
end Permanent
