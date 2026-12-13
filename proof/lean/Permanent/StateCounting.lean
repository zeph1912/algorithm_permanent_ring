import Permanent.TailDeletion
import Permanent.EndpointCounting

/-! Counting finite state families by their endpoint vector, covered set,
and bounded requirement metadata. The bounds apply to any retained-state
family satisfying the canonical-history invariants; no graph construction
or matrix evaluation is assumed. -/
namespace Permanent
open Finset

/-- State labels: endpoints, covered leaves, bounded requirements.
The ordering as a product makes the fiber counting transparent. -/
abbrev State (n ℓ : ℕ) :=
  (Fin n → Fin (n + 1)) × (Finset ℕ × (Fin ℓ → Fin (654958*n + 2)))

/-- All covered sets occurring over a fixed endpoint vector. -/
def coveredFiber {D A : Type*} [DecidableEq D] [DecidableEq A]
    (F : Finset (D × (Finset ℕ × A))) (d : D) : Finset (Finset ℕ) :=
  (F.filter fun st => st.1 = d).image fun st => st.2.1

/-- The requirement metadata contributes at most its whole finite domain. -/
theorem state_fiber_card_le {D A : Type*} [DecidableEq D] [DecidableEq A] [Fintype A]
    (F : Finset (D × (Finset ℕ × A))) (d : D) :
    (F.filter fun st => st.1 = d).card ≤ (coveredFiber F d).card * Fintype.card A := by
  calc
    (F.filter fun st => st.1 = d).card ≤
        ((coveredFiber F d).product (univ : Finset A)).card := by
      apply card_le_card_of_injOn (fun st => st.2)
      · intro st hst
        exact mem_product.mpr ⟨mem_image_of_mem _ hst, mem_univ _⟩
      · intro st hst st' hst' he
        apply Prod.ext
        · exact (mem_filter.mp hst).2.trans (mem_filter.mp hst').2.symm
        · exact he
    _ = _ := by simp

/-- General weighted fiber bound, including the support restriction. -/
theorem weighted_state_card_bound {D A : Type*}
    [DecidableEq D] [Fintype D] [DecidableEq A] [Fintype A]
    (F : Finset (D × (Finset ℕ × A))) (good : D → Prop) [DecidablePred good]
    (K : ℝ) (w : D → ℝ)
    (hsupport : ∀ st ∈ F, good st.1)
    (hbound : ∀ d, good d → ((coveredFiber F d).card : ℝ) ≤ K * w d) :
    (F.card : ℝ) ≤ (Fintype.card A : ℝ) * K * ∑ d, if good d then w d else 0 := by
  have hcard : F.card = ∑ d : D, (F.filter fun st => st.1 = d).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [hcard, Nat.cast_sum]
  calc
    (∑ d : D, ((F.filter fun st => st.1 = d).card : ℝ)) ≤
        ∑ d : D, (Fintype.card A : ℝ) * K * (if good d then w d else 0) := by
      apply sum_le_sum
      intro d _
      by_cases hd : good d
      · rw [ite_eq_left hd]
        calc
          ((F.filter fun st => st.1 = d).card : ℝ) ≤
              ((coveredFiber F d).card : ℝ) * (Fintype.card A : ℝ) := by
            exact_mod_cast state_fiber_card_le F d
          _ ≤ (K * w d) * (Fintype.card A : ℝ) :=
            mul_le_mul_of_nonneg_right (hbound d hd) (Nat.cast_nonneg _)
          _ = _ := by ring
      · have hempty : (F.filter fun st => st.1 = d) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro st hst
          obtain ⟨hstF, he⟩ := mem_filter.mp hst
          exact hd (he ▸ hsupport st hstF)
        simp [hempty, hd]
    _ = _ := by rw [mul_sum]


end Permanent
