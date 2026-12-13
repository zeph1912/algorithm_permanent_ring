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
  (Fin n → Fin (n + 1)) × (Finset ℕ × (Fin ℓ → Fin (n + 2)))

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

/-- Early-class state admissibility, with actual canonical reachability. -/
def EarlyAdmissible {n ℓ : ℕ} (r Q : ℕ) (st : State n ℓ) : Prop :=
  st.2.1 ⊆ range n ∧ (endpointSupport st.1).card ≤ Q ∧
    ∃ b, Reachable r st.2.1 (∑ j, (st.1 j).val) b

/-- The marked total of any reachable state fits in the leaf set. -/
theorem early_marked_total_le {n ℓ r Q : ℕ} {st : State n ℓ}
    (h : EarlyAdmissible r Q st) : (∑ j, (st.1 j).val) ≤ n := by
  obtain ⟨hSN, _, b, hb⟩ := h
  have hsize := (reachable_card hb).1
  have hn := card_le_card hSN
  simp only [card_range] at hn
  omega

/-- Rewriting the deleted-prefix exponential in the marked total. -/
theorem early_fiber_rate (n m : ℕ) (hm : m ≤ n) (c : ℝ) (hc : 0 < c) :
    ((n - m : ℕ) + 1 : ℝ) * c ^ (n - m) ≤
      (n + 1 : ℝ) * c ^ n * (1 / c) ^ m := by
  have hpow : c ^ (n - m) = c ^ n * (1 / c) ^ m := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ hc.ne')).2
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hpow]
  have hle : ((n - m : ℕ) + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le n m) 1
  have hnonneg : 0 ≤ c ^ n * (1 / c) ^ m := by positivity
  nlinarith

/-- Covered-set bound over an early endpoint fiber, valid even if its marked
sum exceeds n (then the fiber is empty). -/
theorem early_covered_fiber_bound (n ℓ r Q : ℕ) (hr : 1 ≤ r)
    (F : Finset (State n ℓ)) (hF : ∀ st ∈ F, EarlyAdmissible r Q st)
    (c : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (r - 1)) (d : Fin n → Fin (n + 1)) :
    ((coveredFiber F d).card : ℝ) ≤
      (n + 1 : ℝ) * c ^ n * (1 / c) ^ (∑ j, (d j).val) := by
  let m := ∑ j, (d j).val
  by_cases hm : m ≤ n
  · apply (early_covered_sets_bound n r m hr (coveredFiber F d) ?_ c hc hc2 hroot).trans
      (early_fiber_rate n m hm c (by linarith))
    intro S hS
    obtain ⟨st, hst, heS⟩ := mem_image.mp hS
    obtain ⟨hstF, heD⟩ := mem_filter.mp hst
    obtain ⟨hSN, _, b, hb⟩ := hF st hstF
    rw [heS] at hSN hb
    rw [heD] at hb
    exact ⟨hSN, b, hb⟩
  · have hempty : coveredFiber F d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨st, hst, _⟩ := mem_image.mp hS
      obtain ⟨hstF, heD⟩ := mem_filter.mp hst
      have hh := early_marked_total_le (hF st hstF)
      rw [heD] at hh
      exact hm hh
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- Early vertex bound with an arbitrary support marker z. Optimizing z
recovers the entropy exponent; retaining z avoids any rounding issues. -/
theorem early_state_bound (n ℓ r Q : ℕ) (hr : 1 ≤ r)
    (F : Finset (State n ℓ)) (hF : ∀ st ∈ F, EarlyAdmissible r Q st)
    (c z : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (r - 1)) (hz : 0 < z) (hz1 : z ≤ 1) :
    (F.card : ℝ) ≤ (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) * c ^ n *
      (1 + z / (c - 1)) ^ n / z ^ Q := by
  have hh := weighted_state_card_bound F
    (fun d => (endpointSupport d).card ≤ Q) ((n + 1 : ℝ) * c ^ n)
    (fun d => (1 / c) ^ (∑ j, (d j).val))
    (fun st hst => (hF st hst).2.1)
    (fun d _ => early_covered_fiber_bound n ℓ r Q hr F hF c hc hc2 hroot d)
  have hc0 : 0 < c := by linarith
  have he := endpoint_sum_bound n n Q (1 / c) z (by positivity)
    ((div_lt_one hc0).2 hc) hz hz1
  have hratio : (1 / c) / (1 - 1 / c) = 1 / (c - 1) := by
    field_simp
  rw [hratio] at he
  simp only [mul_one_div] at he
  have hmeta : (Fintype.card (Fin ℓ → Fin (n + 2)) : ℝ) = (n + 2 : ℝ) ^ ℓ := by
    simp
  rw [hmeta] at hh
  change (F.card : ℝ) ≤ (n + 2 : ℝ) ^ ℓ * ((n + 1 : ℝ) * c ^ n) *
    endpointSum n n Q (1 / c) at hh
  calc
    (F.card : ℝ) ≤ _ := hh
    _ ≤ (n + 2 : ℝ) ^ ℓ * ((n + 1 : ℝ) * c ^ n) *
        ((1 + z / (c - 1)) ^ n / z ^ Q) := by
      apply mul_le_mul_of_nonneg_left he
      positivity
    _ = _ := by ring

/-- Residual-class state admissibility, including the retained-state mass test. -/
def ResidualAdmissible {n ℓ : ℕ} (r k Q Δ : ℕ) (st : State n ℓ) : Prop :=
  st.2.1 ⊆ range n ∧ (endpointSupport st.1).card ≤ Q ∧
    ∃ b P, MeasuredReachable r k st.2.1 (∑ j, (st.1 j).val) b P ∧
      st.2.1.card ≤ Δ + P

theorem residual_marked_total_le {n ℓ r k Q Δ : ℕ} {st : State n ℓ}
    (h : ResidualAdmissible r k Q Δ st) :
    (∑ j, (st.1 j).val) ≤ n ∧ (∑ j, (st.1 j).val) ≤ Δ := by
  obtain ⟨hSN, _, b, P, hb, hkeep⟩ := h
  have hsize := (reachable_card (measured_invariants hb).1).1
  have hn := card_le_card hSN
  simp only [card_range] at hn
  exact ⟨by omega, (measured_pruned hb hkeep).2.1⟩

/-- Rewriting the residual prefix bound as a weight on the marked total. -/
theorem residual_fiber_rate (n m Δ : ℕ) (hm : m ≤ n) (hmΔ : m ≤ Δ)
    (c : ℝ) (hc : 1 < c) :
    ((n - m : ℕ) + 1 : ℝ) * c ^ (n - m) / (c - 1) ^ (Δ - m) ≤
      ((n + 1 : ℝ) * c ^ n / (c - 1) ^ Δ) * ((c - 1) / c) ^ m := by
  have hc0 : 0 < c := by linarith
  have ht0 : 0 < c - 1 := by linarith
  have hcN : c ^ (n - m) * c ^ m = c ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have htΔ : (c - 1) ^ (Δ - m) * (c - 1) ^ m = (c - 1) ^ Δ := by
    rw [← pow_add, Nat.sub_add_cancel hmΔ]
  have heq : c ^ (n - m) / (c - 1) ^ (Δ - m) =
      (c ^ n / (c - 1) ^ Δ) * ((c - 1) / c) ^ m := by
    rw [← hcN, ← htΔ, div_pow]
    field_simp
  have hle : ((n - m : ℕ) + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le n m) 1
  calc
    ((n - m : ℕ) + 1 : ℝ) * c ^ (n - m) / (c - 1) ^ (Δ - m) =
        ((n - m : ℕ) + 1 : ℝ) * (c ^ (n - m) / (c - 1) ^ (Δ - m)) := by ring
    _ ≤ (n + 1 : ℝ) * (c ^ (n - m) / (c - 1) ^ (Δ - m)) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ = _ := by rw [heq]; ring

theorem residual_covered_fiber_bound (n ℓ r k Q Δ : ℕ) (hk : 1 ≤ k)
    (F : Finset (State n ℓ)) (hF : ∀ st ∈ F, ResidualAdmissible r k Q Δ st)
    (c : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) (d : Fin n → Fin (n + 1)) :
    ((coveredFiber F d).card : ℝ) ≤
      ((n + 1 : ℝ) * c ^ n / (c - 1) ^ Δ) *
        ((c - 1) / c) ^ (∑ j, (d j).val) := by
  let m := ∑ j, (d j).val
  by_cases hm : m ≤ n ∧ m ≤ Δ
  · apply (residual_covered_sets_bound n r k m Δ hk (coveredFiber F d)
        ?_ c hc hc2 hroot).trans (residual_fiber_rate n m Δ hm.1 hm.2 c hc)
    intro S hS
    obtain ⟨st, hst, heS⟩ := mem_image.mp hS
    obtain ⟨hstF, heD⟩ := mem_filter.mp hst
    obtain ⟨hSN, _, b, P, hb, hkeep⟩ := hF st hstF
    rw [heS] at hSN hb hkeep
    rw [heD] at hb
    exact ⟨hSN, b, P, hb, hkeep⟩
  · have hempty : coveredFiber F d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨st, hst, _⟩ := mem_image.mp hS
      obtain ⟨hstF, heD⟩ := mem_filter.mp hst
      have hh := residual_marked_total_le (hF st hstF)
      rw [heD] at hh
      exact hm hh
    rw [hempty, card_empty, Nat.cast_zero]
    have ht0 : 0 < c - 1 := by linarith
    have hc0 : 0 < c := by linarith
    positivity

/-- Residual vertex bound with support marker z. The factor c-1 in the
endpoint generating function is the cancellation used in eq:residual-rate. -/
theorem residual_state_bound (n ℓ r k Q Δ : ℕ) (hk : 1 ≤ k)
    (F : Finset (State n ℓ)) (hF : ∀ st ∈ F, ResidualAdmissible r k Q Δ st)
    (c z : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) (hz : 0 < z) (hz1 : z ≤ 1) :
    (F.card : ℝ) ≤ (n + 2 : ℝ) ^ ℓ * (n + 1 : ℝ) * c ^ n *
      (1 + z * (c - 1)) ^ n / ((c - 1) ^ Δ * z ^ Q) := by
  have hh := weighted_state_card_bound F
    (fun d => (endpointSupport d).card ≤ Q) ((n + 1 : ℝ) * c ^ n / (c - 1) ^ Δ)
    (fun d => ((c - 1) / c) ^ (∑ j, (d j).val))
    (fun st hst => (hF st hst).2.1)
    (fun d _ => residual_covered_fiber_bound n ℓ r k Q Δ hk F hF c hc hc2 hroot d)
  have hc0 : 0 < c := by linarith
  have ht0 : 0 < c - 1 := by linarith
  have he := endpoint_sum_bound n n Q ((c - 1) / c) z (by positivity)
    ((div_lt_one hc0).2 (by linarith)) hz hz1
  have hratio : ((c - 1) / c) / (1 - (c - 1) / c) = c - 1 := by
    field_simp
    ring
  rw [hratio] at he
  have hmeta : (Fintype.card (Fin ℓ → Fin (n + 2)) : ℝ) = (n + 2 : ℝ) ^ ℓ := by simp
  rw [hmeta] at hh
  change (F.card : ℝ) ≤ (n + 2 : ℝ) ^ ℓ * ((n + 1 : ℝ) * c ^ n / (c - 1) ^ Δ) *
    endpointSum n n Q ((c - 1) / c) at hh
  calc
    (F.card : ℝ) ≤ _ := hh
    _ ≤ (n + 2 : ℝ) ^ ℓ * ((n + 1 : ℝ) * c ^ n / (c - 1) ^ Δ) *
        ((1 + z * (c - 1)) ^ n / z ^ Q) := by
      apply mul_le_mul_of_nonneg_left he
      positivity
    _ = _ := by ring

end Permanent
