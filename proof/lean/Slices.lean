import Charges

namespace Charges
open Finset Permanent
noncomputable section
set_option maxHeartbeats 3000000

theorem transfer {c z A W L D : ℝ} (hv : Valid c z A W L D)
    (n m b t q : ℕ) (hlen : m+b ≤ n)
    (hfee : W*t + D*q + A*n ≤ 988737*(n:ℝ) + L*b) :
    c^(n-(m+b)) / (c-1)^t ≤
    ((2:ℝ)^((988737/1000000:ℝ)*n) / (1+z/(c-1))^n) * (z^q*(1/c)^m) := by
  have hc : 0 < c := by linarith [hv.hc]
  have ht : 0 < c-1 := by linarith [hv.hc]
  have hz := hv.hz
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_rpow (by norm_num),Real.log_div (by norm_num) (by positivity),
      Real.log_one,Nat.cast_sub hlen,Nat.cast_add]
  have h1 := mul_le_mul_of_nonneg_right hv.fixed (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h2 := mul_le_mul_of_nonneg_right hv.slope (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have h3 := mul_le_mul_of_nonneg_right hv.credit (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have h4 := mul_le_mul_of_nonneg_right hv.deferred (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  have h5 := mul_le_mul_of_nonneg_right hfee (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [h1,h2,h3,h4,h5]

theorem count_sets {c : ℝ} (hc : 1<c) (hc2 : c<2)
    (n p t : ℕ) (hp : p ≤ n) (U : Finset (Finset ℕ))
    (hU : ∀ S ∈ U, S ⊆ range n ∧ range p ⊆ S ∧ S.card = p+t) :
    (U.card:ℝ) ≤ c^(n-p)/(c-1)^t := by
  have h : U.card ≤ (((range n \ range p).powerset).filter fun T => T.card ≤ t).card := by
    apply card_le_card_of_injOn (fun S : Finset ℕ => S \ range p)
    · intro S hS
      obtain ⟨he,hp',hs⟩ := hU S hS
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (sdiff_subset_sdiff he (Subset.refl _)),?_⟩
      rw [card_sdiff_of_subset hp',card_range,hs]
      omega
    · intro S hS T hT heq
      exact strip_prefix_injective _ _ _ (hU S hS).2.1 (hU T hT).2.1 heq
  have hb := small_subsets_bound (range n \ range p) t (c-1) (by linarith) (by linarith)
  rw [card_sdiff_of_subset (range_mono hp),card_range,card_range,
    show 1 + (c-1) = c by ring] at hb
  exact le_trans (by exact_mod_cast h) hb

theorem charged_slice {c z A W L D : ℝ} (hv : Valid c z A W L D)
    (n b t : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (F : Finset ((Fin n → Fin (n+1)) × (Finset ℕ × Y)))
    (hF : ∀ st ∈ F, let m := ∑ j,(st.1 j).val;
                     st.2.1 ⊆ range n ∧ range (m+b) ⊆ st.2.1 ∧
                     st.2.1.card = m+b+t ∧
                     W*t + D*(endpointSupport st.1).card + A*n ≤ 988737*(n:ℝ) + L*b) :
    (F.card:ℝ) ≤ (Fintype.card Y:ℝ) * (2:ℝ)^((988737/1000000:ℝ)*n) := by
  have hc : 0 < c := by linarith [hv.hc]
  have ht : 0 < c-1 := by linarith [hv.hc]
  have hz := hv.hz
  let K : ℝ := (2:ℝ)^((988737/1000000:ℝ)*n) / (1+z/(c-1))^n
  let wt := fun d : Fin n → Fin (n+1) => z^(endpointSupport d).card * (1/c)^(∑ j,(d j).val)
  have hf (d : Fin n → Fin (n+1)) (_ : True) :
      ((coveredFiber F d).card:ℝ) ≤ K * wt d := by
    by_cases h : (coveredFiber F d).Nonempty
    · let m := ∑ j,(d j).val
      have hh (S : Finset ℕ) (hS : S ∈ coveredFiber F d) :
          S ⊆ range n ∧ range (m+b) ⊆ S ∧ S.card = m+b+t ∧
          W*t + D*(endpointSupport d).card + A*n ≤ 988737*(n:ℝ) + L*b := by
        obtain ⟨st,hst,rfl⟩ := mem_image.mp hS
        obtain ⟨hs,hd⟩ := mem_filter.mp hst
        subst d
        exact hF st hs
      obtain ⟨S,hS⟩ := h
      obtain ⟨hu,hs,_,he⟩ := hh S hS
      have hp : m+b ≤ n := by simpa using card_le_card (hs.trans hu)
      exact (count_sets hv.hc hv.hc2 n (m+b) t hp _ (fun s hmem =>
        ⟨(hh s hmem).1,(hh s hmem).2.1,(hh s hmem).2.2.1⟩)).trans
          (transfer hv n m b t (endpointSupport d).card hp he)
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      unfold K wt
      positivity
  have hstate := weighted_state_card_bound F (fun _ => True) K wt (fun _ _ => trivial) hf
  simp only [ite_true] at hstate
  have hgen : (∑ d, wt d) ≤ (1+z/(c-1))^n := by
    have hgeom := positive_geometric_bound n (1/c) (by positivity)
      ((div_lt_one hc).mpr hv.hc)
    have hid : (1/c)/(1-1/c)=1/(c-1) := by field_simp
    rw [hid] at hgeom
    have he := endpoint_generating n n (1/c) z
    simp_rw [endpoint_monomial] at he
    unfold wt
    rw [he]
    apply pow_le_pow_left₀
    · positivity
    · have := mul_le_mul_of_nonneg_left hgeom hz.le
      rw [← mul_div_assoc, mul_one] at this
      linarith
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    (F.card:ℝ) ≤ _ := hstate
    _ ≤ (Fintype.card Y:ℝ)*K*(1+z/(c-1))^n :=
        mul_le_mul_of_nonneg_left hgen (mul_nonneg (Nat.cast_nonneg _) hK)
    _ = _ := by
      rw [mul_assoc]
      unfold K
      rw [div_mul_cancel₀ _ (by positivity)]

#print axioms transfer
#print axioms count_sets
#print axioms charged_slice
end
end Charges
