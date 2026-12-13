import Slices
import Permanent.ClassAutomaton

open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

namespace Charges

/-- Summing the already checked charged slices over the two history indices.
    The indices are bounded by n because the covered set lies in `range n`. -/
theorem charged_union {c z A W L D : ℝ} (hv : Valid c z A W L D)
    (n : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (F : Finset ((Fin n → Fin (n+1)) × (Finset ℕ × Y)))
    (hF : ∀ st ∈ F, st.2.1 ⊆ range n ∧
      ∃ b t : ℕ, let m := ∑ j, (st.1 j).val;
        range (m+b) ⊆ st.2.1 ∧ st.2.1.card = m+b+t ∧
        W*t + D*(Permanent.endpointSupport st.1).card + A*n ≤
          988737*(n:ℝ) + L*b) :
    (F.card:ℝ) ≤ (n+1:ℝ)^2 * (Fintype.card Y:ℝ) *
      (2:ℝ)^((988737/1000000:ℝ)*n) := by
  let I := (range (n+1)).product (range (n+1))
  let sl := fun p : ℕ × ℕ => F.filter fun st =>
    let m := ∑ j, (st.1 j).val
    range (m+p.1) ⊆ st.2.1 ∧ st.2.1.card = m+p.1+p.2 ∧
      W*p.2 + D*(Permanent.endpointSupport st.1).card + A*n ≤
        988737*(n:ℝ) + L*p.1
  have hcover : F ⊆ I.biUnion sl := by
    intro st hst
    obtain ⟨hSN,b,t,hp,hs,he⟩ := hF st hst
    have hcard : st.2.1.card ≤ n := by simpa using card_le_card hSN
    have hb : b < n+1 := by omega
    have ht : t < n+1 := by omega
    apply mem_biUnion.mpr
    refine ⟨(b,t),mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr ht⟩,?_⟩
    exact mem_filter.mpr ⟨hst,hp,hs,he⟩
  have hsl (p : ℕ × ℕ) :
      ((sl p).card:ℝ) ≤ (Fintype.card Y:ℝ) * (2:ℝ)^((988737/1000000:ℝ)*n) := by
    apply charged_slice hv n p.1 p.2 (sl p)
    intro st hst
    obtain ⟨hmem,hp,hs,he⟩ := mem_filter.mp hst
    exact ⟨(hF st hmem).1,hp,hs,he⟩
  have hc : F.card ≤ ∑ p ∈ I, (sl p).card :=
    (card_le_card hcover).trans (card_biUnion_le)
  calc
    (F.card:ℝ) ≤ ∑ p ∈ I, ((sl p).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _p ∈ I, (Fintype.card Y:ℝ) * (2:ℝ)^((988737/1000000:ℝ)*n) :=
      sum_le_sum (fun p _ => hsl p)
    _ = _ := by
      simp [I, pow_two]
      ring

end Charges

namespace Permanent.ClassData

/-- A reachable, retained state has an unsaturated charge for the current
    strategy; its charge pays for all direct-block rows beyond their minima. -/
theorem reachable_fee_history {n : ℕ} (D : ClassData n 3) (W L : ℕ)
    (hfee : ∀ u, u ≤ D.cutoff → W*(u-1) ≤ L + D.fee D.idx u)
    {st : State n 3} (h : D.Reachable D.keep st) :
    ∃ b t : ℕ, HasPrefix st.2.1 (D.markedTotal st+b) ∧
      st.2.1.card = D.markedTotal st+b+t ∧
      W*t ≤ L*b + (st.2.2 D.idx).val := by
  induction h with
  | initial hk =>
    refine ⟨0,0,?_,?_,?_⟩ <;> simp [initial,markedTotal,HasPrefix]
  | @step st choice hr hen hk ih =>
    obtain ⟨b,t,hp,hs,he⟩ := ih
    cases choice with
    | inl B =>
      have hBcap := (mem_filter.mp B.property).2
      have hBpos : 1 ≤ B.val.card := by
        obtain ⟨i,hi,_⟩ := hen.2
        exact card_pos.mpr ⟨i,hi⟩
      have hcounter : ((D.smallTarget st B.val).2.2 D.idx).val =
          (st.2.2 D.idx).val + D.fee D.idx B.val.card := by
        change min (D.budget D.idx+1)
          ((st.2.2 D.idx).val + D.fee D.idx B.val.card) = _
        have hh := hk
        change min (D.budget D.idx+1)
          ((st.2.2 D.idx).val + D.fee D.idx B.val.card) + _ ≤ _ at hh
        omega
      refine ⟨b+1,t+(B.val.card-1),?_,?_,?_⟩
      · simpa [target,smallTarget,markedTotal,Nat.add_assoc] using prefix_step hp hen
      · change (st.2.1 ∪ B.val).card = D.markedTotal st + (b+1) + (t+(B.val.card-1))
        rw [card_union_of_disjoint hen.1]
        omega
      · change W*(t+(B.val.card-1)) ≤ L*(b+1) + ((D.smallTarget st B.val).2.2 D.idx).val
        rw [hcounter]
        have hf := hfee B.val.card hBcap
        simp only [Nat.mul_add,Nat.mul_one]
        omega
    | inr ij =>
      obtain ⟨i,j⟩ := ij
      refine ⟨b,t,?_,?_,he⟩
      · change HasPrefix (st.2.1 ∪ {i.val}) (D.markedTotal (D.markedTarget st i j)+b)
        rw [markedTarget_total D st i j hen.2]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using prefix_step hp hen.1
      · change (st.2.1 ∪ {i.val}).card = D.markedTotal (D.markedTarget st i j)+b+t
        rw [markedTarget_total D st i j hen.2,card_union_of_disjoint hen.1.1,card_singleton]
        omega

/-- The concrete retained states satisfy the charged-slice exponent. -/
theorem fee_state_bound {n : ℕ} (D : ClassData n 3) (c z : ℝ) (A W L : ℕ)
    (hv : Charges.Valid c z (A:ℝ) (W:ℝ) (L:ℝ) (D.late D.idx:ℝ))
    (hbudget : D.budget D.idx + A*n = 988737*n)
    (hfee : ∀ u, u ≤ D.cutoff → W*(u-1) ≤ L + D.fee D.idx u) :
    ((D.states D.keep).card:ℝ) ≤ (n+1:ℝ)^2 * (654958*n+2:ℝ)^3 *
      (2:ℝ)^((988737/1000000:ℝ)*n) := by
  have hh := Charges.charged_union hv n (D.states D.keep) (by
    intro st hst
    have hr := (D.mem_states D.keep st).mp hst
    obtain ⟨b,t,hp,hs,he⟩ := reachable_fee_history D W L hfee hr
    refine ⟨(D.reachable_history D.keep hr).1,b,t,hp,hs,?_⟩
    have hk := D.reachable_kept D.keep hr
    have hn : W*t + D.late D.idx*(endpointSupport st.1).card + A*n ≤
        988737*n + L*b := by
      unfold keep at hk
      omega
    exact_mod_cast hn)
  simpa using hh

#print axioms reachable_fee_history
#print axioms fee_state_bound

end Permanent.ClassData
