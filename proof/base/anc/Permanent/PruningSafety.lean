import Permanent.CompletionRelabel
import Permanent.PartitionSplit

/-! Concrete termwise pruning criteria. The weighted test is derived from
actual future disjoint small stars; the support test is monotone along
all enabled state transitions. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

namespace ClassData
variable {n ℓ : ℕ}

/-- Marked endpoint counts never decrease under any state transition. -/
theorem target_endpoint_mono (D : ClassData n ℓ) (st : State n ℓ) (c : D.Choice)
    (j : Fin n) : (st.1 j).val ≤ ((D.target st c).1 j).val := by
  cases c with
  | inl B => exact le_rfl
  | inr ij =>
    change (st.1 j).val ≤ ((Function.update st.1 ij.2
      ⟨min n ((st.1 ij.2).val + 1), _⟩) j).val
    simp only [Function.update_apply]
    split_ifs with hj
    · subst j
      exact le_min (by have := (st.1 ij.2).isLt; omega) (Nat.le_succ _)
    · exact le_rfl

theorem target_support_subset (D : ClassData n ℓ) (st : State n ℓ) (c : D.Choice) :
    endpointSupport st.1 ⊆ endpointSupport (D.target st c).1 := by
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hn := (mem_filter.mp hj).2
  have hm := D.target_endpoint_mono st c j
  intro hz
  have hv : ((D.target st c).1 j).val = 0 := by rw [hz]; rfl
  apply hn
  apply Fin.ext
  change (st.1 j).val = 0
  omega

/-- Any accepted terminal completion forces every earlier support size
in a transition chain to pass the support cap. -/
theorem support_pruning_safe (D : ClassData n ℓ) {st final : State n ℓ}
    (hchain : Relation.ReflTransGen (fun a b => ∃ c : D.Choice, D.target a c = b) st final)
    (hsupport : (endpointSupport final.1).card ≤ D.maxLarge) :
    (endpointSupport st.1).card ≤ D.maxLarge := by
  have hsub : endpointSupport st.1 ⊆ endpointSupport final.1 := by
    clear hsupport
    induction hchain with
    | refl => exact Subset.refl _
    | @tail b c hchain hstep ih =>
      obtain ⟨choice, rfl⟩ := hstep
      exact ih.trans (D.target_support_subset b choice)
  exact (card_le_card hsub).trans hsupport

/-- The actual residual label test (in its equivalent addition form). -/
def retainResidual (D : ClassData n ℓ) (β : Fin ℓ → ℕ) (k : ℕ)
    (st : State n ℓ) : Prop :=
  (endpointSupport st.1).card ≤ D.maxLarge ∧
    st.2.1.card + D.requirementMass β st ≤ n + k * D.maxLarge

/-- The exact paper test is equivalent on all valid covered sets. -/
theorem retainResidual_iff (D : ClassData n ℓ) (β : Fin ℓ → ℕ) (k : ℕ)
    (st : State n ℓ) (hSN : st.2.1 ⊆ range n) :
    D.retainResidual β k st ↔
      (endpointSupport st.1).card ≤ D.maxLarge ∧
      D.requirementMass β st ≤ n - st.2.1.card + k * D.maxLarge := by
  have hc := card_le_card hSN
  simp only [card_range] at hc
  unfold retainResidual
  omega

/-- Every accepted future forest satisfies the weighted pruning test.
Future small stars are actual disjoint subsets of the unused leaves. -/
theorem residual_forest_pruning_safe (D : ClassData n ℓ) (β : Fin ℓ → ℕ) (k : ℕ)
    (hβ : ∑ s, β s = k)
    (hmass : ∀ b, (∑ s, β s * (if D.tests s < b then 1 else 0)) ≤ b)
    (st : State n ℓ) (hSN : st.2.1 ⊆ range n)
    (future : Finset (Finset ℕ))
    (hdisjoint : (future : Set (Finset ℕ)).PairwiseDisjoint id)
    (hfuture : ∀ B ∈ future, B ⊆ range n \ st.2.1)
    (q : ℕ) (hq : q ≤ D.maxLarge)
    (htests : ∀ s, (st.2.2 s).val ≤
      (future.filter (fun B => D.tests s < B.card)).card + q) :
    D.requirementMass β st ≤ n - st.2.1.card + k * D.maxLarge := by
  have hleaves : (∑ B : future, B.val.card) ≤ n - st.2.1.card := by
    rw [sum_coe_sort]
    have hcard : (future.biUnion id).card = ∑ B ∈ future, B.card := by
      simpa using card_biUnion hdisjoint
    rw [← hcard]
    calc
      (future.biUnion id).card ≤ (range n \ st.2.1).card := by
        apply card_le_card
        intro i hi
        obtain ⟨B, hB, hiB⟩ := mem_biUnion.mp hi
        exact hfuture B hB hiB
      _ = _ := by rw [card_sdiff_of_subset hSN, card_range]
  have htestsum (s : Fin ℓ) : (∑ B : future, if D.tests s < B.val.card then 1 else 0) =
      (future.filter fun B => D.tests s < B.card).card := by
    rw [Finset.sum_coe_sort future (fun B : Finset ℕ =>
      if D.tests s < B.card then (1 : ℕ) else 0), ← sum_filter]
    simp
  apply safe_pruning β (fun s => (st.2.2 s).val)
    (fun B : future => fun s => if D.tests s < B.val.card then 1 else 0)
    (fun B : future => B.val.card) q D.maxLarge (n - st.2.1.card) k hβ
  · intro s
    rw [htestsum]
    exact htests s
  · intro B
    exact hmass B.val.card
  · exact hleaves
  · exact hq

end ClassData
end
end Permanent
