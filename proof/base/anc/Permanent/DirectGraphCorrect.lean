import Permanent.ClassGraphCertificate
import Permanent.RejectedContinuation

/-! Correctness of the concrete direct-terminal class graph. Structural
pruning is isolated as an algebraic zero-continuation condition. The
support-pruned early classes instantiate it without further hypotheses. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

namespace ClassData
variable {n ℓ : ℕ} {R : Type*} [CommRing R]

theorem reachable_forget_keep (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    {st : State n ℓ} (h : D.Reachable keep st) : D.Reachable (fun _ => True) st := by
  induction h with
  | initial hk => exact .initial trivial
  | step c hr hen hk ih => exact .step c ih hen trivial

theorem no_enabled_terminal (D : ClassData n ℓ) (st : State n ℓ)
    (hfull : st.2.1 = range n) (c : D.Choice) : ¬ D.Enabled st c := by
  intro h
  cases c with
  | inl B =>
    obtain ⟨hd, i, hi, _⟩ := h
    have hin := mem_powerset.mp (mem_filter.mp B.property).1 hi
    exact disjoint_left.mp hd (hfull.symm ▸ hin) hi
  | inr ij =>
    exact disjoint_left.mp h.1.1 (hfull.symm ▸ mem_range.mpr ij.1.isLt) (mem_singleton_self _)

theorem exists_least_unused (D : ClassData n ℓ) (st : State n ℓ)
    (hSN : st.2.1 ⊆ range n) (hnot : st.2.1 ≠ range n) :
    ∃ i : Fin n, i.val ∉ st.2.1 ∧ ∀ k < i.val, k ∈ st.2.1 := by
  have hne : (range n \ st.2.1).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hsub : range n ⊆ st.2.1 := sdiff_eq_empty_iff_subset.mp he
    exact hnot (subset_antisymm hSN hsub)
  let k := (range n \ st.2.1).min' hne
  have hk := (range n \ st.2.1).min'_mem hne
  have hkN : k < n := mem_range.mp (mem_sdiff.mp hk).1
  refine ⟨⟨k, hkN⟩, (mem_sdiff.mp hk).2, ?_⟩
  intro t ht
  change t < k at ht
  by_contra htc
  have htN : t < n := by omega
  have hmem : t ∈ range n \ st.2.1 := mem_sdiff.mpr ⟨mem_range.mpr htN, htc⟩
  have hle := (range n \ st.2.1).min'_le t hmem
  change k ≤ t at hle
  omega

/-- If every structurally rejected target has zero continuation, the
actual graph computes the source continuation. -/
theorem direct_graph_correct_of_rejection (D : ClassData n ℓ) (keep : State n ℓ → Prop)
    (A : Fin n → Fin n → R)
    (hzero : ∀ st, D.Reachable (fun _ => True) st → ¬ keep st → stateContinuation D st A = 0) :
    D.evaluate A (D.directGraph keep).output = stateContinuation D D.initial A := by
  apply D.graph_correct_of_continuation keep D.directCompletion A (fun st => stateContinuation D st A)
  · exact hzero D.initial (.initial trivial)
  · intro st hst
    have hr := (D.mem_states keep st).mp hst
    have hr0 := D.reachable_forget_keep keep hr
    obtain ⟨hSN, _⟩ := D.reachable_history keep hr
    obtain ⟨T⟩ := reachable_state_realization D keep hr
    by_cases hfull : st.2.1 = range n
    · rw [ite_eq_left hfull]
      have hz : (∑ c : D.Choice, if D.Enabled st c ∧ keep (D.target st c) then
          D.choiceValue A c * stateContinuation D (D.target st c) A else 0) = 0 := by
        apply sum_eq_zero
        intro c _
        exact ite_eq_right (fun hh => D.no_enabled_terminal st hfull c hh.1)
      rw [hz, add_zero]
      exact stateContinuation_terminal_cast D st hfull A
    · rw [ite_eq_right hfull, zero_add]
      obtain ⟨i, hi, hleast⟩ := D.exists_least_unused st hSN hfull
      rw [stateContinuation_choice_recurrence D st T A hSN i hi hleast]
      apply sum_congr rfl
      intro c _
      by_cases hen : D.Enabled st c
      · rw [ite_eq_left hen]
        by_cases hk : keep (D.target st c)
        · rw [ite_eq_left ⟨hen, hk⟩]
        · rw [ite_eq_right (fun hh => hk hh.2), hzero (D.target st c) (.step c hr0 hen trivial) hk, mul_zero]
      · rw [ite_eq_right hen, ite_eq_right (fun hh => hen hh.1)]

/-- The support cap is a sound structural retention predicate. -/
def retainSupport (D : ClassData n ℓ) (st : State n ℓ) : Prop :=
  (endpointSupport st.1).card ≤ D.maxLarge

/-- Every early cutoff graph computes exactly its filtered Binet--Minc
contribution over every commutative ring. -/
theorem early_class_graph_correct (D : ClassData n ℓ) (htests : ∀ s, D.tests s < D.cutoff)
    (A : Fin n → Fin n → R) :
    D.evaluate A (D.directGraph D.retainSupport).output =
      ∑ P : CompletionPartition n,
        if largeStarCount D.cutoff P ≤ D.maxLarge ∧
            (∀ s, (D.threshold s).val < largeStarCount (D.tests s) P) then
          starForestWeight A P else 0 := by
  apply (D.direct_graph_correct_of_rejection D.retainSupport A ?_).trans
    (stateContinuation_source D htests A)
  intro st _ hbad
  apply stateContinuation_zero_of_support D st A
  exact Nat.lt_of_not_ge hbad

end ClassData
end
end Permanent
