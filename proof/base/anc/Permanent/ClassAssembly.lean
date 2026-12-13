import Permanent.ScheduleMass

/-! All cutoff graph outputs sum to the permanent. This is the complete
algebraic correctness statement before elementary-label expansion. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

theorem largeStarCount_cap {n : ℕ} (r : ℕ) (P : CompletionPartition n) :
    largeStarCount r P ≤ n / (r + 1) := by
  let F := P.parts.filter (fun B => r < B.card)
  have hl : F.card * (r + 1) ≤ n := by
    calc
      F.card * (r + 1) = ∑ _B ∈ F, (r + 1) := by simp
      _ ≤ ∑ B ∈ F, B.card := by
        apply sum_le_sum
        intro B hB
        have := (mem_filter.mp hB).2
        omega
      _ ≤ ∑ B ∈ P.parts, B.card := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = n := by simpa using P.sum_card_parts
  exact (Nat.le_div_iff_mul_le (by omega)).2 hl

theorem earlyData_class_filter {n ℓ : ℕ} (cutoffs : Fin ℓ → ℕ) (H : Fin ℓ → Fin (n + 1))
    (i : Fin ℓ) (P : CompletionPartition n) :
    (largeStarCount (ClassData.earlyData cutoffs H i).cutoff P ≤ (ClassData.earlyData cutoffs H i).maxLarge ∧
      ∀ s, ((ClassData.earlyData cutoffs H i).threshold s).val <
        largeStarCount ((ClassData.earlyData cutoffs H i).tests s) P) ↔
      FirstPassing (fun j => largeStarCount (cutoffs j) P ≤ (H j).val) i := by
  constructor
  · rintro ⟨hi, hprev⟩
    refine ⟨hi, ?_⟩
    intro j hji hj
    let s : Fin i.val := ⟨j.val, hji⟩
    have hh := hprev s
    have he : (⟨s.val, s.isLt.trans i.isLt⟩ : Fin ℓ) = j := Fin.ext rfl
    change (H ⟨s.val, s.isLt.trans i.isLt⟩).val < largeStarCount (cutoffs ⟨s.val, s.isLt.trans i.isLt⟩) P at hh
    rw [he] at hh
    omega
  · intro h
    refine ⟨h.1, fun s => ?_⟩
    let j : Fin ℓ := ⟨s.val, s.isLt.trans i.isLt⟩
    exact Nat.lt_of_not_ge (h.2 j s.isLt)

/-- Algebraic correctness of the entire multiscale construction, including
the residual graph's actual telescoping-weight pruning. -/
theorem permanent_eq_class_graph_outputs {n ℓ : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) (cutoffs : Fin ℓ → ℕ) (H : Fin ℓ → Fin (n + 1))
    (hstrict : StrictMono cutoffs) (cap : ℕ) (hcap : ∀ j, cutoffs j < cap)
    (t : ℕ → ℕ) (ht : Monotone t) (h0 : t 0 = 0)
    (htests : ∀ s : Fin ℓ, cutoffs s + 1 = t (s.val + 1)) :
    permanent A =
      (∑ i : Fin ℓ,
        (ClassData.earlyData cutoffs H i).evaluate A
          ((ClassData.earlyData cutoffs H i).directGraph (ClassData.earlyData cutoffs H i).retainSupport).output) +
      (ClassData.residualData cutoffs H cap).evaluate A
        ((ClassData.residualData cutoffs H cap).directGraph
          ((ClassData.residualData cutoffs H cap).retainResidual (scheduleWeights t ℓ) (t ℓ))).output := by
  have hearly (i : Fin ℓ) := (ClassData.earlyData cutoffs H i).early_class_graph_correct
    (fun s => hstrict (show (⟨s.val, s.isLt.trans i.isLt⟩ : Fin ℓ) < i from s.isLt)) A
  have hres := scheduled_residual_graph_correct (ClassData.residualData cutoffs H cap)
    hcap t ht h0 htests A
  simp_rw [hearly]
  rw [hres, permanent_class_decomposition A cutoffs H]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro P _
    have hf := earlyData_class_filter cutoffs H i P
    by_cases hp : FirstPassing (fun j => largeStarCount (cutoffs j) P ≤ (H j).val) i
    · rw [ite_eq_left hp, ite_eq_left (hf.mpr hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hh => hp (hf.mp hh))]
  · apply sum_congr rfl
    intro P _
    have hq := largeStarCount_cap cap P
    have hf : (largeStarCount (ClassData.residualData cutoffs H cap).cutoff P ≤
          (ClassData.residualData cutoffs H cap).maxLarge ∧
        ∀ s, ((ClassData.residualData cutoffs H cap).threshold s).val <
          largeStarCount ((ClassData.residualData cutoffs H cap).tests s) P) ↔
        ResidualClass (fun s => largeStarCount (cutoffs s) P ≤ (H s).val) := by
      simp only [ClassData.residualData, hq, true_and, ResidualClass, not_le]
    by_cases hp : ResidualClass (fun s => largeStarCount (cutoffs s) P ≤ (H s).val)
    · rw [ite_eq_left hp, ite_eq_left (hf.mpr hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hh => hp (hf.mp hh))]

end
end Permanent
