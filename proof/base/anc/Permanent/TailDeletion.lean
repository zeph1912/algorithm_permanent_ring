import Permanent.PrefixCounting

/-! Deleting a forced covered prefix is an injective reduction to the
prefix-constrained subset families. This connects the state-history
invariants to the counting estimate for both early and residual classes. -/
namespace Permanent
open Finset

/-- Delete the first m leaves and renumber the remaining ones from zero. -/
def deletePrefix (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S \ range m).image fun i => i - m

theorem deletePrefix_mem {m : ℕ} {S : Finset ℕ} {j : ℕ} :
    j ∈ deletePrefix m S ↔ j + m ∈ S := by
  unfold deletePrefix
  constructor
  · intro hj
    obtain ⟨i, hi, he⟩ := mem_image.mp hj
    obtain ⟨hiS, him⟩ := mem_sdiff.mp hi
    have hmi : m ≤ i := by simpa using him
    have hij : j + m = i := by omega
    simpa [hij] using hiS
  · intro hj
    apply mem_image.mpr
    exact ⟨j + m, mem_sdiff.mpr ⟨hj, by simp⟩, by omega⟩

theorem deletePrefix_subset {N m : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ range N) : deletePrefix m S ⊆ range (N - m) := by
  intro j hj
  have h := mem_range.mp (hSN (deletePrefix_mem.mp hj))
  exact mem_range.mpr (by omega)

theorem deletePrefix_card {m : ℕ} {S : Finset ℕ} (hm : range m ⊆ S) :
    (deletePrefix m S).card = S.card - m := by
  unfold deletePrefix
  rw [card_image_of_injOn, card_sdiff_of_subset hm, card_range]
  intro a ha b hb he
  have ha' := (mem_sdiff.mp ha).2
  have hb' := (mem_sdiff.mp hb).2
  simp only [mem_range, not_lt] at ha' hb'
  change a - m = b - m at he
  omega

theorem deletePrefix_injective {m : ℕ} {S T : Finset ℕ}
    (hS : range m ⊆ S) (hT : range m ⊆ T)
    (he : deletePrefix m S = deletePrefix m T) : S = T := by
  ext i
  by_cases hi : i < m
  · exact iff_of_true (hS (mem_range.mpr hi)) (hT (mem_range.mpr hi))
  · have h := Finset.ext_iff.mp he (i - m)
    rw [deletePrefix_mem, deletePrefix_mem] at h
    simpa [Nat.sub_add_cancel (by omega : m ≤ i)] using h

theorem deletePrefix_hasPrefix {m p : ℕ} {S : Finset ℕ}
    (hp : HasPrefix S (m + p)) : HasPrefix (deletePrefix m S) p := by
  intro j hj
  apply deletePrefix_mem.mpr
  apply hp
  have hjp := mem_range.mp hj
  exact mem_range.mpr (by omega)

/-- Any structurally reachable covered set at a fixed marked total maps to
one of the subsets counted by the early bound. -/
theorem reachable_deletePrefix {N r m b : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ range N) (h : Reachable r S m b) :
    deletePrefix m S ∈ prefixConstrained (N - m) 0 r := by
  have hprefix := reachable_prefix h
  have hbound := reachable_card h
  have hm : range m ⊆ S := (range_mono (by omega : m ≤ m + b)).trans hprefix
  have hcard := deletePrefix_card hm
  have htail := deletePrefix_hasPrefix hprefix
  have hsub := deletePrefix_subset (m := m) hSN
  have hb : b ≤ N - m := by
    have hlen := card_le_card hprefix
    have hn := card_le_card hSN
    simp only [card_range] at hlen hn
    omega
  have hcp : b ≤ coveredPrefix (N - m) (deletePrefix m S) :=
    Nat.le_findGreatest hb htail
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr hsub, ?_⟩
  simp only [zero_add]
  rw [hcard]
  exact (by omega : S.card - m ≤ r * b).trans (Nat.mul_le_mul_left _ hcp)

/-- A retained residual state maps to the stronger family with budget Δ-m. -/
theorem pruned_deletePrefix {N r k m b P Δ : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ range N) (h : MeasuredReachable r k S m b P)
    (hkeep : S.card ≤ Δ + P) :
    m ≤ Δ ∧ deletePrefix m S ∈ prefixConstrained (N - m) (Δ - m) k := by
  obtain ⟨hprefix, hmΔ, hsize⟩ := measured_pruned h hkeep
  refine ⟨hmΔ, mem_filter.mpr ⟨mem_powerset.mpr (deletePrefix_subset hSN), ?_⟩⟩
  have hm : range m ⊆ S := (range_mono (by omega : m ≤ m + b)).trans hprefix
  rw [deletePrefix_card hm]
  have hb : b ≤ N - m := by
    have hlen := card_le_card hprefix
    have hn := card_le_card hSN
    simp only [card_range] at hlen hn
    omega
  have hcp : b ≤ coveredPrefix (N - m) (deletePrefix m S) :=
    Nat.le_findGreatest hb (deletePrefix_hasPrefix hprefix)
  exact hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcp) _)

/-- Early-class covered-set count for an arbitrary family of reachable
states with fixed total marked count m. -/
theorem early_covered_sets_bound (N r m : ℕ) (hr : 1 ≤ r)
    (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, S ⊆ range N ∧ ∃ b, Reachable r S m b)
    (c : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (r - 1)) :
    (F.card : ℝ) ≤ ((N - m : ℕ) + 1 : ℝ) * c ^ (N - m) := by
  have hcard : F.card ≤ (prefixConstrained (N - m) 0 r).card := by
    apply card_le_card_of_injOn (deletePrefix m)
    · intro S hS
      obtain ⟨hSN, b, hb⟩ := hF S hS
      exact reachable_deletePrefix hSN hb
    · intro S hS T hT he
      obtain ⟨_, bS, hbS⟩ := hF S hS
      obtain ⟨_, bT, hbT⟩ := hF T hT
      exact deletePrefix_injective
        ((range_mono (Nat.le_add_right m bS)).trans (reachable_prefix hbS))
        ((range_mono (Nat.le_add_right m bT)).trans (reachable_prefix hbT)) he
  calc
    (F.card : ℝ) ≤ ((prefixConstrained (N - m) 0 r).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ((N - m : ℕ) + 1 : ℝ) * c ^ (N - m) := by
      simpa using prefix_constrained_bound (N - m) 0 r hr c hc hc2 hroot

/-- Residual covered-set count for an arbitrary family of retained states
with fixed marked total m. -/
theorem residual_covered_sets_bound (N r k m Δ : ℕ) (hk : 1 ≤ k)
    (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, S ⊆ range N ∧
      ∃ b P, MeasuredReachable r k S m b P ∧ S.card ≤ Δ + P)
    (c : ℝ) (hc : 1 < c) (hc2 : c < 2)
    (hroot : 1 ≤ c * (c - 1) ^ (k - 1)) :
    (F.card : ℝ) ≤ ((N - m : ℕ) + 1 : ℝ) * c ^ (N - m) / (c - 1) ^ (Δ - m) := by
  have hcard : F.card ≤ (prefixConstrained (N - m) (Δ - m) k).card := by
    apply card_le_card_of_injOn (deletePrefix m)
    · intro S hS
      obtain ⟨hSN, b, P, hb, hkeep⟩ := hF S hS
      exact (pruned_deletePrefix hSN hb hkeep).2
    · intro S hS T hT he
      obtain ⟨_, bS, PS, hbS, _⟩ := hF S hS
      obtain ⟨_, bT, PT, hbT, _⟩ := hF T hT
      exact deletePrefix_injective
        ((range_mono (Nat.le_add_right m bS)).trans
          (reachable_prefix (measured_invariants hbS).1))
        ((range_mono (Nat.le_add_right m bT)).trans
          (reachable_prefix (measured_invariants hbT).1)) he
  calc
    (F.card : ℝ) ≤ ((prefixConstrained (N - m) (Δ - m) k).card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := prefix_constrained_bound (N - m) (Δ - m) k hk c hc hc2 hroot

end Permanent
