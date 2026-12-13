import Permanent.ElementaryDAG

/-! Binary Horner gadgets for arbitrary integers. The graph shares the two
copies of every previous stage, so both vertices and edges are linear in
an upper bound on the binary length, rather than in the integer itself. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical

def integerSign (z : ℤ) : ℤ := if 0 ≤ z then 1 else -1

theorem integerSign_natAbs (z : ℤ) : integerSign z * (z.natAbs : ℤ) = z := by
  rw [Int.natCast_natAbs]
  by_cases hz : 0 ≤ z
  · simp [integerSign, hz, abs_of_nonneg hz]
  · simp [integerSign, hz, abs_of_neg (lt_of_not_ge hz)]

/-- Quotients of q read its binary digits from most to least significant. -/
theorem binary_horner_step (q m i : ℕ) (hi : i < m) :
    q / 2 ^ (m - (i + 1)) = 2 * (q / 2 ^ (m - i)) +
      (q / 2 ^ (m - (i + 1))) % 2 := by
  have he : m - i = (m - (i + 1)) + 1 := by omega
  have hd : q / 2 ^ (m - (i + 1)) / 2 = q / 2 ^ (m - i) := by
    rw [Nat.div_div_eq_div_mul, he, pow_succ]
  have hm := Nat.mod_add_div (q / 2 ^ (m - (i + 1))) 2
  rw [hd] at hm
  omega

abbrev ConstantVertex (m : ℕ) := Unit ⊕ Fin (m + 1)
abbrev ConstantEdge (m : ℕ) := Fin m × Fin 3

def binaryDigit (q m : ℕ) (i : Fin m) : ℕ := (q / 2 ^ (m - (i.val + 1))) % 2

def binaryConstant (n : ℕ) (z : ℤ) (m : ℕ) :
    ElementaryDAG n (ConstantVertex m) (ConstantEdge m) where
  source := .inl ()
  sink := .inr (Fin.last m)
  tail := fun e => if e.2.val < 2 then .inr ⟨e.1.val, by omega⟩ else .inl ()
  head := fun e => .inr ⟨e.1.val + 1, by omega⟩
  label := fun e => if e.2.val < 2 then .one else
    if binaryDigit z.natAbs m e.1 = 0 then .zero else
      if 0 ≤ z then .one else .negOne
  rank := fun v => match v with | .inl _ => 0 | .inr i => i.val + 1
  increasing := fun e => by dsimp; split_ifs <;> simp_all <;> omega

@[simp] theorem binaryConstant_rank_lt (n : ℕ) (z : ℤ) (m : ℕ) (v : ConstantVertex m) :
    (binaryConstant n z m).rank v < m + 2 := by
  cases v with
  | inl u => simp [binaryConstant]
  | inr i => dsimp [binaryConstant]; omega

/-- The actual elementary label of the digit edge has the signed digit value. -/
theorem binaryConstant_digit_eval {n m : ℕ} (z : ℤ) (i : Fin m)
    {R : Type*} [CommRing R] (A : Fin n → Fin n → R) :
    ((binaryConstant n z m).label (i, 2)).eval A =
      (integerSign z : R) * (binaryDigit z.natAbs m i : R) := by
  have hd : binaryDigit z.natAbs m i < 2 := Nat.mod_lt _ (by omega)
  by_cases hz : 0 ≤ z
  · by_cases hb : binaryDigit z.natAbs m i = 0
    · simp [binaryConstant, hb, Label.eval]
    · have h1 : binaryDigit z.natAbs m i = 1 := by omega
      simp [binaryConstant, hb, hz, Label.eval, integerSign, h1]
  · by_cases hb : binaryDigit z.natAbs m i = 0
    · simp [binaryConstant, hb, Label.eval]
    · have h1 : binaryDigit z.natAbs m i = 1 := by omega
      simp [binaryConstant, hb, hz, Label.eval, integerSign, h1]

/-- Every integer of magnitude <2^m is computed by this elementary graph. -/
theorem binaryConstant_output {n m : ℕ} (z : ℤ) (hz : z.natAbs < 2 ^ m)
    {R : Type*} [CommRing R] (A : Fin n → Fin n → R) :
    ((binaryConstant n z m).weighted A).output = (z : R) := by
  classical
  let G := (binaryConstant n z m).weighted A
  let f : ConstantVertex m → R := fun v => match v with
    | .inl _ => 1
    | .inr i => (integerSign z : R) * (z.natAbs / 2 ^ (m - i.val) : ℕ)
  suffices hout : G.output = f G.sink by
    rw [hout]
    dsimp [f, G, ElementaryDAG.weighted, binaryConstant]
    rw [Nat.sub_self, pow_zero, Nat.div_one]
    have hh := congrArg (fun x : ℤ => (x : R)) (integerSign_natAbs z)
    simpa only [Int.cast_mul, Int.cast_natCast] using hh
  apply G.output_eq_of_recurrence f
  intro v
  rcases v with u | i
  · cases u
    simp [G, ElementaryDAG.weighted, binaryConstant, f]
  · simp only [G, ElementaryDAG.weighted, binaryConstant, Sum.inr.injEq,
      Sum.inr_ne_inl, ite_false, zero_add]
    rw [Fintype.sum_prod_type]
    by_cases hi : i.val = 0
    · have he (e : Fin m) : ¬(⟨e.val + 1, by omega⟩ : Fin (m + 1)) = i := by
        intro hh
        have hv := congrArg Fin.val hh
        change e.val + 1 = i.val at hv
        omega
      simp only [he, ite_false, sum_const_zero]
      simp [f, hi, Nat.div_eq_of_lt hz]
    · let k : Fin m := ⟨i.val - 1, by omega⟩
      have hk : k.val + 1 = i.val := by dsimp [k]; omega
      have he : (⟨k.val + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext hk
      rw [sum_eq_single k]
      · simp only [he, ite_true]
        rw [Fin.sum_univ_three]
        change (integerSign z : R) * (z.natAbs / 2 ^ (m - i.val) : ℕ) =
          1 * ((integerSign z : R) * (z.natAbs / 2 ^ (m - k.val) : ℕ)) +
          1 * ((integerSign z : R) * (z.natAbs / 2 ^ (m - k.val) : ℕ)) +
          ((binaryConstant n z m).label (k, 2)).eval A * 1
        rw [binaryConstant_digit_eval]
        have hs := binary_horner_step z.natAbs m k.val k.isLt
        rw [hk] at hs
        have hc : ((z.natAbs / 2 ^ (m - i.val) : ℕ) : R) =
            2 * (z.natAbs / 2 ^ (m - k.val) : ℕ) + (binaryDigit z.natAbs m k : R) := by
          have hs' : z.natAbs / 2 ^ (m - i.val) =
              2 * (z.natAbs / 2 ^ (m - k.val)) + binaryDigit z.natAbs m k := by
            simpa only [binaryDigit, hk] using hs
          have hh := congrArg (fun x : ℕ => (x : R)) hs'
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hh
        rw [hc]
        ring
      · intro b _ hbk
        have hb : ¬(⟨b.val + 1, by omega⟩ : Fin (m + 1)) = i := by
          intro hh
          apply hbk
          apply Fin.ext
          have hv := congrArg Fin.val hh
          change b.val + 1 = i.val at hv
          dsimp [k]
          omega
        simp only [hb, ite_false, sum_const_zero]
      · simp

/-- Converting the binary gadget to the final ABP format preserves its
linear size and its interpretation over every commutative ring. -/
theorem integer_abp (n : ℕ) (z : ℤ) (m : ℕ) (hz : z.natAbs < 2 ^ m) :
    ∃ G : ABP n, G.size = 4 * m + 2 ∧
      ∀ (R : Type) [CommRing R] (A : Fin n → Fin n → R), G.output A = (z : R) := by
  refine ⟨(binaryConstant n z m).toABP, ?_, ?_⟩
  · simp only [ElementaryDAG.toABP_size, ConstantVertex, ConstantEdge,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
    omega
  · intro R _ A
    rw [ElementaryDAG.toABP_output]
    exact binaryConstant_output z hz A

end
end Permanent
