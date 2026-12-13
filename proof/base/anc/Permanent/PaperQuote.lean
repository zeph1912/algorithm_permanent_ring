import Permanent.MainTheorem

/-! Compact integer-matrix ABP statement quoted in the paper. The model allows
integer constants; the proof transfers the existing elementary-label ABP.
The theorem is displayed in figures/lean-abp-statement.tex; its definitions
are displayed in figures/lean-abp-dependencies.tex. -/

open scoped BigOperators
set_option autoImplicit false
namespace Permanent.PaperQuote

inductive Label (n : ℕ)
  | variable (i j : Fin n)
  | constant (c : ℤ)

structure ABP (n : ℕ) where
  (vertices transitions : ℕ)
  (source sink : Fin vertices)
  (tail head :
    Fin transitions → Fin vertices)
  label : Fin transitions → Label n
  rank : Fin vertices → Fin vertices
  increasing : ∀ e,
    rank (tail e) < rank (head e)

variable {n : ℕ} (A : Fin n → Fin n → ℤ)
def Label.eval : Label n → ℤ
  | .variable i j => A i j
  | .constant c => c

noncomputable def ABP.paths (G : ABP n) :
    ℕ → Fin G.vertices → ℤ
  | 0, v => if v = G.source then 1 else 0
  | k+1, v =>
    (if v = G.source then 1 else 0) +
    ∑ e : Fin G.transitions,
      if G.head e = v then
        (G.label e).eval A *
          G.paths k (G.tail e)
      else 0

noncomputable def ABP.output (G : ABP n) :=
  G.paths A G.vertices G.sink

noncomputable def permanent : ℤ :=
  ∑ p : Equiv.Perm (Fin n),
    ∏ i, A i (p i)

private def copyLabel {n : ℕ} : Permanent.Label n → Label n
  | .variable i j => .variable i j
  | .zero => .constant 0
  | .one => .constant 1
  | .negOne => .constant (-1)

private def copyABP {n : ℕ} (G : Permanent.ABP n) : ABP n where
  vertices := G.vertices
  transitions := G.edges
  source := G.source
  sink := G.sink
  tail := G.tail
  head := G.head
  label := fun e => copyLabel (G.label e)
  rank := G.rank
  increasing := G.increasing

private theorem copyLabel_eval {n : ℕ}
    (A : Fin n → Fin n → ℤ) (l : Permanent.Label n) :
    Label.eval A (copyLabel l) = Permanent.Label.eval A l := by
  cases l <;> rfl

private theorem copy_paths {n : ℕ}
    (G : Permanent.ABP n) (A : Fin n → Fin n → ℤ)
    (fuel : ℕ) (v : Fin G.vertices) :
    (copyABP G).paths A fuel v = G.paths A fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
    change ((if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Label.eval A (copyLabel (G.label e)) *
          (copyABP G).paths A fuel (G.tail e) else 0) =
      ((if v = G.source then 1 else 0) +
      ∑ e : Fin G.edges, if G.head e = v then
        Permanent.Label.eval A (G.label e) *
          G.paths A fuel (G.tail e) else 0)
    simp only [copyLabel_eval, ih]

theorem main_abp :
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n : ℕ, ∃ G : ABP n,
    (∀ A : Fin n → Fin n → ℤ, G.output A = permanent A) ∧
    (G.vertices + G.transitions : ℝ) ≤
      C * (n+1 : ℝ)^d * (2 : ℝ)^((0.999994 : ℝ)*n) := by
  obtain ⟨C, d, hC, h⟩ := Permanent.main_abp
  refine ⟨C, d, hC, ?_⟩
  intro n
  obtain ⟨G, hcorrect, hsize⟩ := h n
  refine ⟨copyABP G, ?_, ?_⟩
  · intro A
    exact (copy_paths G A G.vertices G.sink).trans (hcorrect ℤ A)
  · have hgamma : (999994 / 1000000 : ℝ) = 0.999994 := by norm_num
    simpa only [Permanent.ABP.size, copyABP, Nat.cast_add, hgamma] using hsize

end Permanent.PaperQuote
