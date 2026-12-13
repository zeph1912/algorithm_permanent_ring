import FibreProof
import Permanent.DirectCompletion

/-! The integer on a reachable terminal edge of the actual graph is the
accepted coefficient sum, including when several blocks share a column. -/
namespace Permanent
open Finset
noncomputable section
open scoped Classical
attribute [local instance] completionDecidableEq

theorem ClassData.directCompletion_polynomial {n ℓ : ℕ} (D : ClassData n ℓ)
    (st : State n ℓ) (hr : D.Reachable D.keep st) (hf : st.2.1 = range n) :
    D.directCompletion st.1 st.2.2 =
      ∑ h ∈ range (n + 1), if D.acceptsCount st.2.2 h then
        (∏ j, largeCompletionPolynomial D.cutoff (st.1 j).val).coeff h else 0 := by
  obtain ⟨T⟩ := reachable_state_realization D D.keep hr
  have ht := stateContinuation_terminal D st T hf (fun _ _ => (1:ℤ))
  rw [stateContinuation_terminal_cast D st hf, Int.cast_id] at ht
  exact ht.trans (FibreProof.terminal_polynomial_equivalence T.marked T.pin st.1
    T.fibre_card (D.acceptsCount st.2.2) D.cutoff)

end
end Permanent
