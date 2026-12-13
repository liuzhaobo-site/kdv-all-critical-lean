module
public import KdV.Operator.PrincipalGraph
public import KdV.Paper.RealRestriction

@[expose] public section
noncomputable section
namespace KdVFull.Endpoints
open KdV

/-- Integer graph domains include compact smooth real states, even when the
unshifted operator is not injective. Only the differential graph is iterated. -/
theorem compact_complex_iterate {L : ℝ} (hL : 0 < L) (m : ℕ) (ψ : SmoothInput L) :
    KdVComplexIterate L m (embedReal L (testState ψ))
      (embedReal L (testState (testKdV^[m] ψ))) := by
  induction m generalizing ψ with
  | zero => rfl
  | succ m ih =>
    have hg := test_in_operatorGraph ψ
    have zeroGraph : OperatorGraph L 0 0 := by
      simpa using operatorGraph_combine hL hg hg 0 0
    refine ⟨embedReal L (testState (testKdV ψ)),?_,?_⟩
    · simpa [ComplexOperatorGraph] using And.intro hg zeroGraph
    · simpa only [Function.iterate_succ_apply] using ih (testKdV ψ)

/-- In the real whole-line extension convention the embedding has constant
one, uniformly in the time interval. -/
theorem real_control_dominates {T s : ℝ} (hs : 0 ≤ s) (u : IntervalL2 T)
    (hu : (realExtensionNorms s u).Nonempty) : ‖u‖ ≤ sInf (realExtensionNorms s u) := by
  have hc := (extensionNorms_real_nonempty_iff u).mp hu
  rw [← restrictionNorm_eq_real hs u hc]
  exact norm_le_restrictionNorm hs u hc

end KdVFull.Endpoints
