module
public import KdVFull.Spectrum.ObservationEnergy
public import KdVFull.Spectrum.ObservationCompact
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section
noncomputable section
open Set KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

def adjointRemainder {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  ((Linear.positiveFamily hL).solutionOperator hL hT.le).comp (reflectState L).toContinuousLinearMap

theorem adjointRemainder_compact {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsCompactOperator (adjointRemainder hL hT) :=
  (forward_compact hL hT).comp_clm (reflectState L).toContinuousLinearMap

theorem adjoint_energy {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : IntervalL2 L) :
    ‖adjointRemainder hL hT x‖^2+‖boundaryObservation hL hT x‖^2=‖x‖^2 := by
  change ‖forward L hL T (reflectState L x)‖^2+‖boundaryObservation hL hT x‖^2=‖x‖^2
  simpa only [reflectState_twice,LinearIsometry.norm_map] using observed_energy hL hT (reflectState L x)

/-- Finite dimension of the orthogonal complement of all reachable weak
terminal states at every positive length and horizon. -/
theorem unreachable_finiteDimensional {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    FiniteDimensional ℝ (unreachable hL.le hT.le) := by
  rw [unreachable_eq_observation_kernel hL hT]
  let B := boundaryObservation hL hT
  let V := B.ker
  let : CompleteSpace V := B.isClosed_ker.isComplete.completeSpace_coe
  let U := (adjointRemainder hL hT).comp V.subtypeL
  have hc : IsCompactOperator U := (adjointRemainder_compact hL hT).comp_clm V.subtypeL
  have e := U.norm_map_iff_adjoint_comp_self.mp (fun x : V => by
    have h := adjoint_energy hL hT x.val
    have z : boundaryObservation hL hT x.val=0 := x.property
    rw [z,norm_zero,zero_pow (by decide : 2≠0),add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h)
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ)
  have c : IsCompactOperator (U.adjoint.comp U) := hc.clm_comp U.adjoint
  rw [e] at c
  exact c

/-- The bilinear energy identity gives the exact control Gramian modulo
a compact operator; it includes the correct time and space reflections. -/
theorem control_gramian {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (terminalControl hL hT).comp (boundaryObservation hL hT) =
      1-(adjointRemainder hL hT).adjoint.comp (adjointRemainder hL hT) := by
  let B := boundaryObservation hL hT
  let U := adjointRemainder hL hT
  have pol (x y : IntervalL2 L) : ⟪U x,U y⟫+⟪B x,B y⟫=⟪x,y⟫ := by
    have p := adjoint_energy hL hT (x+y)
    change ‖U (x+y)‖^2+‖B (x+y)‖^2=‖x+y‖^2 at p
    simp only [map_add,norm_add_sq_real] at p
    linarith only [p,adjoint_energy hL hT x,adjoint_energy hL hT y]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  change ⟪terminalControl hL hT (B x),y⟫=⟪x-U.adjoint (U x),y⟫
  rw [terminal_duality,inner_sub_left,U.adjoint_inner_left]
  linarith only [pol x y]

end KdVFull.Spectrum
