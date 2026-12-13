module
public import KdVFull.Spectrum.ObservationSolver
public import KdVFull.Spectrum.ReachableComplement
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/-- Endpoint at T with zero initial state and L² Neumann input u. -/
def terminalControl {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : IntervalL2 T →L[ℝ] IntervalL2 L :=
  (evalEnergy hL.le hT.le ⟨T,hT.le,le_rfl⟩).comp
    ((observationResponse hL hT).data.comp (ContinuousLinearMap.inr ℝ _ _))

theorem terminalControl_solution {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (u : IntervalL2 T) :
    ∃ Y : EnergyBanach hL.le hT.le, energyCurve Y 0=0 ∧ ForcedWeak L T (0,u) 0 (energyCurve Y) ∧
      energyCurve Y T=terminalControl hL hT u := by
  let F := observationResponse hL hT
  let Y := F.data (0,u)
  have H := (F.represents (0,u) 0 Y).mp (by simp [Y])
  refine ⟨Y,H.1,H.2,?_⟩
  change Y.val.1 (projIcc 0 T hT.le T)=Y.val.1 ⟨T,hT.le,le_rfl⟩
  rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]

theorem terminalControl_eq_of_weak {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (u : IntervalL2 T)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T)) (hy : ForcedWeak L T (0,u) 0 y) :
    terminalControl hL hT u=y T := by
  obtain ⟨Y,_,hY,eY⟩ := terminalControl_solution hL hT u
  exact eY.symm.trans (Linear.forced_curves_unique hL hT (energyCurve_continuous Y).continuousOn cy hY hy
    (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩))

theorem reachable_range {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    linearReachable hL.le hT.le=(terminalControl hL hT).range := by
  ext x
  constructor
  · rintro ⟨u,Y,_,hY,ex⟩
    exact ⟨u,(terminalControl_eq_of_weak hL hT u (energyCurve_continuous Y).continuousOn hY).trans ex⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,terminalControl_solution hL hT u⟩

/-- The Hilbert adjoint of the actual terminal control map. -/
def boundaryObservation {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : IntervalL2 L →L[ℝ] IntervalL2 T :=
  (terminalControl hL hT).adjoint

theorem terminal_duality {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (u : IntervalL2 T) (x : IntervalL2 L) :
    ⟪terminalControl hL hT u,x⟫=⟪u,boundaryObservation hL hT x⟫ :=
  ((terminalControl hL hT).adjoint_inner_right u x).symm

theorem unreachable_eq_observation_kernel {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    unreachable hL.le hT.le=(boundaryObservation hL hT).ker := by
  rw [unreachable,reachable_range hL hT,Submodule.span_eq]
  exact (terminalControl hL hT).orthogonal_range

end KdVFull.Spectrum
