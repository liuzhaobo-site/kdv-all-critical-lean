module
public import KdVFull.Spectrum.ObservationSolver

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set KdV
namespace KdVFull.Literature.LargeTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cubic error of the second-order cascade, for controls with both orders present. -/
theorem quadratic_cascade_error (B : E →L[ℝ] E →L[ℝ] E) {a w y : E} {r A : ℝ}
    (hr : 0≤r) (hA : 0≤A) (ha : ‖a‖≤A) (hw : ‖w‖≤A) (hy : ‖y‖≤2*A*r)
    (eqn : y=r • a+r^2 • w+B y y) :
    ‖y-(r • a+r^2 • (w+B a a))‖ ≤ 3*‖B‖*A*(A+4*‖B‖*A^2)*r^3 := by
  have aa : ‖r • a‖≤A*r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_comm]; gcongr
  have ww : ‖r^2 • w‖≤A*r^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),mul_comm]; gcongr
  have hby : ‖B y y‖ ≤ ‖B‖*(2*A*r)*(2*A*r) := by
    refine (B.le_opNorm₂ y y).trans ?_
    gcongr
  have he : y-r • a = r^2 • w+B y y := by nth_rw 1 [eqn]; abel
  have hd : ‖y-r • a‖ ≤ (A+4*‖B‖*A^2)*r^2 := by
    rw [he]
    nlinarith only [norm_add_le (r^2 • w) (B y y),ww,hby]
  have scaled : B (r • a) (r • a)=r^2 • B a a := by simp [smul_smul,pow_two]
  have err : y-(r • a+r^2 • (w+B a a)) = B y y-B (r • a) (r • a) := by
    rw [scaled,smul_add]
    nth_rw 1 [eqn]
    abel
  rw [err]
  calc
    _ ≤ ‖B‖*(‖y‖+‖r • a‖)*‖y-r • a‖ := quadratic_difference B _ _
    _ ≤ ‖B‖*(2*A*r+A*r)*((A+4*‖B‖*A^2)*r^2) := by gcongr
    _ = _ := by ring

variable {L T : ℝ}

def firstOrder {hL : 0≤L} {hT : 0≤T} (F : LinearNeumannResponse hL hT) (u : IntervalL2 T) :=
  F.data ((0:IntervalL2 L),u)

def secondOrder {hL : 0≤L} {hT : 0≤T} (F : LinearNeumannResponse hL hT) (u v : IntervalL2 T) :=
  F.data ((0:IntervalL2 L),v) + F.duhamel (firstOrder F u) (firstOrder F u)

theorem cascade_equations {hL : 0≤L} {hT : 0≤T} (F : LinearNeumannResponse hL hT)
    (u v : IntervalL2 T) :
    let α := firstOrder F u
    let β := secondOrder F u v
    (energyCurve α 0 = 0 ∧ ForcedWeak L T (0,u) 0 (energyCurve α)) ∧
    (energyCurve β 0 = 0 ∧ ForcedWeak L T (0,v) (-(energyProductCLM hL hT α α)) (energyCurve β)) := by
  refine ⟨(F.represents (0,u) 0 (firstOrder F u)).mp ?_,
    (F.represents (0,v) _ (secondOrder F u v)).mp ?_⟩
  · simp [firstOrder]
  · simp [secondOrder,F.duhamel_apply]

/-- Actual Nguyen solution with L² boundary control r·u+r²·v at any finite
duration, approximated through order two by the forced weak cascade. -/
theorem scaled_control_solution (hL : 0<L) (hT : 0<T) (u v : IntervalL2 T) {r : ℝ}
    (hr : 0≤r) (hr1 : r≤1)
    (hsmall : r*(‖u‖+‖v‖) ≤ (Spectrum.observationResponse hL hT).dataRadius) :
    let F := Spectrum.observationResponse hL hT
    let A := ‖F.data‖*(‖u‖+‖v‖)
    ∃ y : EnergyBanach hL.le hT.le, NguyenSolution (0,r • u+r^2 • v) (energyCurve y) ∧
      ‖y-(r • firstOrder F u + r^2 • secondOrder F u v)‖ ≤
        3*‖F.duhamel‖*A*(A+4*‖F.duhamel‖*A^2)*r^3 := by
  let F := Spectrum.observationResponse hL hT
  let A := ‖F.data‖*(‖u‖+‖v‖)
  let d : NeumannData L T := (0,r • u+r^2 • v)
  have dn : ‖d‖≤r*(‖u‖+‖v‖) := by
    have h := norm_add_le (r • u) (r^2 • v)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg r)] at h
    have rr := mul_le_mul_of_nonneg_right hr1 hr
    simp only [d,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    nlinarith only [h,mul_le_mul_of_nonneg_right rr (norm_nonneg v)]
  obtain ⟨y,_,eqn,sol,hy⟩ := F.exists_small_solution d (dn.trans hsmall)
  refine ⟨y,sol.nguyen hL,quadratic_cascade_error F.duhamel (A:=A) (a:=firstOrder F u)
    (w:=F.data (0,v)) hr (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) ?_ ?_ ?_ ?_⟩
  · refine (F.data.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp [Prod.norm_def]
  · refine (F.data.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp [Prod.norm_def]
  · calc
      _ ≤ 2*‖F.data‖*‖d‖ := hy
      _ ≤ 2*‖F.data‖*(r*(‖u‖+‖v‖)) := by gcongr
      _ = _ := by ring
  · have ed : d=r • ((0:IntervalL2 L),u)+r^2 • ((0:IntervalL2 L),v) := by
      simp [d,Prod.smul_mk]
    rwa [ed,map_add,map_smul,map_smul] at eqn

end KdVFull.Literature.LargeTime
