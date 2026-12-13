module
public import KdVFull.Spectrum.UnobservableDimension
public import KdVFull.Rotating.TranslatedPorts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section
open Set MeasureTheory KdV KdVFull.Rotating
open scoped ContDiff
namespace KdVFull.Spectrum

private theorem pulse {T : ℝ} (hT : 0<T) :
    ∃ g : SmoothInput T, g (T/4)=1 := by
  let b : ContDiffBump (T/4) := ⟨T/16,T/8,by positivity,by linarith⟩
  have hs : tsupport b ⊆ Ioo 0 T := by
    rw [b.tsupport_eq]
    intro t ht
    have hb := Metric.mem_closedBall.mp ht
    rw [Real.dist_eq,abs_le] at hb
    change -(T/8) ≤ t-T/4 ∧ t-T/4 ≤ T/8 at hb
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  exact ⟨⟨b,b.contDiff,b.hasCompactSupport,hs⟩,b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)⟩

private theorem initial_pulse {L T : ℝ} (hL : 0<L) (hT : 0<T) :
    ∃ u : IntervalL2 T, energyCurve ((observationResponse hL hT).data (0,u)) (T/4) ≠ 0 := by
  obtain ⟨g,hg⟩ := pulse hT
  obtain ⟨Y,cY,h₀,_,bY,eY⟩ := control_test_field hL hT g
  let y := fieldState hL.le Y.val Y.cont
  have cy := fieldState_continuous hL.le Y.val Y.cont
  have rep := fieldState_ae hL.le Y.val Y.cont
  have hw := classical_forcedWeak hL hT Y cY (fun _ _ => 0) eY (fun t h => ⟨(bY t h).1,(bY t h).2.1⟩)
    0 (testState g) 0 y h₀ (by
      filter_upwards [(smooth_memLp g).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
      exact ht.trans (bY t (Ioo_subset_Icc_self hm)).2.2.symm) (by
      filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t ht
      change (0 : KdVForcing L T) t=0 at ht
      rw [ht]; exact Lp.coeFn_zero ..) (fun t _ => rep t)
  let F := observationResponse hL hT
  have H := (F.represents (0,testState g) 0 (F.data (0,testState g))).mp (by simp)
  have ht : T/4 ∈ Icc 0 T := ⟨by positivity,by linarith⟩
  refine ⟨testState g,fun hn => ?_⟩
  have eq := Linear.forced_curves_unique hL hT (energyCurve_continuous _).continuousOn cy.continuousOn H.2 hw ht
  have zero : y (T/4)=0 := eq.symm.trans hn
  have hae := rep (T/4)
  change ⇑(y (T/4)) =ᵐ[intervalMeasure L] _ at hae
  rw [zero] at hae
  have hV := interval_trace_unique hL (hae.symm.trans (Lp.coeFn_zero ℝ 2 _))
    (Y.cont.comp (continuous_const.prodMk continuous_id)).continuousOn continuousOn_const
  have hmem : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
  have D := (Y.space (T/4) L (uIcc_of_le hL.le ▸ hmem)).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL _ hmem)
  have D0 := derivWithin_congr hV (hV hmem)
  change _ = derivWithin (Function.const ℝ (0:ℝ)) (Icc 0 L) L at D0
  rw [derivWithin_const] at D0
  change _ = (0:ℝ) at D0
  linarith [D,D0,(bY _ ht).2.2,hg]

/-- At every positive length and horizon there is a genuine zero-to-zero
controlled Airy trajectory with a nonzero state at a prescribed interior time. -/
theorem short_weak_return {L T : ℝ} (hL : 0<L) (hT : 0<T) :
    ∃ (u : IntervalL2 T) (Y : EnergyBanach hL.le hT.le), energyCurve Y 0=0 ∧
      ForcedWeak L T (0,u) 0 (energyCurve Y) ∧ energyCurve Y T=0 ∧ energyCurve Y (T/4)≠0 := by
  let S := T/2
  have hS : 0<S := by dsimp [S]; positivity
  have leST : S≤T := by dsimp [S]; linarith
  let F := observationResponse hL hT
  let A := terminalControl hL hT
  obtain ⟨u,nonzero⟩ := initial_pulse hL hT
  have mem : A u ∈ (terminalControl hL hS).range := by
    rw [terminal_range_exact hL hS,unreachable_time_independent hL hS hT,←terminal_range_exact hL hT]
    exact ⟨u,rfl⟩
  obtain ⟨w,ew⟩ := mem
  let k := zeroExtend leST w
  let K := F.data (0,k)
  have HK := (F.represents (0,k) 0 K).mp (by simp [K])
  have hf := forcedWeak_restrict_translate_positive hL hT hS (a := 0) le_rfl (by simpa using leST)
    (observationResponse hL hS) (energyCurve_continuous K).continuousOn HK.2 w 0
    (by simpa [k] using (zeroExtend_agrees leST w).symm) (by
      filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure S),
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl leST) (Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T))]
        with t hs ht; simpa using hs.trans ht.symm)
  have k₀ : energyCurve K 0=0 := HK.1
  have hr : ForcedWeak L S (0,w) 0 (energyCurve K) := by simpa only [zero_add,k₀] using hf
  have eS : energyCurve K S=A u := (terminalControl_eq_of_weak hL hS w (energyCurve_continuous K).continuousOn hr).symm.trans ew
  let v := rightShiftLp hS.le k
  let V := F.data (0,v)
  have HV := (F.represents (0,v) 0 V).mp (by simp [V])
  have shift := forcedWeak_rightShift_positive hL hT F hS.le (energyCurve_continuous K).continuousOn HK.1 HK.2
  have zq : rightShiftLp hS.le (0 : KdVForcing L T)=0 := by
    simpa only [sub_self] using (rightShiftLp_sub hS.le (0 : KdVForcing L T) 0)
  rw [zq] at shift
  have ev := Linear.forced_curves_unique hL hT (energyCurve_continuous V).continuousOn
    (rightShift_continuousOn hT.le hS.le (energyCurve_continuous K).continuousOn HK.1) HV.2 shift
  have et : energyCurve V T=A u := by
    rw [ev (right_mem_Icc.mpr hT.le)]
    simpa [rightShift,show S<T by dsimp [S]; linarith,show T-S=S by dsimp [S]; ring] using eS
  have e₄ : energyCurve V (T/4)=0 := by
    rw [ev (show T/4 ∈ Icc 0 T from ⟨by positivity,by linarith⟩)]
    simp [rightShift,show ¬S<T/4 by dsimp [S]; linarith]
  let U := F.data (0,u)
  have HU := (F.represents (0,u) 0 U).mp (by simp [U])
  have eU := terminalControl_eq_of_weak hL hT u (energyCurve_continuous U).continuousOn HU.2
  have H := (F.represents (0,u-v) 0 (U-V)).mp (by
    rw [map_zero,add_zero]
    simpa [U,V] using (F.data.map_sub (0,u) (0,v)).symm)
  refine ⟨u-v,U-V,H.1,H.2,?_,?_⟩
  · change energyCurve U T-energyCurve V T=0
    exact sub_eq_zero.mpr (eU.symm.trans et.symm)
  · change energyCurve U (T/4)-energyCurve V (T/4)≠0
    rwa [e₄,sub_zero]

end KdVFull.Spectrum
