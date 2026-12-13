module
public import KdVFull.Rotating.PortTests
public import KdV.Control.PreparedEnergy

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter KdV KdVFull.Linear KdVFull.Rotating
open scoped ContDiff RealInnerProductSpace Topology
namespace KdV

theorem all_ports_zero_prefix_positive {L T r : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hr : r ∈ Icc 0 T) {z : LinearInput L T} {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 = 0) (hi : z.1.1 = 0)
    (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] 0) (hq : ⇑z.2 =ᵐ[intervalMeasure r] 0)
    (hw : ForcedWeak L T z.1 z.2 y) : EqOn y 0 (Icc 0 r) := by
  rcases hr.1.eq_or_lt with he|hp
  · subst r; simpa only [Icc_self,eqOn_singleton,Pi.zero_apply] using h0
  apply zero_of_tests hL hp (hy.mono (Icc_subset_Icc_right hr.2)) _ h0
  intro χ W a
  have outside (s : ℝ) (hs : s ∉ Ioo 0 r) : a s = 0 ∧ deriv a s = 0 := by
    have h : s ∉ tsupport a := fun hm => hs (a.tsupport_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h⟩
  let B := fun s => portLoad W (a s) (deriv a s) (z.1.2 s,y s,z.2 s)
  have B0 (s : ℝ) (hs : s ∉ Ioo 0 r) : B s = 0 := by simp [B,portLoad,(outside s hs).1,(outside s hs).2]
  have B0T (s : ℝ) (hs : s ∉ Ioo 0 T) : B s = 0 := B0 s (fun hm => hs (Ioo_subset_Ioo_right hr.2 hm))
  have hJ := port_identity W hL hT a.contDiff (outside T (fun hm => (not_lt_of_ge hr.2) hm.2)).1
    hy (Or.inl hi) hw
  calc
    _ = ∫ s, B s ∂intervalMeasure r := by
      apply integral_congr_ae
      filter_upwards [hu,hq] with s hs hq'
      simp only [B,portLoad,hs,hq',Pi.zero_apply,zero_mul,inner_zero_right,mul_zero,zero_add,add_zero]
    _ = ∫ s, B s ∂intervalMeasure T := by
      change (∫ s in Ioo 0 r, B s) = ∫ s in Ioo 0 T, B s
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero B0,setIntegral_eq_integral_of_forall_compl_eq_zero B0T]
    _ = _ := hJ

theorem LinearNeumannResponse.linearInput_prefix_gradient_positive {L T r : ℝ} {hL : 0 < L} {hT : 0 < T}
    (F : LinearNeumannResponse hL.le hT.le) (hr : r ∈ Icc 0 T) {z w : LinearInput L T}
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2) :
    beforeTime r (energyGradient hL.le hT.le (F.linearInputCLM z)) =
    beforeTime r (energyGradient hL.le hT.le (F.linearInputCLM w)) := by
  let G := energyGradient hL.le hT.le
  let W := F.linearInputCLM (z-w)
  have H := (F.represents (z-w).1 (z-w).2 W).mp (F.linearInputCLM_apply _)
  have h0 : (z-w).1.1 = 0 := sub_eq_zero.mpr hi
  have hu' : ⇑(z-w).1.2 =ᵐ[intervalMeasure r] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (Lp.coeFn_sub z.1.2 w.1.2),hu] with s hs he
    change (z.1.2-w.1.2) s = 0
    simpa only [Pi.sub_apply,he,sub_self,Pi.zero_apply] using hs
  have hq' : ⇑(z-w).2 =ᵐ[intervalMeasure r] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (Lp.coeFn_sub z.2 w.2),hq] with s hs he
    change (z.2-w.2) s = 0
    simpa only [Pi.sub_apply,he,sub_self,Pi.zero_apply] using hs
  have he := all_ports_zero_prefix_positive hL hT hr (z := z-w) (y := flattenProfile hT.le W.val.1)
    (W.val.1.continuous.comp continuous_projIcc).continuousOn (H.1.trans h0) h0 hu' hq' H.2
  have ht : beforeTime r (G W) = 0 := by
    apply Lp.ext
    filter_upwards [beforeTime_ae r (G W),Lp.coeFn_zero (IntervalL2 L) 2 (intervalMeasure T),
      (energyPair_iff hL.le hT.le W.val).mp W.property] with s hp hz hd
    rw [hp,hz]
    by_cases hs : s ∈ Ioo 0 r
    · rw [indicator_of_mem hs]
      have hval : flattenProfile hT.le W.val.1 s = 0 := he (Ioo_subset_Icc_self hs)
      rw [hval] at hd
      exact hd.gradient_unique hL ((dirichletSlice_iff hL.le 0 0).mpr (by simp))
    · exact indicator_of_notMem hs _
  let P := beforeTimeCLM (T := T) 2 (IntervalL2 L) r
  change P (G (F.linearInputCLM (z-w))) = 0 at ht
  rw [map_sub,map_sub,map_sub,sub_eq_zero] at ht
  exact ht


namespace LinearNeumannResponse
variable {L T : ℝ} {hL : 0 < L} {hT : 0 < T} (F : LinearNeumannResponse hL.le hT.le)
theorem forced_mild_prefix_gradient_positive {r : ℝ} (hr : r ∈ Icc 0 T)
    {z : LinearInput L T} {Y : EnergyBanach hL.le hT.le}
    (hY : Y = F.linearInputCLM z + F.duhamel Y Y) :
    let G := energyGradient hL.le hT.le
    let U := beforeTime r (G Y)
    U = beforeTime r (G (F.linearInputCLM z)) + F.prefixBilinear (hL := hL) (hT := hT) r U U := by
  let G := energyGradient hL.le hT.le
  let U := G Y
  let P := spaceTimeProductCLM hL.le T
  have h := congrArg (fun a => beforeTime r (G a)) hY
  change beforeTime r U = beforeTime r (G (F.linearInputCLM z + F.duhamel Y Y)) at h
  rw [map_add,beforeTime_add,F.duhamel_apply] at h
  change beforeTime r U = beforeTime r (G (F.linearInputCLM z)) + beforeTime r (G (F.source (-(P U U)))) at h
  rw [response_causal (hL := hL) (hT := hT) F r hr,beforeTime_neg,beforeTime_product,map_neg] at h
  exact h

/-- Two forced small energy solutions with equal initial data, boundary
controls and volume forces on (0,r) agree through r. Both ports may differ
arbitrarily on (r,T). -/
theorem forced_prefix_unique_positive {r : ℝ} (hr : r ∈ Icc 0 T) {z w : LinearInput L T}
    {Y Z : EnergyBanach hL.le hT.le}
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2)
    (hY : Y = F.linearInputCLM z + F.duhamel Y Y) (hZ : Z = F.linearInputCLM w + F.duhamel Z Z)
    (bY : ‖Y‖ ≤ F.solutionRadius) (bZ : ‖Z‖ ≤ F.solutionRadius) :
    EqOn (flattenProfile hT.le Y.val.1) (flattenProfile hT.le Z.val.1) (Icc 0 r) ∧
    beforeTime r Y.val.2 = beforeTime r Z.val.2 := by
  let G := energyGradient hL.le hT.le
  let U := beforeTime r (G Y)
  let V := beforeTime r (G Z)
  have hU : ‖U‖ ≤ F.solutionRadius := (beforeTime_norm r (G Y)).trans ((le_max_right ..).trans bY)
  have hV : ‖V‖ ≤ F.solutionRadius := (beforeTime_norm r (G Z)).trans ((le_max_right ..).trans bZ)
  have e₁ := F.forced_mild_prefix_gradient_positive (hL := hL) (hT := hT) hr hY
  have e₂ := F.forced_mild_prefix_gradient_positive (hL := hL) (hT := hT) hr hZ
  have same := F.linearInput_prefix_gradient_positive (hL := hL) (hT := hT) hr hi hu hq
  change U = _ + F.prefixBilinear (hL := hL) (hT := hT) r U U at e₁
  change V = _ + F.prefixBilinear (hL := hL) (hT := hT) r V V at e₂
  rw [same] at e₁
  have hsmall : ‖F.prefixBilinear (hL := hL) (hT := hT) r‖*(‖U‖+‖V‖) ≤ 1/2 := by
    have hB := (mul_le_mul_of_nonneg_right (F.prefixBilinear_bound (hL := hL) (hT := hT) r) F.solutionRadius_pos.le).trans F.radius_contracts
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hU hV) (norm_nonneg (F.prefixBilinear (hL := hL) (hT := hT) r))]
  have e := stable_quadratic_solution (F.prefixBilinear (hL := hL) (hT := hT) r) e₁ e₂ hsmall
  have hgrad : U = V := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [sub_self,norm_zero,mul_zero] using e))
  refine ⟨?_,hgrad⟩
  rcases hr.1.eq_or_lt with hzero|hpos
  · subst r
    simpa only [Icc_self,eqOn_singleton] using
      ((F.forced_mild_iff z Y).mp hY).1.trans (hi.trans ((F.forced_mild_iff w Z).mp hZ).1.symm)
  have hr' : Ioo (0:ℝ) r ⊆ Ioo 0 T := Ioo_subset_Ioo_right hr.2
  have hTg : (fun t => Y.val.2 t) =ᵐ[intervalMeasure r] (fun t => Z.val.2 t) := by
    have eu : ⇑U =ᵐ[intervalMeasure r] (Ioo 0 r).indicator (⇑(G Y)) :=
      ae_restrict_of_ae_restrict_of_subset hr' (beforeTime_ae r (G Y))
    have ev : ⇑V =ᵐ[intervalMeasure r] (Ioo 0 r).indicator (⇑(G Z)) :=
      ae_restrict_of_ae_restrict_of_subset hr' (beforeTime_ae r (G Z))
    rw [hgrad] at eu
    filter_upwards [eu.symm.trans ev,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hmem
    change (G Y) t = (G Z) t
    simpa only [indicator_of_mem hmem] using ht
  have ha : flattenProfile hT.le Y.val.1 =ᵐ[intervalMeasure r] flattenProfile hT.le Z.val.1 := by
    filter_upwards [hTg, ae_restrict_of_ae_restrict_of_subset hr' ((energyPair_iff hL.le hT.le Y.val).mp Y.property),
      ae_restrict_of_ae_restrict_of_subset hr' ((energyPair_iff hL.le hT.le Z.val).mp Z.property)] with t he hy hz
    exact ((dirichletSlice_iff hL.le _ _).mp hy).1.trans
      ((congrArg (primitiveCLM hL.le) he).trans ((dirichletSlice_iff hL.le _ _).mp hz).1.symm)
  apply Measure.eqOn_Icc_of_ae_eq volume hpos.ne
  · simpa only [intervalMeasure,Measure.restrict_congr_set Ioo_ae_eq_Icc] using ha
  · exact (Y.val.1.continuous.comp continuous_projIcc).continuousOn
  · exact (Z.val.1.continuous.comp continuous_projIcc).continuousOn

end LinearNeumannResponse
theorem LinearNeumannResponse.prepared_prefix_agreement_positive {L T r : ℝ} (hL : 0 < L) (hT : 0 < T)
    (F : LinearNeumannResponse hL.le hT.le) (hr : r ∈ Icc 0 T) (z w : LinearInput L T)
    (W : Moment.ClassicalField L) (hX : Continuous (Function.uncurry W.dx))
    (bc : ∀ t ∈ Icc 0 T, W.val t 0 = 0 ∧ W.val t L = 0) (f : ℝ → ℝ → ℝ)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, W.dt t x+W.dx t x+W.dxxx t x+W.val t x*W.dx t x=f t x)
    (wi : ⇑w.1.1 =ᵐ[intervalMeasure L] W.val 0)
    (wu : ⇑w.1.2 =ᵐ[intervalMeasure T] fun t => W.dx t L)
    (wq : ∀ᵐ t ∂intervalMeasure T, ⇑(w.2 t) =ᵐ[intervalMeasure L] f t)
    (hi : z.1.1 = w.1.1) (hu : ⇑z.1.2 =ᵐ[intervalMeasure r] ⇑w.1.2) (hq : ⇑z.2 =ᵐ[intervalMeasure r] ⇑w.2)
    (bW : ‖classicalEnergyPair hL.le hT.le W hX‖ ≤ F.solutionRadius)
    (bz : ‖F.linearInputCLM z‖ ≤ F.solutionRadius/2) :
    EqOn (flattenProfile hT.le (F.forcedTrajectory z).val.1) (fieldState hL.le W.val W.cont) (Icc 0 r) ∧
      beforeTime r (F.forcedTrajectory z).val.2 = beforeTime r (classicalEnergyPair hL.le hT.le W hX).2 := by
  have hW := F.classical_energy_mild hL hT W hX bc f w hpde wi wu wq
  obtain ⟨hV,hG⟩ := F.forced_prefix_unique_positive (hL := hL) (hT := hT) hr hi hu hq
    (F.forcedTrajectory_spec bz).2 hW (F.forcedTrajectory_spec bz).1 bW
  refine ⟨fun t ht => (hV ht).trans (classicalEnergyState_val hL hT.le W hX bc
    (Icc_subset_Icc_right hr.2 ht)),hG⟩

theorem prepared_mother_prefix_positive {L T : ℝ} (hL : 0 < L)
    (F : LinearNeumannResponse hL.le (T := 1) (by norm_num)) (ψ : SmoothInput L) (ρ : ℝ) (g : SmoothInput T)
    (Q : ℝ → IntervalL2 L) (cQ : Continuous Q)
    (q : KdVForcing L 1) (hq : ∀ᵐ t ∂intervalMeasure 1, ⇑(q t) =ᵐ[intervalMeasure L] preparedBody ψ ρ t)
    (hqpre : ∀ t ∈ Ioo 0 (1/2 : ℝ), ⇑(Q t) =ᵐ[intervalMeasure L] preparedBody ψ ρ t)
    (hw : ‖classicalEnergyPair hL.le (T := 1) (by norm_num) (preparedField ψ ρ) (preparedGrad_cont ψ ρ)‖ ≤ F.solutionRadius)
    (hs : ‖F.linearInputCLM (shiftedInput (T := 1) (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ 0)‖ ≤ F.solutionRadius/2) :
    EqOn (energyCurve (F.forcedTrajectory (shiftedInput (T := 1) (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ 0)))
      (fieldState hL.le (preparedField ψ ρ).val (preparedField ψ ρ).cont) (Icc 0 (1/2 : ℝ)) := by
  let z := shiftedInput (T := 1) (by norm_num) (motherControl g) Q (motherControl_smooth g).continuous cQ 0
  let w : LinearInput L 1 := ((0,0),q)
  have sub : Ioo 0 (1/2:ℝ) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
  have hi : ⇑w.1.1 =ᵐ[intervalMeasure L] (preparedField ψ ρ).val 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
    exact hx.trans (prepared_off ψ ρ 0 x (by norm_num)).1.symm
  have hu : ⇑w.1.2 =ᵐ[intervalMeasure 1] fun t => (preparedField ψ ρ).dx t L := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 1)] with t ht
    exact ht.trans (prepared_spatial_boundary ψ ρ t).2.2.symm
  have hctrl : ⇑z.1.2 =ᵐ[intervalMeasure (1/2)] ⇑w.1.2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (shiftedLp_ae (T := 1) (by norm_num) 2 _ (motherControl_smooth g).continuous 0),
      ae_restrict_of_ae_restrict_of_subset sub (Lp.coeFn_zero ℝ 2 (intervalMeasure 1)), ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hv h0 ht
    rw [add_zero] at hv
    exact hv.trans ((motherControl_before g ht.2.le).trans h0.symm)
  have hforce : ⇑z.2 =ᵐ[intervalMeasure (1/2)] ⇑w.2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (shiftedLp_ae (T := 1) (by norm_num) 1 Q cQ 0),
      ae_restrict_of_ae_restrict_of_subset sub hq,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hv hb ht
    exact hv.trans (by rw [add_zero]; exact Lp.ext ((hqpre t ht).trans hb.symm))
  exact (F.prepared_prefix_agreement_positive hL (by norm_num) (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    z w (preparedField ψ ρ) (preparedGrad_cont ψ ρ) (fun t _ => ⟨(prepared_spatial_boundary ψ ρ t).1,(prepared_spatial_boundary ψ ρ t).2.1⟩)
    (preparedBody ψ ρ) (fun _ _ _ _ => rfl) hi hu hq rfl hctrl hforce hw hs).1


end KdV
