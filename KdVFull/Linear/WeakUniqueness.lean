module
public import KdVFull.Linear.AdjointPairing
public import KdVFull.Linear.Yosida
public import KdV.Control.WeakTraceUniqueness

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
open scoped Topology ContDiff RealInnerProductSpace
namespace KdVFull.Linear
private theorem zero_residual {L T : ℝ} {y : ℝ → IntervalL2 L}
    (H : ForcedWeak L T 0 0 y) {φ : SpaceTimeField} (hφ : AdjointTest L T φ) :
    (∫ t, ∫ x, y t x*(dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x)
      ∂intervalMeasure L ∂intervalMeasure T) = 0 := by
  have h := H φ hφ
  have i : (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure L)).mono (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  have b : (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) = 0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure T)).mono (fun t ht => by simp only [ht,Pi.zero_apply,zero_mul]))
  change (∫ x, (0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L) +
    (∫ t, (0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T) + _ = 0 at h
  rw [i,b,zero_add,zero_add] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t ht
  change (0 : KdVForcing L T) t = 0 at ht
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
  change (0 : IntervalL2 L) x = 0 at hx
  change y t x*_ = y t x*_ + (0 : KdVForcing L T) t x*φ (t,x)
  rw [ht,hx,zero_mul,add_zero]


private theorem time_identity {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ}
    (ca : ContinuousOn A (Icc 0 T)) (cb : ContinuousOn B (Icc 0 T))
    (J : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → f T = 0 →
      (∫ t, deriv f t*A t+f t*B t ∂intervalMeasure T)=0) :
    ∀ t ∈ Icc 0 T, A t = ∫ s in (0:ℝ)..t, B s := by
  have dw : HasIntervalWeakDeriv T A B := by
    intro f
    have ef := J f f.contDiff (test_iterate_boundary f 0).2.1
    rw [integral_add (f := fun t => deriv f t*A t) (g := fun t => f t*B t)
      ((smooth_memLp (testDerivative f)).integrable_mul (continuousOn_interval_memLp ca))
      ((smooth_memLp f).integrable_mul (continuousOn_interval_memLp cb))] at ef
    linarith
  have dA (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt A (B t) t := by
    have hi : IntervalIntegrable B volume 0 t := (cb.mono (by
      rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    have cBo := cb.mono Ioo_subset_Icc_self
    have d := intervalIntegral.integral_hasDerivAt_right hi (cBo.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (cBo.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply (d.const_add (A 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have e := weakDeriv_trace_fundamental hT ca (continuousOn_interval_memLp cb) dw s hs
    linarith
  let f := fun s : ℝ => T-s
  have df (s : ℝ) : HasDerivAt f (-1) s := by simpa only [f,id_eq] using (hasDerivAt_id s).const_sub T
  have cI : ContinuousOn (fun s => (-1)*A s+f s*B s) (Icc 0 T) :=
    (continuousOn_const.mul ca).add ((continuousOn_const.sub continuousOn_id).mul cb)
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => f s * A s) hT.le
    ((continuousOn_const.sub continuousOn_id).mul ca) (fun s hs => (df s).mul (dA s hs))
    (cI.intervalIntegrable_of_Icc hT.le)
  have e := J f (contDiff_const.sub contDiff_id) (sub_self T)
  simp only [intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo] at I
  change (∫ t, _ ∂intervalMeasure T) = _ at I
  simp only [(df _).deriv] at e
  rw [e] at I
  simp only [f,sub_self,zero_mul,sub_zero,zero_sub,zero_eq_neg,mul_eq_zero,hT.ne',false_or] at I
  have H0 : A 0 = 0 := I
  intro t ht
  simpa only [H0,sub_zero] using weakDeriv_trace_fundamental hT ca (continuousOn_interval_memLp cb) dw t ht

theorem probe_value {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {χ : SmoothInput L} (W : PositiveAdjoint χ)
    (y : ℝ → IntervalL2 L) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv a t*⟪W.state,y t⟫+a t*(⟪W.state,y t⟫-⟪testState χ,y t⟫) =
      ∫ x, y t x*(dtField T (W.timeTest a) t x+dxField L 1 (W.timeTest a) t x+
        dxField L 3 (W.timeTest a) t x) ∂intervalMeasure L := by
  have dw (x : ℝ) : dtField T (W.timeTest a) t x=deriv a t*W.w x := by
    change derivWithin (fun s => a s*W.w x) (Icc 0 T) t=_
    exact ((ha.differentiable (by simp) t).hasDerivAt.mul_const _).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hT _ (Ioo_subset_Icc_self ht))
  have iw := interval_mul_integrable W.state (y t) W.state_ae
  have ic := interval_mul_integrable (testState χ) (y t) (smooth_memLp χ).coeFn_toLp
  calc
    _ = (∫ x, deriv a t*(y t x*W.w x)+a t*(y t x*W.w x-y t x*χ x) ∂intervalMeasure L) := by
      have iSub : Integrable (fun x => y t x*W.w x-y t x*χ x) (intervalMeasure L) := iw.sub ic
      rw [integral_add (iw.const_mul (deriv a t)) (iSub.const_mul (a t)),integral_const_mul,integral_const_mul,
        integral_sub iw ic,← intervalInner_eq W.state (y t) W.state_ae,
        ← intervalInner_eq (testState χ) (y t) (smooth_memLp χ).coeFn_toLp]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      have ⟨d1,d3⟩ := W.spatial_rate hL a t x (Ioo_subset_Icc_self hx)
      rw [dw,d1,d3]; ring

private theorem probe {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {χ : SmoothInput L} (W : PositiveAdjoint χ)
    {y : ℝ → IntervalL2 L} (hw : ForcedWeak L T 0 0 y) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (atT : a T=0) :
    (∫ t, deriv a t*⟪W.state,y t⟫+a t*(⟪W.state,y t⟫-⟪testState χ,y t⟫) ∂intervalMeasure T)=0 := by
  refine Eq.trans (integral_congr_ae ?_) (zero_residual hw (W.test hL ha atT))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact probe_value hL hT W y a ha ht

theorem regularized_of_scalar {L T : ℝ} (P : PositiveFamily L) {y : ℝ → IntervalL2 L}
    (hL : 0 < L) (cy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (H : ∀ (χ : SmoothInput L) (W : PositiveAdjoint χ),
      ⟪W.state,y t⟫=∫ s in (0:ℝ)..t, ⟪W.state,y s⟫-⟪testState χ,y s⟫) :
    P.R 1 (y t)=∫ s in (0:ℝ)..t, P.R 1 (y s)-y s := by
  let J := P.R 1
  let U := fun s => J (y s)
  have cu : ContinuousOn U (Icc 0 T) := J.continuous.comp_continuousOn cy
  apply (smoothControls_dense L).eq_of_inner_right ℝ
  rintro z ⟨χ,hχ⟩
  have hz : z=testState χ := Lp.ext (hχ.trans (smooth_memLp χ).coeFn_toLp.symm)
  subst z
  obtain ⟨W⟩ := positive_adjoint_exists hL χ
  have pair (s : ℝ) : ⟪W.state,y s⟫=⟪testState χ,U s⟫ := by
    have g : OperatorGraph L (U s) (y s-U s) := (P.graph zero_lt_one _ _).mpr (by simp [U,J])
    simpa only [add_sub_cancel] using W.pairing hL g
  let A := fun s => ⟪testState χ,U s⟫
  let B := fun s => ⟪testState χ,U s-y s⟫
  have hB : ContinuousOn (fun s => U s-y s) (Icc 0 T) := cu.sub cy
  have I : A t=∫ s in (0:ℝ)..t, B s := by
    simpa only [A,B,inner_sub_right,← pair] using H χ W
  have hi : IntervalIntegrable (fun s => U s-y s) volume 0 t := (hB.mono (by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  exact I.trans ((innerSL ℝ (testState χ)).intervalIntegral_comp_comm hi)

/-- Regularization by the genuine shift R=(I+A)⁻¹ gives a strongly
differentiable trajectory from the time-continuous weak identity alone. -/
theorem regularized_integral {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (P : PositiveFamily L)
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T)) (hw : ForcedWeak L T 0 0 y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    P.R 1 (y t) = ∫ s in (0:ℝ)..t, P.R 1 (y s)-y s := by
  apply regularized_of_scalar P hL cy ht
  intro χ W
  exact time_identity hT (continuousOn_const.inner cy) ((continuousOn_const.inner cy).sub (continuousOn_const.inner cy))
    (probe hL hT W hw) t ht

theorem zero_of_regularized {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (P : PositiveFamily L)
    {v : ℝ → IntervalL2 L} (cv : ContinuousOn v (Icc 0 T))
    (hi : ∀ t ∈ Icc 0 T, P.R 1 (v t)=∫ s in (0:ℝ)..t, P.R 1 (v s)-v s) :
    EqOn v 0 (Icc 0 T) := by
  let U := fun t => P.R 1 (v t)
  have cu : ContinuousOn U (Icc 0 T) := (P.R 1).continuous.comp_continuousOn cv
  have hD : ContinuousOn (fun s => U s-v s) (Icc 0 T) := cu.sub cv
  have e (t) (ht : t ∈ Icc 0 T) : U t=∫ s in (0:ℝ)..t, U s-v s := hi t ht
  have dU (t) (ht : t ∈ Ioo 0 T) : HasDerivAt U (U t-v t) t := by
    have hi : IntervalIntegrable (fun s => U s-v s) volume 0 t := (hD.mono (by
      rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    have co := hD.mono Ioo_subset_Icc_self
    apply (intervalIntegral.integral_hasDerivAt_right hi (co.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (co.continuousAt (isOpen_Ioo.mem_nhds ht))).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact e s hs
  have g (t) : OperatorGraph L (U t) (v t-U t) := (P.graph zero_lt_one _ _).mpr (by simp [U])
  have mono : AntitoneOn (fun t => ‖U t‖^2) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (cu.norm.pow 2)
    · rw [interior_Icc]; exact fun t ht => (dU t ht).norm_sq.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      change deriv (fun u => ‖U u‖^2) t ≤ 0
      rw [(dU t ht).norm_sq.deriv,← neg_sub (v t) (U t),inner_neg_right,real_inner_comm]
      linarith only [graph_accretive hL (g t)]
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have z0 : U 0 = 0 := by simpa only [intervalIntegral.integral_same] using e 0 h₀
  intro t ht
  have m := mono h₀ ht ht.1
  change ‖U t‖^2 ≤ ‖U 0‖^2 at m
  rw [z0,norm_zero] at m
  have zt : U t=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (U t)])
  have gg := g t
  rw [zt,sub_zero] at gg
  exact operatorGraph_zero_input hL gg

/-- All time-continuous forced weak trajectories with identical data agree
on the closed physical time interval, without an assumed initial trace. -/
theorem forced_curves_unique {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {d : NeumannData L T} {q : KdVForcing L T} {y z : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (hy : ForcedWeak L T d q y) (hz : ForcedWeak L T d q z) : EqOn y z (Icc 0 T) := by
  let v := y-z
  have cv : ContinuousOn v (Icc 0 T) := cy.sub cz
  have H := forcedWeak_sub_curves hL hT cy cz hy hz
  let P := positiveFamily hL
  have ee := zero_of_regularized hL hT P cv (fun _ ht => regularized_integral hL hT P cv H ht)
  exact fun _ ht => sub_eq_zero.mp (ee ht)

end KdVFull.Linear
