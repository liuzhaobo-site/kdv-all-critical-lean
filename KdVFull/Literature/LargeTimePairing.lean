module
public import KdVFull.Spectrum.InvisibleModes
public import KdVFull.Literature.LargeTimeExpansion

@[expose] public section
noncomputable section
open Set KdV MeasureTheory KdVFull.Spectrum
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Literature.LargeTime

private def waveTest {L : ℝ} (W : InvisibleWave L) (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  g z.1*W.val z.1 z.2

private theorem waveTest_dx {L : ℝ} (W : InvisibleWave L) (hL : 0<L) (g : ℝ → ℝ)
    (n : ℕ) (t : ℝ) {x : ℝ} (hx : x∈Icc 0 L) :
    dxField L n (waveTest W g) t x=g t*iteratedDeriv n (W.val t) x := by
  have h : ContDiff ℝ ∞ (W.val t) := W.smooth.comp (contDiff_const.prodMk contDiff_id)
  change iteratedDerivWithin n (fun s => g t*W.val t s) (Icc 0 L) x=_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
    (contDiffAt_const.mul (h.contDiffAt.of_le (by simp))) hx,iteratedDeriv_const_mul_field]

private theorem waveTest_data {L T : ℝ} (W : InvisibleWave L) (hL : 0<L) (hT : 0<T)
    (g : SmoothInput T) :
    AdjointTest L T (waveTest W g) ∧ ∀ t∈Icc 0 T, ∀ x∈Icc 0 L,
      dtField T (waveTest W g) t x+dxField L 1 (waveTest W g) t x+
      dxField L 3 (waveTest W g) t x = deriv g t*W.val t x := by
  constructor
  · refine ⟨(((g.contDiff.comp contDiff_fst).mul W.smooth).of_le (by simp)).contDiffOn,
      fun x _ => mul_eq_zero_of_left (show g T=0 from (test_iterate_boundary g 0).2.1) _,?_⟩
    intro t _
    obtain ⟨v0,vL,x0,_⟩ := W.ends t
    exact ⟨by simp [waveTest,v0],by simp [waveTest,vL],by
      rw [waveTest_dx W hL g 1 t (left_mem_Icc.mpr hL.le),iteratedDeriv_one,x0,mul_zero]⟩
  · intro t ht x hx
    have h : ContDiff ℝ ∞ (fun s => W.val s x) := W.smooth.comp (contDiff_id.prodMk contDiff_const)
    have dt := (((g.contDiff.differentiable (by simp) t).hasDerivAt.mul
      (h.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht))
    change derivWithin (fun s => g s*W.val s x) (Icc 0 T) t=_ at dt
    change derivWithin (fun s => g s*W.val s x) (Icc 0 T) t+_+_=_
    rw [dt,waveTest_dx W hL g 1 t hx,waveTest_dx W hL g 3 t hx,iteratedDeriv_one]
    linear_combination g t*W.pde t x

/-- Exact endpoint pairing with an invisible rotating solution for a forced energy
trajectory. Only the scalar component of the body force needs an L² representative. -/
theorem forced_wave_pairing {L T : ℝ} (hL : 0<L) (hT : 0<T) (W : InvisibleWave L)
    {q : KdVForcing L T} {u : IntervalL2 T} {y : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (h0 : y 0=0) (hw : ForcedWeak L T (0,u) q y)
    {b : ℝ → ℝ} (hb : MemLp b 2 (intervalMeasure T))
    (he : (fun t => ⟪W.state hL.le t,q t⟫) =ᵐ[intervalMeasure T] b) :
    ⟪W.state hL.le T,y T⟫ = ∫ t in 0..T, b t := by
  let m := fun t => ⟪W.state hL.le t,y t⟫
  have cm : ContinuousOn m (Icc 0 T) := (fieldState_continuous hL.le W.val W.smooth.continuous).continuousOn.inner cy
  have weak : HasIntervalWeakDeriv T m b := by
    intro g
    obtain ⟨gt,rate⟩ := waveTest_data W hL hT g
    have eq := hw _ gt
    have ini : (∫ x,(0:IntervalL2 L) x*waveTest W g (0,x) ∂intervalMeasure L)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
      exact mul_eq_zero_of_left (show (0:IntervalL2 L) x=0 from hx) _
    have bound : (∫ t,u t*dxField L 1 (waveTest W g) t L ∂intervalMeasure T)=0 := by
      apply integral_eq_zero_of_ae (ae_of_all _ _)
      intro t
      change u t*dxField L 1 (waveTest W g) t L=0
      rw [waveTest_dx W hL g 1 t (right_mem_Icc.mpr hL.le),iteratedDeriv_one,(W.ends t).2.2.2]
      ring
    change (∫ x,(0:IntervalL2 L) x*_ ∂intervalMeasure L)+(∫ t,u t*_ ∂intervalMeasure T)+_=0 at eq
    rw [ini,bound,zero_add,zero_add] at eq
    have int (t : ℝ) (ht : t∈Ioo 0 T) (h : ⟪W.state hL.le t,q t⟫=b t) :
        (∫ x, y t x*(dtField T (waveTest W g) t x+dxField L 1 (waveTest W g) t x+
          dxField L 3 (waveTest W g) t x)+q t x*waveTest W g (t,x) ∂intervalMeasure L)
        = deriv g t*m t+g t*b t := by
      have rep := fieldState_ae hL.le _ W.smooth.continuous t
      have yy := interval_mul_integrable (W.state hL.le t) (y t) rep
      have qq := interval_mul_integrable (W.state hL.le t) (q t) rep
      change _ = deriv g t*⟪W.state hL.le t,y t⟫+g t*b t
      have yi : ⟪W.state hL.le t,y t⟫=∫ x, y t x*W.val t x ∂intervalMeasure L :=
        intervalInner_eq _ (y t) rep
      have qi : ⟪W.state hL.le t,q t⟫=∫ x, q t x*W.val t x ∂intervalMeasure L :=
        intervalInner_eq _ (q t) rep
      rw [← h,yi,qi,
        ←integral_const_mul,←integral_const_mul,←integral_add (yy.const_mul _) (qq.const_mul _)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      rw [rate t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx)]
      dsimp [waveTest]
      ring
    have ref : (∫ t, deriv g t*m t+g t*b t ∂intervalMeasure T)=0 :=
      (integral_congr_ae (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,he] with t ht h
        exact (int t ht h).symm)).trans eq
    rw [integral_add (f:= fun t => deriv g t*m t) (g:= fun t => g t*b t)
      ((smooth_memLp (testDerivative g)).integrable_mul (continuousOn_interval_memLp cm))
      ((smooth_memLp g).integrable_mul hb)] at ref
    linarith only [ref]
  have H := weakDeriv_trace_fundamental hT cm hb weak T (right_mem_Icc.mpr hT.le)
  simpa only [m,h0,inner_zero_right,sub_zero] using H

end KdVFull.Literature.LargeTime
