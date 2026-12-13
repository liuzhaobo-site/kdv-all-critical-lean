module
public import KdVFull.Linear.AdjointTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory intervalIntegral KdV
open scoped Topology RealInnerProductSpace
namespace KdVFull.Linear.PositiveAdjoint

variable {L : ℝ} {χ : SmoothInput L} (W : PositiveAdjoint χ)

def state : IntervalL2 L :=
  (continuousOn_interval_memLp (show ContinuousOn W.w (Icc 0 L) from
    fun x hx => (W.dw x hx).continuousWithinAt)).toLp _

theorem state_ae : ⇑W.state =ᵐ[intervalMeasure L] W.w := MemLp.coeFn_toLp _

/-- Green's identity for the shifted adjoint tests and the actual H³ graph. -/
theorem pairing (hL : 0 < L) {x f : IntervalL2 L} (hg : OperatorGraph L x f) :
    ⟪W.state,x+f⟫ = ⟪testState χ,x⟫ := by
  obtain ⟨v,p,q,d,md,hx,hf,v0,vL,pL,H⟩ := hg
  obtain ⟨aq,dq⟩ := graph_primitive_regular hL md (fun t ht => (H t ht).2.2)
  have cq : ContinuousOn q (Icc 0 L) := uIcc_of_le hL.le ▸ aq.continuousOn
  obtain ⟨ap,dp⟩ := graph_primitive_regular hL (continuousOn_interval_memLp cq) (fun t ht => (H t ht).2.1)
  have cp : ContinuousOn p (Icc 0 L) := uIcc_of_le hL.le ▸ ap.continuousOn
  obtain ⟨av,dv⟩ := graph_primitive_regular hL (continuousOn_interval_memLp cp) (fun t ht => (H t ht).1)
  have cw : ContinuousOn W.w (Icc 0 L) := fun t ht => (W.dw t ht).continuousWithinAt
  have cwp : ContinuousOn W.p (Icc 0 L) := fun t ht => (W.dp t ht).continuousWithinAt
  have cwq : ContinuousOn W.q (Icc 0 L) := fun t ht => (W.dq t ht).continuousWithinAt
  have ac {a b : ℝ → ℝ} (da : ∀ x ∈ Icc 0 L, HasDerivWithinAt a (b x) (Icc 0 L) x)
      (cb : ContinuousOn b (Icc 0 L)) : AbsolutelyContinuousOnInterval a 0 L := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hL.le,contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)]
    exact ⟨fun t ht => (da _ ht).differentiableWithinAt,cb.congr fun t ht =>
      (da t ht).derivWithin (uniqueDiffOn_Icc hL t ht)⟩
  let flux := Moment.greenFlux v p q W.w W.p W.q
  have af : AbsolutelyContinuousOnInterval flux 0 L :=
    (((av.fun_mul (ac W.dw cwp)).add (aq.fun_mul (ac W.dw cwp))).sub
      (ap.fun_mul (ac W.dp cwq))).add (av.fun_mul (ac W.dq ((cw.sub cwp).sub χ.contDiff.continuous.continuousOn)))
  have df : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt flux ((p t+d t)*W.w t+v t*(W.w t-χ t)) t := by
    filter_upwards [dv,dp,dq,volume.ae_ne (0:ℝ),volume.ae_ne L] with t hv hp hq h0 h1 ht
    have hi : t ∈ Icc 0 L := uIcc_of_le hL.le ▸ ht
    have nh := Icc_mem_nhds (lt_of_le_of_ne hi.1 h0.symm) (lt_of_le_of_ne hi.2 h1)
    convert Moment.greenFlux_derivative (hv ht) (hp ht) (hq ht) ((W.dw _ hi).hasDerivAt nh)
      ((W.dp _ hi).hasDerivAt nh) ((W.dq _ hi).hasDerivAt nh) using 1
    ring
  have E := ac_primitive hL.le af df (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)
  simp only [flux,Moment.greenFlux,W.boundary.1,W.boundary.2.1,W.boundary.2.2,v0,vL,pL,
    mul_zero,zero_mul,add_zero,sub_zero] at E
  rw [integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at E
  have I (a b : IntervalL2 L) : Integrable (fun s => a s*b s) (intervalMeasure L) :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  rw [← sub_eq_zero, L2.inner_def,L2.inner_def]
  have E' : (∫ s, (x+f) s*W.state s-x s*testState χ s ∂intervalMeasure L)=0 := by
    refine Eq.trans (integral_congr_ae ?_) E.symm
    filter_upwards [Lp.coeFn_add x f,W.state_ae,hx,hf,(smooth_memLp χ).coeFn_toLp] with s ha hw hv hfs hc
    change (x+f) s = x s+f s at ha
    simp only [ha,hw,hv,hfs,hc]; ring
  rw [integral_sub (I (x+f) W.state) (I x (testState χ))] at E'
  exact E'

end KdVFull.Linear.PositiveAdjoint
