module
public import KdVFull.Spectrum.ObservationLoop
public import KdVFull.Linear.EllipticSlices

@[expose] public section
noncomputable section
open Set MeasureTheory KdV KdVFull.Linear KdVFull.Rotating
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Spectrum

/-- Both time traces of a return are zero, so the temporal factor in
Green's formula is unrestricted at either endpoint. -/
theorem loop_port_test {L S : ℝ} (hL : 0<L) (hS : 0<S) {u : IntervalL2 S}
    {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S)) (y₀ : y 0=0) (yS : y S=0)
    (H : ForcedWeak L S (0,u) 0 y) {χ : SmoothInput L} (W : PositiveAdjoint χ)
    {a : ℝ → ℝ} (ca : ContDiff ℝ ∞ a) :
    (∫ t, deriv a t*⟪W.state,y t⟫+a t*(u t*W.p L+⟪W.state,y t⟫-⟪testState χ,y t⟫)
      ∂intervalMeasure S)=0 := by
  let A := fun t => ⟪W.state,y t⟫
  let B := fun t => u t*W.p L+⟪W.state,y t⟫-⟪testState χ,y t⟫
  have cA : ContinuousOn A (Icc 0 S) := continuousOn_const.inner cy
  have mA := continuousOn_interval_memLp cA
  have mB : MemLp B 2 (intervalMeasure S) := ((Lp.memLp u).mul_const _ |>.add mA).sub
    (continuousOn_interval_memLp (continuousOn_const.inner cy))
  have test (b : ℝ → ℝ) (cb : ContDiff ℝ ∞ b) (h : b S=0) :
      (∫ t, deriv b t*A t+b t*B t ∂intervalMeasure S)=0 := by
    refine (integral_congr_ae ?_).trans (port_identity W hL hS cb h cy (Or.inl rfl) H)
    filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure S)] with t ht
    change (0 : KdVForcing L S) t=0 at ht
    dsimp only [portLoad,A,B]
    rw [ht,inner_zero_right]
    ring
  have D : HasIntervalWeakDeriv S A B := by
    intro b
    have E := test b b.contDiff (test_iterate_boundary b 0).2.1
    rw [integral_add (f := fun t => deriv b t*A t) (g := fun t => b t*B t) ((smooth_memLp (testDerivative b)).integrable_mul mA)
      ((smooth_memLp b).integrable_mul mB)] at E
    linarith only [E]
  have intB := weakDeriv_trace_fundamental hS cA mB D S (right_mem_Icc.mpr hS.le)
  rw [intervalIntegral.integral_of_le hS.le,integral_Ioc_eq_integral_Ioo] at intB
  have zero : (∫ t,B t ∂intervalMeasure S)=0 := by simpa [A,y₀,yS] using intB.symm
  let b := fun s => a s-a S
  have cb : ContDiff ℝ ∞ b := ca.sub contDiff_const
  have eq := test b cb (sub_self _)
  have ib := ((segment_memLp (T := S) 2 (contDiff_infty_iff_deriv.mp cb).2.continuous).integrable_mul mA).add
    ((segment_memLp (T := S) 2 cb.continuous).integrable_mul mB)
  have db (s : ℝ) : deriv b s=deriv a s := ((ca.differentiable (by simp) s).hasDerivAt.sub_const _).deriv
  change (∫ t, deriv a t*A t+a t*B t ∂intervalMeasure S)=0
  calc
    _ = ∫ t,(deriv b t*A t+b t*B t)+a S*B t ∂intervalMeasure S := by
      apply integral_congr_ae; exact ae_of_all _ (fun t => by dsimp only; rw [db]; dsimp [b]; ring)
    _ = 0 := by rw [integral_add (f := fun t => deriv b t*A t+b t*B t) (g := fun t => a S*B t)
                  ib ((mB.integrable (by norm_num)).const_mul _),eq,integral_const_mul,zero]; ring

private theorem loop_shape_identity {L : ℝ} (hL : 0 < L) {χ : SmoothInput L} (W : PositiveAdjoint χ) :
    ⟪W.state,slopeState L⟫+⟪W.state,shapeState L⟫-⟪testState χ,shapeState L⟫ = -W.p L := by
  let B := neumannShape L
  let P := neumannSlope L
  let C := fun _ : ℝ => 2/L
  have cB : Continuous B := by unfold B neumannShape; fun_prop
  have cP : Continuous P := by unfold P neumannSlope; fun_prop
  have cw : ContinuousOn W.w (Icc 0 L) := fun x hx => (W.dw x hx).continuousWithinAt
  have cp : ContinuousOn W.p (Icc 0 L) := fun x hx => (W.dp x hx).continuousWithinAt
  have cq : ContinuousOn W.q (Icc 0 L) := fun x hx => (W.dq x hx).continuousWithinAt
  let M := Moment.greenFlux B P C W.w W.p W.q
  have cM : ContinuousOn M (Icc 0 L) :=
    (((cB.continuousOn.mul cw).add (continuousOn_const.mul cw)).sub (cP.continuousOn.mul cp)).add (cB.continuousOn.mul cq)
  let D := fun x => P x*W.w x+B x*W.w x-B x*χ x
  have cD : ContinuousOn D (Icc 0 L) := ((cP.continuousOn.mul cw).add (cB.continuousOn.mul cw)).sub
    (cB.continuousOn.mul χ.contDiff.continuous.continuousOn)
  have der (t) (ht : t ∈ Ioo 0 L) : HasDerivAt M (D t) t := by
    have nh := Icc_mem_nhds ht.1 ht.2
    have hi := Ioo_subset_Icc_self ht
    obtain ⟨d1,d2,d3⟩ := neumannShape_jets L t
    convert Moment.greenFlux_derivative d1 d2 d3 ((W.dw t hi).hasDerivAt nh)
      ((W.dp t hi).hasDerivAt nh) ((W.dq t hi).hasDerivAt nh) using 1
    dsimp [D,P,B]; ring
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le cM der (cD.intervalIntegrable_of_Icc hL.le)
  obtain ⟨b0,bL,pL⟩ := neumannShape_traces hL
  change B 0=0 at b0
  change B L=0 at bL
  change P L=1 at pL
  obtain ⟨w0,wL,wp⟩ := W.boundary
  simp only [M,Moment.greenFlux,b0,bL,pL,w0,wL,wp,zero_mul,mul_zero,one_mul,add_zero,sub_zero,zero_sub] at J
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at J
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  have I (a b : IntervalL2 L) : Integrable (fun s => a s*b s) (intervalMeasure L) := (Lp.memLp a).integrable_mul (Lp.memLp b)
  have E : (∫ x, slopeState L x*W.state x+shapeState L x*W.state x-shapeState L x*testState χ x ∂intervalMeasure L)=-W.p L := by
    refine (integral_congr_ae ?_).trans J
    filter_upwards [slopeState_ae L,shapeState_ae L,W.state_ae,(smooth_memLp χ).coeFn_toLp] with x h1 h2 h3 h4
    simp only [h1,h2,h3,h4,D,B,P]
  have isum : Integrable (fun s => slopeState L s*W.state s+shapeState L s*W.state s) (intervalMeasure L) :=
    (I (slopeState L) W.state).add (I (shapeState L) W.state)
  rw [integral_sub isum (I (shapeState L) (testState χ)),integral_add (I (slopeState L) W.state)
    (I (shapeState L) W.state)] at E
  exact E

/-- A scalar port equation on the dense positive-resolvent test space
recovers the physical homogeneous graph of the quadratic Neumann lift. -/
theorem graph_of_port {L : ℝ} (hL : 0<L) (z v : IntervalL2 L) (g : ℝ)
    (h : ∀ (χ : SmoothInput L) (W : PositiveAdjoint χ),
      ⟪W.state,v⟫=g*W.p L+⟪W.state,z⟫-⟪testState χ,z⟫) :
    OperatorGraph L (z-g • shapeState L) (-v-g • slopeState L) := by
  let R := positiveFamily hL
  apply (R.graph zero_lt_one _ _).mpr
  rw [one_smul]
  apply (smoothControls_dense L).eq_of_inner_right ℝ
  rintro a ⟨χ,hχ⟩
  have ha : a=testState χ := Lp.ext (hχ.trans (smooth_memLp χ).coeFn_toLp.symm)
  subst a
  obtain ⟨W⟩ := positive_adjoint_exists hL χ
  have pair (b : IntervalL2 L) : ⟪testState χ,R.R 1 b⟫=⟪W.state,b⟫ := by
    have hg : OperatorGraph L (R.R 1 b) (b-R.R 1 b) := (R.graph zero_lt_one _ _).mpr (by simp)
    simpa only [add_sub_cancel] using (W.pairing hL hg).symm
  rw [pair]
  simp only [inner_sub_right,inner_add_right,inner_neg_right,real_inner_smul_right]
  linear_combination h χ W + g * (loop_shape_identity hL W)

end KdVFull.Spectrum
