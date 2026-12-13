module
public import KdVFull.Linear.WeakUniqueness
public import KdV.Control.WeakElliptic
public import KdV.Control.EllipticRegularity

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
open Set MeasureTheory KdV
open scoped RealInnerProductSpace
namespace KdVFull.Linear

private theorem shape_identity {L : ℝ} (hL : 0 < L) {χ : SmoothInput L} (W : PositiveAdjoint χ) :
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

/-- A time-strong forced weak trajectory obeys the true elliptic graph at
every physical time after subtracting its inhomogeneous Neumann lift. -/
theorem forcedWeak_elliptic_slice {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {x₀ : IntervalL2 L} {u : IntervalL2 T} {q : KdVForcing L T} {g : ℝ → ℝ} {y v Q : ℝ → IntervalL2 L}
    (cy : ContinuousOn y (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T)) (cQ : ContinuousOn Q (Icc 0 T))
    (cg : ContinuousOn g (Icc 0 T)) (hu : ⇑u =ᵐ[intervalMeasure T] g) (hq : ⇑q =ᵐ[intervalMeasure T] Q)
    (dy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (v t) (Icc 0 T) t) (H : ForcedWeak L T (x₀,u) q y) :
    ∀ t ∈ Icc 0 T, OperatorGraph L (y t-g t • shapeState L) (Q t-v t-g t • slopeState L) := by
  let R := positiveFamily hL
  intro t ht
  apply (R.graph zero_lt_one _ _).mpr
  rw [one_smul]
  apply (smoothControls_dense L).eq_of_inner_right ℝ
  rintro z ⟨χ,hχ⟩
  have hz : z=testState χ := Lp.ext (hχ.trans (smooth_memLp χ).coeFn_toLp.symm)
  subst z
  obtain ⟨W⟩ := positive_adjoint_exists hL χ
  let A := fun s => ⟪W.state,y s⟫
  let V := fun s => ⟪W.state,v s⟫
  let B := fun s => g s*W.p L+(⟪W.state,y s⟫-⟪testState χ,y s⟫)+⟪W.state,Q s⟫
  have cA : ContinuousOn A (Icc 0 T) := continuousOn_const.inner cy
  have cV : ContinuousOn V (Icc 0 T) := continuousOn_const.inner cv
  have cB : ContinuousOn B (Icc 0 T) := ((cg.mul continuousOn_const).add (cA.sub
    (continuousOn_const.inner cy))).add (continuousOn_const.inner cQ)
  have dw : HasIntervalWeakDeriv T A B := by
    intro a
    obtain ⟨a0,aT,_⟩ := test_iterate_boundary a 0
    change a 0=0 at a0
    let φ := W.timeTest a
    have J := H φ (W.test hL a.contDiff aT)
    have ini : (∫ x, x₀ x*φ (0,x) ∂intervalMeasure L)=0 := by simp [φ,PositiveAdjoint.timeTest,a0]
    change (∫ x, x₀ x*φ (0,x) ∂intervalMeasure L)+(∫ s, u s*dxField L 1 φ s L ∂intervalMeasure T)+_=0 at J
    rw [ini,zero_add] at J
    let bd := fun s => g s*(a s*W.p L)
    let vol := fun s => deriv a s*A s+a s*(⟪W.state,y s⟫-⟪testState χ,y s⟫)+a s*⟪W.state,Q s⟫
    have hbd : ContinuousOn bd (Icc 0 T) := cg.mul (a.contDiff.continuous.continuousOn.mul continuousOn_const)
    have hvol : ContinuousOn vol (Icc 0 T) :=
      ((((testDerivative a).contDiff.continuous.continuousOn.mul cA).add (a.contDiff.continuous.continuousOn.mul
        (cA.sub (continuousOn_const.inner cy)))).add (a.contDiff.continuous.continuousOn.mul (continuousOn_const.inner cQ)))
    have integr {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 T)) : Integrable f (intervalMeasure T) :=
      (continuousOn_interval_memLp cf).integrable (by norm_num)
    have eB : (∫ s, bd s ∂intervalMeasure T)=∫ s,u s*dxField L 1 φ s L ∂intervalMeasure T := by
      apply integral_congr_ae
      filter_upwards [hu] with s hu'
      rw [hu',(W.spatial_rate hL a s L ⟨hL.le,le_rfl⟩).1]
    have eV (s : ℝ) (hs : s ∈ Ioo 0 T) (eqs : q s=Q s) :
        vol s=∫ x,y s x*(dtField T φ s x+dxField L 1 φ s x+dxField L 3 φ s x)+q s x*φ (s,x) ∂intervalMeasure L := by
      let k := fun x => dtField T φ s x+dxField L 1 φ s x+dxField L 3 φ s x
      have ka {x} (hx : x ∈ Icc 0 L) : k x=deriv a s*W.w x+a s*(W.w x-χ x) := by
        have dt : dtField T φ s x=deriv a s*W.w x := by
          change derivWithin (fun u => a u*W.w x) (Icc 0 T) s=_
          exact ((a.contDiff.differentiable (by simp) s).hasDerivAt.mul_const (W.w x)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hT _ (Ioo_subset_Icc_self hs))
        obtain ⟨e1,e3⟩ := W.spatial_rate hL a s x hx
        dsimp only [k]; rw [dt,e1,e3]; ring
      have cw : ContinuousOn W.w (Icc 0 L) := fun x hx => (W.dw x hx).continuousWithinAt
      have ck : ContinuousOn k (Icc 0 L) := ((continuousOn_const.mul cw).add
        (continuousOn_const.mul (cw.sub χ.contDiff.continuous.continuousOn))).congr (fun _ hx => ka hx)
      have i1 : Integrable (fun x => y s x*k x) (intervalMeasure L) :=
        (Lp.memLp _).integrable_mul (continuousOn_interval_memLp ck)
      have i2 : Integrable (fun x => q s x*φ (s,x)) (intervalMeasure L) := by
        change Integrable (fun x => q s x*(a s*W.w x)) _
        exact (Lp.memLp (q s)).integrable_mul ((continuousOn_interval_memLp cw).const_mul (a s))
      rw [integral_add i1 i2]
      refine congrArg₂ (·+·) (probe_value hL hT W y a a.contDiff hs) ?_
      rw [← innerSL_apply_apply (𝕜 := ℝ),intervalInner_eq _ _ W.state_ae,← integral_const_mul,eqs]
      exact integral_congr_ae (ae_of_all _ (fun x => by change _=Q s x*(a s*W.w x); ring))
    have J' : (∫ s, deriv a s*A s+a s*B s ∂intervalMeasure T)=0 := by
      refine (integral_congr_ae (g := fun s => bd s+vol s) (ae_of_all _ (fun s => by dsimp [bd,vol,B,A]; ring))).trans ?_
      rw [integral_add (integr hbd) (integr hvol),eB]
      have eq := integral_congr_ae (hq.and (ae_restrict_mem (μ := volume) measurableSet_Ioo) |>.mono
        (fun s hh => eV s hh.2 hh.1))
      rw [eq]; exact J
    rw [integral_add (f := fun s => deriv a s*A s) (g := fun s => a s*B s)
      ((smooth_memLp (testDerivative a)).integrable_mul (continuousOn_interval_memLp cA))
      ((smooth_memLp a).integrable_mul (continuousOn_interval_memLp cB))] at J'
    linarith
  have dv := weak_of_within_continuous hT cA cV (fun s hs =>
    (innerSL ℝ W.state).hasFDerivAt.comp_hasDerivWithinAt s (dy s hs))
  have ep := interval_trace_unique hT (dv.unique (continuousOn_interval_memLp cV) (continuousOn_interval_memLp cB) dw) cV cB ht
  have pair (b : IntervalL2 L) : ⟪testState χ,R.R 1 b⟫=⟪W.state,b⟫ := by
    have hg : OperatorGraph L (R.R 1 b) (b-R.R 1 b) := (R.graph zero_lt_one _ _).mpr (by simp)
    simpa only [add_sub_cancel] using (W.pairing hL hg).symm
  rw [pair]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
  dsimp only [V,B] at ep
  linear_combination ep + g t * (shape_identity hL W)

/-- The homogeneous elliptic graph required by the cylinder-source theorem is
automatic for a twice-time-differentiable actual nonlinear weak energy solution. -/
theorem controlledGraph_of_weak {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (U : SecondEnergyJet hL.le hT.le) {x₀ : IntervalL2 L} {u : IntervalL2 T} {g : ℝ → ℝ}
    (cg : ContinuousOn g (Icc 0 T)) (hu : ⇑u =ᵐ[intervalMeasure T] g)
    (hw : WeakIdentity L T x₀ u (energyCurve U.y) U.y.val.2) : U.ControlledGraph g := by
  let P := fun t => spatialProductCLM hL.le (U.p t) (U.p t)
  have cP : ContinuousOn P (Icc 0 T) := ((spatialProductCLM hL.le).continuous.comp_continuousOn U.p_cont).clm_apply U.p_cont
  let q := -(energyProductCLM hL.le hT.le U.y U.y)
  have hq : ⇑q =ᵐ[intervalMeasure T] fun t => -P t := by
    filter_upwards [Lp.coeFn_neg (energyProductCLM hL.le hT.le U.y U.y),
      (spatialProductCLM hL.le).coeFn_holder (r := 1) U.y.val.2 U.y.val.2,(U.p_slice hL).2] with t ht hp he
    change q t = -(energyProductCLM hL.le hT.le U.y U.y t) at ht
    change energyProductCLM hL.le hT.le U.y U.y t = spatialProductCLM hL.le (U.y.val.2 t) (U.y.val.2 t) at hp
    change q t = -(spatialProductCLM hL.le (U.p t) (U.p t))
    rw [ht,hp,he]
  have H : ForcedWeak L T (x₀,u) q (energyCurve U.y) := (forcedWeak_neg_product hL.le hT.le (x₀,u) U.y).mpr hw
  have j := KdVFull.Linear.forcedWeak_elliptic_slice hL hT (energyCurve_continuous U.y).continuousOn
    (energyCurve_continuous U.v).continuousOn cP.neg cg hu hq U.time H
  intro t ht
  convert j t ht using 2
  change -energyCurve U.v t-P t-g t • slopeState L = -P t-energyCurve U.v t-g t • slopeState L
  abel


end KdVFull.Linear
