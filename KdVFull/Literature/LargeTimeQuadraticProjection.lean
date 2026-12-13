module
public import KdVFull.Literature.LargeTimePairing
public import KdVFull.Literature.LargeTimeSeed

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory KdV KdV.Spectrum KdVFull.Spectrum
open scoped RealInnerProductSpace
namespace KdVFull.Literature.LargeTime
variable {L T : ℝ} {k l : ℕ}

/-- The projection of the genuine second-order PDE response is the quadratic
integral of the first-order orbit, for every second-order boundary control. -/
theorem second_projection (hL : 0<L) (hT : 0<T) (G : FrequencyData L k l) (d : ℝ)
    (F : LinearNeumannResponse hL.le hT.le) (u v : IntervalL2 T)
    (R : ClassicalNeumannRep hL.le hT.le (controlInput L u) (firstOrder F u)) :
    ⟪(rotatingWave G d).state hL.le T, energyCurve (secondOrder F u v) T⟫ =
      ∫ t in 0..T, ∫ x in 0..L, modeJet 1 G.a G.b G.c G.p d t x*(R.Y.val t x)^2/2 := by
  let W := rotatingWave G d
  let U := firstOrder F u
  let V := secondOrder F u v
  let prod := energyProductCLM hL.le hT.le U U
  let b := fun t => ∫ x in 0..L, modeJet 1 G.a G.b G.c G.p d t x*(R.Y.val t x)^2/2
  have cw : Continuous (Function.uncurry (modeJet 1 G.a G.b G.c G.p d)) := by
    unfold Function.uncurry modeJet jet mix; fun_prop
  have cb : Continuous b := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((cw.mul (R.Y.cont.pow 2)).div_const _) _ _
  have qc := (cascade_equations F u v).2
  apply forced_wave_pairing hL hT W (energyCurve_continuous V).continuousOn qc.1 qc.2 (segment_memLp _ cb)
  filter_upwards [Lp.coeFn_neg prod,energyProductCLM_ae hL.le hT.le U U,R.gradient,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t neg ep dx ht
  have mem := Ioo_subset_Icc_self ht
  have UV : ⇑(energyCurve U t) =ᵐ[intervalMeasure L] R.Y.val t := by
    unfold energyCurve flattenProfile
    rw [projIcc_of_mem hT.le mem]
    exact R.value ⟨t,mem⟩
  change (-prod) t = -(prod t) at neg
  change ⟪W.state hL.le t,(-prod) t⟫=b t
  rw [neg,inner_neg_right]
  have sp : ⟪W.state hL.le t,prod t⟫=∫ x, (prod t) x*W.val t x ∂intervalMeasure L :=
    intervalInner_eq _ _ (fieldState_ae hL.le _ W.smooth.continuous t)
  rw [sp]
  have ib : (∫ x, (prod t) x*W.val t x ∂intervalMeasure L) =
      ∫ x in 0..L, R.Y.val t x*R.Y.dx t x*W.val t x := by
    rw [← integral_intervalMeasure hL.le]
    apply integral_congr_ae
    filter_upwards [ep,dx,UV] with x e ex ev
    change (prod t) x=energyCurve U t x*U.val.2 t x at e
    rw [e,ev,ex]
  rw [ib]
  let W₁ := modeJet 1 G.a G.b G.c G.p d t
  have cY := R.Y.cont.comp (f:= fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  have cW := W.smooth.continuous.comp (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  have c₁ := cw.comp (f:=fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
  let m := fun x => W₁ x*(R.Y.val t x)^2/2
  let n := fun x => R.Y.val t x*R.Y.dx t x*W.val t x
  have im : IntervalIntegrable m volume 0 L := ((c₁.mul (cY.pow 2)).div_const _).intervalIntegrable 0 L
  have inn : IntervalIntegrable n volume 0 L := ((cY.mul (R.Y.contX t)).mul cW).intervalIntegrable 0 L
  have eq : (∫ x in 0..L, m x+n x)=0 := by
    calc
      _ = (W.val t L*(R.Y.val t L)^2/2)-(W.val t 0*(R.Y.val t 0)^2/2) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => W.val t x*(R.Y.val t x)^2/2) _ (im.add inn)
        intro x hx
        have dw : HasDerivAt (W.val t) (W₁ x) x := modeJet_x 0 G.a G.b G.c G.p d t x
        convert (dw.mul ((R.Y.space t x hx).1.fun_pow 2)).div_const 2 using 1
        dsimp [m,n]
        ring
      _ = 0 := by simp [(W.ends t).1,(W.ends t).2.1]
  rw [intervalIntegral.integral_add im inn] at eq
  change -(∫ x in 0..L, n x) = ∫ x in 0..L, m x
  linarith only [eq]

/-- A single nontrivial classical closed trajectory satisfying α=3hₓₓ excites
every prescribed rotating plane when run in its short coercive window. -/
theorem nonzero_second_projection (hL : 0<L) (hT : 0<T) (G : FrequencyData L k l) (hp : 0<G.p)
    {S θ : ℝ} {m : ℕ} (TS : T≤S) (phase : G.a*L=2*θ-m*(2*Real.pi))
    (hθ : 0≤θ) (hθ' : θ≤2*Real.pi/3) (cap : 2*G.p*S≤Real.pi/6)
    (timeSmall : linearMomentCost L*(2*S)≤1/4) (C : AiryProfile L T)
    (closed : ∀ s, s=0 ∨ s=T → ∀ x∈uIcc 0 L, C.h.val s x=0 ∧ C.v.val s x=0)
    (nz : ∃ s ∈ Icc 0 T, ∃ x ∈ Icc 0 L, C.h.val s x≠0)
    (F : LinearNeumannResponse hL.le hT.le) (u v : IntervalL2 T)
    (R : ClassicalNeumannRep hL.le hT.le (controlInput L u) (firstOrder F u))
    (orbit : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 L, R.Y.val s x=3*C.v.dx s x) :
    let d := Real.pi/2-(G.p*S+θ)
    0 < ⟪(rotatingWave G d).state hL.le T,energyCurve (secondOrder F u v) T⟫ := by
  let d := Real.pi/2-(G.p*S+θ)
  let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
  have pa : 0<A := inv_pos.mpr (mul_pos hp (vandermonde_pos G))
  have pos := C.loop_work_positive G hL hT hp TS phase hθ hθ' cap timeSmall closed nz
  let integrand := fun s x => modeJet 1 G.a G.b G.c G.p d s x*(R.Y.val s x)^2/2
  have slice (s : ℝ) (hs : s∈uIcc 0 T) :
      C.work G d A s = (2*A/3)*(∫ x in 0..L, integrand s x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [Rotating.wave,integrand]
    rw [orbit s (uIcc_of_le hT.le ▸ hs) x (uIcc_of_le hL.le ▸ hx)]
    ring
  have eq : (∫ s in 0..T, C.work G d A s) = (2*A/3)*(∫ s in 0..T, ∫ x in 0..L, integrand s x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr slice
  change 0<∫ s in 0..T, C.work G d A s at pos
  rw [eq] at pos
  change 0<⟪(rotatingWave G d).state hL.le T,energyCurve (secondOrder F u v) T⟫
  rw [second_projection hL hT G d F u v R]
  exact pos_of_mul_pos_right pos (by positivity : 0≤2*A/3)

end KdVFull.Literature.LargeTime
