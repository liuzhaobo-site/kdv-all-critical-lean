module
public import KdVFull.Linear.Generator
public import KdV.Control.OrbitClassical

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
namespace KdVFull.Linear
structure ResolventDerivatives {L : ℝ} (hL : 0 ≤ L) (G : IntervalL2 L →L[ℝ] IntervalL2 L) where
  P : IntervalL2 L →L[ℝ] IntervalL2 L
  Q : IntervalL2 L →L[ℝ] IntervalL2 L
  D : IntervalL2 L →L[ℝ] IntervalL2 L
  first : ∀ f, HasIntervalWeakDeriv L (G f) (P f)
  second : ∀ f, HasIntervalWeakDeriv L (P f) (Q f)
  third : ∀ f, HasIntervalWeakDeriv L (Q f) (D f)
  sum : ∀ f, P f + D f = f-G f
  traces : ∀ f, let v := flattenProfile hL (sobolevProfile hL (G f,P f))
                let p := flattenProfile hL (sobolevProfile hL (P f,Q f))
                v 0 = 0 ∧ v L = 0 ∧ p L = 0

theorem resolventDerivatives_exist {L : ℝ} (hL : 0 < L) (G : IntervalL2 L →L[ℝ] IntervalL2 L)
    (hg : ∀ f, OperatorGraph L (G f) (f-G f)) : Nonempty (ResolventDerivatives hL.le G) := by
  have jets (f : IntervalL2 L) : ∃ p q d : IntervalL2 L,
      HasIntervalWeakDeriv L (G f) p ∧ HasIntervalWeakDeriv L p q ∧ HasIntervalWeakDeriv L q d ∧
      p+d = f-G f ∧ (let v := flattenProfile hL.le (sobolevProfile hL.le (G f,p))
                 let s := flattenProfile hL.le (sobolevProfile hL.le (p,q))
                 v 0 = 0 ∧ v L = 0 ∧ s L = 0) := by
    obtain ⟨v,p,q,d,⟨_,mp,mq,md,dv,dp,dq⟩,hx,hf,cv,cp,h0,h1,h2⟩ :=
      (operatorGraph_iff_sobolev hL _ _).mp (hg f)
    let P : IntervalL2 L := mp.toLp
    let Q : IntervalL2 L := mq.toLp
    let D : IntervalL2 L := md.toLp
    have w1 : HasIntervalWeakDeriv L (G f) P := dv.congr_ae hx.symm mp.coeFn_toLp.symm
    have w2 : HasIntervalWeakDeriv L P Q := dp.congr_ae mp.coeFn_toLp.symm mq.coeFn_toLp.symm
    have w3 : HasIntervalWeakDeriv L Q D := dq.congr_ae mq.coeFn_toLp.symm md.coeFn_toLp.symm
    refine ⟨P,Q,D,w1,w2,w3,?_,?_⟩
    · apply Lp.ext
      exact (Lp.coeFn_add P D).trans ((mp.coeFn_toLp.add md.coeFn_toLp).trans (hf.mono fun _ h => h.symm))
    · have eqv := interval_trace_unique hL ((sobolevProfile_ae hL _ _ w1).symm.trans hx)
          ((sobolevProfile hL.le (G f,P)).continuous.comp continuous_projIcc).continuousOn cv
      have eqp := interval_trace_unique hL ((sobolevProfile_ae hL _ _ w2).symm.trans mp.coeFn_toLp)
          ((sobolevProfile hL.le (P,Q)).continuous.comp continuous_projIcc).continuousOn cp
      exact ⟨(eqv (left_mem_Icc.mpr hL.le)).trans h0,(eqv (right_mem_Icc.mpr hL.le)).trans h1,
        (eqp (right_mem_Icc.mpr hL.le)).trans h2⟩
  choose p q d hp hq hd hs hb using jets
  obtain ⟨P,hP⟩ := bounded_weakDerivative hL G (fun f => ⟨p f,hp f⟩)
  have eqP : ∀ f, P f = p f := fun f => Lp.ext ((hP f).unique (Lp.memLp _) (Lp.memLp _) (hp f))
  obtain ⟨Q,hQ⟩ := bounded_weakDerivative hL P (fun f => ⟨q f,eqP f ▸ hq f⟩)
  have eqQ : ∀ f, Q f = q f := fun f => Lp.ext ((hQ f).unique (Lp.memLp _) (Lp.memLp _) (eqP f ▸ hq f))
  let D := ContinuousLinearMap.id ℝ (IntervalL2 L) - G - P
  have eqD (f) : D f = d f := by
    change f - G f - P f = _
    rw [eqP,sub_eq_iff_eq_add,add_comm,hs]
  exact ⟨⟨P,Q,D,hP,hQ,fun f => eqQ f ▸ eqD f ▸ hd f,
    fun f => eqP f ▸ eqD f ▸ hs f,fun f => eqP f ▸ eqQ f ▸ hb f⟩⟩


private def extendLinearJets {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u ux uxx uxxx ut : ℝ → ℝ → ℝ)
    (c₀ : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 L))
    (c₁ : ContinuousOn (Function.uncurry ux) (Icc 0 T ×ˢ Icc 0 L))
    (c₃ : ContinuousOn (Function.uncurry uxxx) (Icc 0 T ×ˢ Icc 0 L))
    (cₜ : ContinuousOn (Function.uncurry ut) (Icc 0 T ×ˢ Icc 0 L))
    (dₜ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun s => u s x) (ut t x) (Icc 0 T) t)
    (d₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (u t) (ux t x) (Icc 0 L) x)
    (d₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (ux t) (uxx t x) (Icc 0 L) x)
    (d₃ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (uxx t) (uxxx t x) (Icc 0 L) x) :
    Moment.ClassicalField L where
  val := Lift.rectExtend L T u
  dx := Lift.rectExtend L T ux
  dxx := Lift.rectExtend L T uxx
  dxxx := Lift.rectExtend L T uxxx
  dt := Lift.rectTimeRate L T ut
  time t x _ := Lift.rectExtend_time hL hT _ _ dₜ t x
  space t x hx := by
    rw [uIcc_of_le hL.le] at hx
    exact ⟨Lift.rectExtend_space hL hT _ _ d₁ t x hx,Lift.rectExtend_space hL hT _ _ d₂ t x hx,
      Lift.rectExtend_space hL hT _ _ d₃ t x hx⟩
  cont := Lift.rectExtend_continuous hL hT _ c₀
  contT := Lift.rectTimeRate_continuous hL hT _ cₜ
  contX t := (Lift.rectExtend_continuous hL hT _ c₁).comp (continuous_const.prodMk continuous_id)
  contXXX t := (Lift.rectExtend_continuous hL hT _ c₃).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1200000 in
/-- Realize a twice time-strong KdV orbit as a classical scalar field,
with its true data, all homogeneous boundary traces and its specified forcing. -/
theorem classicalField_exists {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (R : PositiveFamily L) {q q' : ℝ → IntervalL2 L} (U : RegularLinearOrbit L T q q')
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hrep : ∀ t ∈ Icc 0 T, ⇑(q t) =ᵐ[intervalMeasure L] f t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q' t) (Icc 0 T) t)
    (cq : ContinuousOn q' (Icc 0 T)) :
    ∃ Y : Moment.ClassicalField L, Continuous (Function.uncurry Y.dx) ∧
      (∀ t ∈ Icc 0 T, ⇑(U.val t) =ᵐ[intervalMeasure L] Y.val t) ∧
      (∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0 ∧ Y.dx t L = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = f t x) := by
  let G := R.R 1
  obtain ⟨J⟩ := resolventDerivatives_exist hL G (fun x => (R.graph zero_lt_one _ _).mpr (by simp [G]))
  let A := U.val + (q - U.vel)
  let B := U.vel + (q' - U.acc)
  have dA (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt A (B t) (Icc 0 T) t := (U.time t ht).add ((dq t ht).sub (U.timeVel t ht))
  have cA : ContinuousOn A (Icc 0 T) := fun t ht => (dA t ht).continuousWithinAt
  have cB : ContinuousOn B (Icc 0 T) := (show ContinuousOn U.vel (Icc 0 T) from fun t ht => (U.timeVel t ht).continuousWithinAt).add (cq.sub U.contAcc)
  have hvA (t) (ht : t ∈ Icc 0 T) : U.val t = G (A t) := by
    simpa only [G,A,Pi.add_apply,Pi.sub_apply,one_smul] using (R.graph zero_lt_one _ _).mp (U.graph t ht)
  have hvB (t) (ht : t ∈ Icc 0 T) : U.vel t = G (B t) := by
    simpa only [G,B,Pi.add_apply,Pi.sub_apply,one_smul] using (R.graph zero_lt_one _ _).mp (U.graphVel t ht)
  let F (a b : IntervalL2 L) := flattenProfile hL.le (sobolevProfile hL.le (a,b))
  let V := fun t => F (G (A t)) (J.P (A t))
  let P := fun t => F (J.P (A t)) (J.Q (A t))
  let Q := fun t => F (J.Q (A t)) (J.D (A t))
  let Vt := fun t => F (G (B t)) (J.P (B t))
  let D := fun t x => f t x - Vt t x - P t x
  have cF (a b : IntervalL2 L) : Continuous (F a b) :=
    (sobolevProfile hL.le (a,b)).continuous.comp continuous_projIcc
  let S := Icc 0 T ×ˢ Icc 0 L
  have cV : ContinuousOn (Function.uncurry V) S := sobolevProfile_joint (T := T) hL.le (fun t => G (A t)) (fun t => J.P (A t))
    (G.continuous.comp_continuousOn cA) (J.P.continuous.comp_continuousOn cA)
  have cP : ContinuousOn (Function.uncurry P) S := sobolevProfile_joint (T := T) hL.le (fun t => J.P (A t)) (fun t => J.Q (A t))
    (J.P.continuous.comp_continuousOn cA) (J.Q.continuous.comp_continuousOn cA)
  have cVt : ContinuousOn (Function.uncurry Vt) S := sobolevProfile_joint (T := T) hL.le (fun t => G (B t)) (fun t => J.P (B t))
    (G.continuous.comp_continuousOn cB) (J.P.continuous.comp_continuousOn cB)
  have cD : ContinuousOn (Function.uncurry D) S := (hf.continuousOn.sub cVt).sub cP
  have dVt (t) (ht : t ∈ Icc 0 T) (x : ℝ) (_ : x ∈ Icc 0 L) :
      HasDerivWithinAt (fun s => V s x) (Vt t x) (Icc 0 T) t := by
    apply sobolevProfile_time hL.le (fun t => G (A t)) (fun t => J.P (A t)) (G (B t)) (J.P (B t))
    · exact G.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht)
    · exact J.P.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht)
  have dV (t) (_ : t ∈ Icc 0 T) := sobolevProfile_spatial hL _ _ _ (J.first (A t)) (J.second (A t))
  have dP (t) (_ : t ∈ Icc 0 T) := sobolevProfile_spatial hL _ _ _ (J.second (A t)) (J.third (A t))
  have dQ (t) (ht : t ∈ Icc 0 T) : ∀ x ∈ Icc 0 L, HasDerivWithinAt (Q t) (D t x) (Icc 0 L) x := by
    have hv : ⇑(U.vel t) =ᵐ[intervalMeasure L] Vt t := by
      rw [hvB t ht]
      exact sobolevProfile_ae hL _ _ (J.first (B t))
    have hp := sobolevProfile_ae hL _ _ (J.second (A t))
    have hD : ⇑(J.D (A t)) =ᵐ[intervalMeasure L] D t := by
      have hs : J.D (A t) = q t - U.vel t - J.P (A t) := by
        rw [eq_sub_iff_add_eq,add_comm]
        have hh := J.sum (A t)
        rw [← hvA t ht] at hh
        change J.P (A t)+J.D (A t) = U.val t+(q t-U.vel t)-U.val t at hh
        simpa only [add_sub_cancel_left] using hh
      rw [hs]
      exact (Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans ((hrep t ht).sub hv)).sub hp)
    exact derivativeWithin_of_weak_continuous hL (cF _ _)
      (((hf.comp (continuous_const.prodMk continuous_id)).sub (cF _ _)).sub (cF _ _))
      ((J.third _).congr_ae (sobolevProfile_ae hL _ _ (J.third _)) hD)
  let Y := extendLinearJets hL hT V P Q D Vt cV cP cD cVt dVt dV dP dQ
  refine ⟨Y,Lift.rectExtend_continuous hL hT _ cP,?_,?_,?_⟩
  · intro t ht
    rw [hvA t ht]
    apply (sobolevProfile_ae hL _ _ (J.first (A t))).trans
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact (Lift.rectExtend_eq hL hT V ht (Ioo_subset_Icc_self hx)).symm
  · intro t ht
    change Lift.rectExtend L T V t 0 = 0 ∧ Lift.rectExtend L T V t L = 0 ∧ Lift.rectExtend L T P t L = 0
    simpa only [Lift.rectExtend_eq hL hT _ ht (left_mem_Icc.mpr hL.le),
      Lift.rectExtend_eq hL hT _ ht (right_mem_Icc.mpr hL.le)] using J.traces (A t)
  · intro t ht x hx
    rw [uIcc_of_le hL.le] at hx
    change Lift.rectTimeRate L T Vt t x + Lift.rectExtend L T P t x + Lift.rectExtend L T D t x = _
    rw [Lift.rectTimeRate_eq hL hT _ ht hx,Lift.rectExtend_eq hL hT _ ht hx,Lift.rectExtend_eq hL hT _ ht hx]
    dsimp only [D]
    ring


end KdVFull.Linear
