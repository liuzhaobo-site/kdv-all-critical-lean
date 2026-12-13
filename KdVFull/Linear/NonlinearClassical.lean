module
public import KdVFull.Linear.PositiveRegularity
public import KdV.Control.EllipticRegularity

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
namespace KdVFull.Linear
set_option maxHeartbeats 1000000 in
/-- Elliptic bootstrap on each time slice from energy time derivatives.
The input consists of two strong L² time derivatives and the homogeneous
Green graph for the boundary-lifted weak equation. -/
theorem classicalSource_exists {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (U : SecondEnergyJet hL.le hT.le) (g : ℝ → ℝ)
    (cg : ContinuousOn g (Icc 0 T)) (hg : U.ControlledGraph g) :
    ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, ⇑(energyCurve U.y t) =ᵐ[intervalMeasure L] Y.y t) ∧
      (∀ t ∈ Icc 0 T, ⇑(U.p t) =ᵐ[intervalMeasure L] Y.y₁ t) ∧
      ∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t := by
  let R := positiveFamily hL
  let G := R.R 1
  obtain ⟨J⟩ := resolventDerivatives_exist hL G (fun x => (R.graph zero_lt_one _ _).mpr (by simp [G]))
  let V0 := fun t => energyCurve U.y t-g t • shapeState L
  let A := fun t => V0 t+U.ellipticRhs g t
  have cV0 : ContinuousOn V0 (Icc 0 T) := (energyCurve_continuous U.y).continuousOn.sub (cg.smul continuousOn_const)
  have cA := cV0.add (U.ellipticRhs_cont g cg)
  have recover (t) (ht : t ∈ Icc 0 T) : V0 t=G (A t) := by
    simpa only [V0,G,A,one_smul] using (R.graph zero_lt_one _ _).mp (hg t ht)
  let F (a b : IntervalL2 L) := flattenProfile hL.le (sobolevProfile hL.le (a,b))
  have cf (a b : IntervalL2 L) : Continuous (F a b) :=
    (sobolevProfile hL.le (a,b)).continuous.comp continuous_projIcc
  let V := fun t => F (G (A t)) (J.P (A t))
  let P := fun t => F (J.P (A t)) (J.Q (A t))
  let Q := fun t => F (J.Q (A t)) (J.D (A t))
  let X := fun t x => P t x + g t * neumannSlope L x
  let XX := fun t x => Q t x + g t * (2/L)
  let XXX := fun t x => -U.vel t x - X t x - U.val t x * X t x
  let S := Icc 0 T ×ˢ Icc 0 L
  have cs : Continuous (neumannShape L) := by unfold neumannShape; fun_prop
  have cb : Continuous (neumannSlope L) := by unfold neumannSlope; fun_prop
  have cX : ContinuousOn (Function.uncurry X) S :=
    (sobolevProfile_joint (T := T) hL.le (fun t => J.P (A t)) (fun t => J.Q (A t))
      (J.P.continuous.comp_continuousOn cA) (J.Q.continuous.comp_continuousOn cA)).add
      ((cg.comp continuousOn_fst (fun _ hp => hp.1)).mul (cb.comp continuous_snd).continuousOn)
  have cXX : ContinuousOn (Function.uncurry XX) S :=
    (sobolevProfile_joint (T := T) hL.le (fun t => J.Q (A t)) (fun t => J.D (A t))
      (J.Q.continuous.comp_continuousOn cA) (J.D.continuous.comp_continuousOn cA)).add
      ((cg.comp continuousOn_fst (fun _ hp => hp.1)).mul continuousOn_const)
  have cv (t : ℝ) : Continuous (U.val t) := cf _ _
  have ct (t : ℝ) : Continuous (U.vel t) := cf _ _
  have cx (t : ℝ) : Continuous (X t) := (cf _ _).add (continuous_const.mul cb)
  have cy (t : ℝ) (ht : t ∈ Icc 0 T) : EqOn (U.val t)
      (fun x => V t x + g t * neumannShape L x) (Icc 0 L) := by
    have he : energyCurve U.y t = G (A t) + g t • shapeState L :=
      sub_eq_iff_eq_add.mp (recover t ht)
    apply interval_trace_unique hL _ (cv t).continuousOn ((cf _ _).add (continuous_const.mul cs)).continuousOn
    apply (U.val_ae hL ht).symm.trans
    rw [he]
    exact (Lp.coeFn_add ..).trans ((sobolevProfile_ae hL _ _ (J.first (A t))).add
      ((Lp.coeFn_smul ..).trans ((shapeState_ae L).const_smul (g t))))
  have d1 (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ Icc 0 L) :
      HasDerivWithinAt (U.val t) (X t x) (Icc 0 L) x := by
    have dv := sobolevProfile_spatial hL _ _ _ (J.first (A t)) (J.second (A t)) x hx
    exact (dv.add ((neumannShape_jets L x).1.const_mul (g t)).hasDerivWithinAt).congr_of_mem (cy t ht) hx
  have ex (t) (ht : t ∈ Icc 0 T) : ⇑(U.p t) =ᵐ[intervalMeasure L] X t := by
    have w := (weak_of_within_continuous hL (cv t).continuousOn (cx t).continuousOn (d1 t ht)).congr_ae
      (U.val_ae hL ht).symm (Filter.EventuallyEq.rfl)
    exact (((U.p_slice hL).1 t ht).weak hL).unique (Lp.memLp _) (continuousOn_interval_memLp (cx t).continuousOn) w
  have d2 (t) (_ : t ∈ Icc 0 T) (x) (hx : x ∈ Icc 0 L) :
      HasDerivWithinAt (X t) (XX t x) (Icc 0 L) x := by
    exact (sobolevProfile_spatial hL _ _ _ (J.second (A t)) (J.third (A t)) x hx).add
      ((neumannShape_jets L x).2.1.const_mul (g t)).hasDerivWithinAt
  have d3 (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ Icc 0 L) :
      HasDerivWithinAt (XX t) (XXX t x) (Icc 0 L) x := by
    have hs : J.D (A t) = U.ellipticRhs g t - J.P (A t) := by
      rw [eq_sub_iff_add_eq,add_comm,J.sum,← recover t ht]
      change V0 t+U.ellipticRhs g t-V0 t=U.ellipticRhs g t
      abel
    have hY : ⇑(primitiveCLM hL.le (U.p t)) =ᵐ[intervalMeasure L] U.val t := by
      rw [← ((dirichletSlice_iff hL.le _ _).mp ((U.p_slice hL).1 t ht)).1]
      exact U.val_ae hL ht
    have hprod : ⇑(spatialProductCLM hL.le (U.p t) (U.p t)) =ᵐ[intervalMeasure L]
        (fun x => U.val t x * X t x) := (primitiveProduct_ae hL.le _ _).trans (hY.mul (ex t ht))
    have es : ⇑(J.D (A t)) =ᵐ[intervalMeasure L] XXX t := by
      rw [hs]
      have er : ⇑(U.ellipticRhs g t) =ᵐ[intervalMeasure L] (fun x => -U.vel t x - U.val t x*X t x - g t*neumannSlope L x) :=
        (Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans (((Lp.coeFn_neg ..).trans (U.vel_ae hL ht).neg).sub hprod)).sub
          ((Lp.coeFn_smul ..).trans ((slopeState_ae L).const_smul (g t))))
      filter_upwards [Lp.coeFn_sub (U.ellipticRhs g t) (J.P (A t)),er,sobolevProfile_ae hL _ _ (J.second (A t))] with z he ha hp
      change J.P (A t) z = P t z at hp
      change (U.ellipticRhs g t - J.P (A t)) z = -U.vel t z-X t z-U.val t z*X t z
      rw [he]
      change U.ellipticRhs g t z - J.P (A t) z = _
      rw [ha,hp]
      dsimp only [X]
      ring
    have d := derivativeWithin_of_weak_continuous hL (cf _ _)
      (((ct t).neg.sub (cx t)).sub ((cv t).mul (cx t)))
      ((J.third (A t)).congr_ae (sobolevProfile_ae hL _ _ (J.third _)) es) x hx
    exact d.add_const _
  obtain ⟨b0,bL,bS⟩ := neumannShape_traces hL
  have boundary (t) (ht : t ∈ Icc 0 T) : U.val t 0 = 0 ∧ U.val t L = 0 ∧ X t L = g t := by
    obtain ⟨v0,vL,pL⟩ := J.traces (A t)
    change V t 0 = 0 at v0
    change V t L = 0 at vL
    change P t L = 0 at pL
    obtain ⟨e0,eL⟩ := And.intro (cy t ht (left_mem_Icc.mpr hL.le)) (cy t ht (right_mem_Icc.mpr hL.le))
    simp only [v0,vL,b0,bL,mul_zero,add_zero] at e0 eL
    exact ⟨e0,eL,by simp only [X,pL,bS,mul_one,zero_add]⟩
  let Y : Lift.CylinderSource L T := {
    y := U.val, yt := U.vel, y₁ := X, y₂ := XX, y₃ := XXX
    contY := U.val_cont, contT := U.vel_cont, contX := cX, contXX := cXX
    time := fun _ ht x _ => U.val_time hL ht x
    space := fun t ht x hx => ⟨d1 t ht x hx,d2 t ht x hx,d3 t ht x hx⟩
    left := fun t ht => (boundary t ht).1
    kdv := fun t _ x _ => by dsimp only [XXX]; ring }
  exact ⟨Y,fun _ ht => U.val_ae hL ht,ex,fun t ht => (boundary t ht).2⟩

end KdVFull.Linear
