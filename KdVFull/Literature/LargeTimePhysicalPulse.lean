module
public import KdVFull.Literature.LargeTimeFlatProfile
public import KdVFull.Literature.LargeTimeExactCriterion
public import KdV.Control.ManufacturedEnergy

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set KdV MeasureTheory
namespace KdVFull.Literature.LargeTime
variable {L T S : ℝ}

def translatedField (Y : Moment.ClassicalField L) (a c : ℝ) : Moment.ClassicalField L where
  val t x := c*Y.val (t-a) x
  dt t x := c*Y.dt (t-a) x
  dx t x := c*Y.dx (t-a) x
  dxx t x := c*Y.dxx (t-a) x
  dxxx t x := c*Y.dxxx (t-a) x
  time t x hx := by
    simpa only [Function.comp_apply,id_eq,mul_one] using
      ((Y.time (t-a) x hx).comp t ((hasDerivAt_id t).sub_const a)).const_mul c
  space t x hx := ⟨((Y.space (t-a) x hx).1).const_mul c,((Y.space (t-a) x hx).2.1).const_mul c,
    ((Y.space (t-a) x hx).2.2).const_mul c⟩
  cont := continuous_const.mul (Y.cont.comp (f:=fun p : ℝ × ℝ => (p.1-a,p.2))
    ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  contT := continuous_const.mul (Y.contT.comp (f:=fun p : ℝ × ℝ => (p.1-a,p.2))
    ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  contX t := continuous_const.mul (Y.contX (t-a))
  contXXX t := continuous_const.mul (Y.contXXX (t-a))

namespace CompactAiryJet
variable (J : CompactAiryJet L S)

def pulse (a : ℝ) := translatedField (J.Y 2) a 3

theorem pulse_contX (a : ℝ) : Continuous (Function.uncurry (J.pulse a).dx) :=
  continuous_const.mul ((J.jointX 2).comp (f:=fun p : ℝ × ℝ => (p.1-a,p.2))
    ((continuous_fst.sub continuous_const).prodMk continuous_snd))

def pulseControl (T a : ℝ) : IntervalL2 T :=
  let g := fun t => (J.pulse a).dx t L
  (segment_memLp (T:=T) 2 ((J.pulse_contX a).comp (f:=fun t : ℝ => (t,L))
    (continuous_id.prodMk continuous_const))).toLp g

theorem pulse_zero (a t : ℝ) (ht : t≤a ∨ a+S≤t) (x : ℝ) (hx : x∈uIcc 0 L) :
    (J.pulse a).val t x=0 := by
  change 3*(J.Y 2).val (t-a) x=0
  rw [J.quiet 2 (t-a) (by rcases ht with h|h; exact Or.inl (by linarith); exact Or.inr (by linarith)) x hx,mul_zero]

/-- The translated physical pulse represents exactly the true all-length
linear boundary response on any horizon, including the zero tails. -/
theorem pulse_rep (hL : 0<L) (hT : 0<T) (F : LinearNeumannResponse hL.le hT.le)
    {a : ℝ} (ha : 0≤a) :
    ∃ R : ClassicalNeumannRep hL.le hT.le (controlInput L (J.pulseControl T a))
      (firstOrder F (J.pulseControl T a)), R.Y=J.pulse a := by
  let Y := J.pulse a
  let u := J.pulseControl T a
  have bc (t : ℝ) (_ : t∈Icc 0 T) : Y.val t 0=0 ∧ Y.val t L=0 := by
    change 3*(J.Y 2).val (t-a) 0=0 ∧ 3*(J.Y 2).val (t-a) L=0
    simp [(J.boundary 2 (t-a)).1,(J.boundary 2 (t-a)).2]
  let Z := classicalEnergyState hL hT.le Y (J.pulse_contX a) bc
  let R : ClassicalNeumannRep hL.le hT.le (controlInput L u) Z := {
    Y := Y
    f := fun _ _ => 0
    contF := continuous_const
    contX := J.pulse_contX a
    pde := by
      intro t ht x hx
      change 3*(J.Y 2).dt (t-a) x+3*(J.Y 2).dx (t-a) x+3*(J.Y 2).dxxx (t-a) x=0
      rw [J.next 2 (t-a) x hx]
      linarith only [J.equation 2 (t-a) x hx]
    boundary := bc
    initial := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L),ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x z hx
      exact z.trans (J.pulse_zero a 0 (Or.inl ha) x (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hx)).symm
    control := (segment_memLp (T:=T) 2 ((J.pulse_contX a).comp (f:=fun t : ℝ => (t,L))
      (continuous_id.prodMk continuous_const))).coeFn_toLp
    source := by
      filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t z
      change ⇑((0:KdVForcing L T) t) =ᵐ[intervalMeasure L] (fun _ => 0)
      rw [z]
      exact Lp.coeFn_zero ℝ 2 (intervalMeasure L)
    value := fun t => fieldState_ae hL.le Y.val Y.cont t
    gradient := by
      filter_upwards [classicalEnergyPair_grad hL.le hT.le Y (J.pulse_contX a)] with t eq
      change Z.val.2 t=fieldState hL.le Y.dx (J.pulse_contX a) t at eq
      rw [eq]
      exact fieldState_ae hL.le Y.dx (J.pulse_contX a) t }
  have rel := (F.represents (0,u) 0 Z).mpr (R.weak (hL':=hL) (hT':=hT))
  have eq : Z=firstOrder F u := by simpa only [map_zero,add_zero,firstOrder] using rel
  have transfer {A D : EnergyBanach hL.le hT.le} (e : A=D)
      (r : ClassicalNeumannRep hL.le hT.le (controlInput L u) A) :
      (e ▸ r : ClassicalNeumannRep hL.le hT.le (controlInput L u) D).Y=r.Y := by
    subst D
    rfl
  exact ⟨eq ▸ R,transfer eq R⟩

theorem pulse_curve_zero (hL : 0<L) (hT : 0<T) {a t : ℝ} (ha : 0≤a)
    (ht : t∈Icc 0 T) (out : t≤a ∨ a+S≤t) :
    energyCurve (boundaryResponse hL hT (J.pulseControl T a)) t=0 := by
  obtain ⟨R,e⟩ := J.pulse_rep hL hT (Spectrum.observationResponse hL hT) ha
  apply Lp.ext
  have hv := R.value ⟨t,ht⟩
  rw [e] at hv
  unfold energyCurve flattenProfile
  rw [projIcc_of_mem hT.le ht]
  filter_upwards [hv,Lp.coeFn_zero ℝ 2 (intervalMeasure L),ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x eq zz hx
  exact eq.trans ((J.pulse_zero a t out x (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hx)).trans zz.symm)

theorem pulse_returns (hL : 0<L) (hT : 0<T) {a : ℝ} (ha : 0≤a) (endT : a+S≤T) :
    terminalEnergy hL hT (boundaryResponse hL hT (J.pulseControl T a))=0 := by
  have z := J.pulse_curve_zero hL hT ha (right_mem_Icc.mpr hT.le) (Or.inr endT)
  unfold energyCurve flattenProfile at z
  rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)] at z
  exact z

end CompactAiryJet
end KdVFull.Literature.LargeTime
