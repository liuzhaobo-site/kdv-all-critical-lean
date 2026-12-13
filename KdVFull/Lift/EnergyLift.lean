module
public import KdVFull.Lift.ClassicalPair
public import KdVFull.Lift.TerminalBound
public import KdVFull.Lift.UniformVariation

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral KdV.Estimates KdV

private noncomputable def valueCoefficient (L : ℝ) :=
  66/L*coefficientL1 L+8*L*Real.sqrt L

private noncomputable def gradientCoefficient (L : ℝ) :=
  (16/L^2+132/L)*coefficientL1 L+4*Real.sqrt L

private theorem small_radius (J S M : ℝ) (j : 0 ≤ J) (s : 0 ≤ S) (m : 0 ≤ M) :
    ∃ r > 0, ∀ e, 0 ≤ e → e ≤ r → e ≤ 1 ∧ J*e ≤ 1 ∧ S*e ≤ 1/2 ∧ M*e ≤ 1/4 := by
  let D := 1+J+2*S+4*M
  have dp : 0 < D := by dsimp [D]; linarith
  refine ⟨D⁻¹,inv_pos.mpr dp,?_⟩
  intro e he hr
  have ed : e*D ≤ 1 := by simpa using (le_div_iff₀ dp).mp (by simpa using hr : e ≤ 1/D)
  dsimp [D] at ed
  have je := mul_nonneg j he
  have se := mul_nonneg s he
  have me := mul_nonneg m he
  constructor
  · nlinarith only [ed,je,se,me]
  constructor
  · nlinarith only [ed,he,se,me]
  constructor <;> nlinarith only [ed,he,je,se,me]

/-- Quantitative estimates and strict positivity of a classical Lax pair
on the energy ball. The two required sizes are supₜ ‖a(t)‖₂ and ∫‖aₓ(t)‖₂.
The latter is bounded by the usual energy norm for T≤1. -/
theorem energy_lift_bounds {L : ℝ} (hL : 0 < L) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {T e : ℝ}, 0 < T → T ≤ 1 → 0 ≤ e → e ≤ r →
    ∀ (a ax : ℝ → ℝ → ℝ) (F : Moment.ClassicalField L),
      Continuous (Function.uncurry a) → Continuous (Function.uncurry ax) →
      (∀ t ∈ Icc 0 T, spatialL2 L (a t) ≤ e) →
      ((∫ t in 0..T, spatialL2 L (ax t)) ≤ e) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, F.dxx t x = -a t x*F.val t x ∧
        F.dt t x = ax t x*F.val t x-(1+2*a t x)*F.dx t x) →
      F.val T 0 = 1 → F.dx T 0 = 0 →
      (∀ t ∈ Icc 0 T, (∀ x ∈ Icc 0 L, 1/2 < F.val t x) ∧
        spatialH2 L (fun x => F.val t x-1) (F.dx t) (F.dxx t) ≤ C*e) ∧
      spatialH2 L (fun x => F.val T x-1) (F.dx T) (F.dxx T) ≤
        (2*L^2+2*L+2)*spatialL2 L (a T) := by
  let J := Real.sqrt L
  let G := coefficientL1 L
  let M := valueCoefficient L
  let V := gradientCoefficient L
  have jp : 0 ≤ J := Real.sqrt_nonneg _
  have gp : 0 ≤ G := by dsimp [G,coefficientL1]; positivity
  have mp : 0 ≤ M := by change 0 ≤ 66/L*G+8*L*J; positivity
  have vp : 0 ≤ V := by change 0 ≤ (16/L^2+132/L)*G+4*J; positivity
  obtain ⟨r,rpos,rad⟩ := small_radius J (4*L*J) M jp (by positivity) mp
  refine ⟨r,J*(M+V)+2,rpos,by positivity,?_⟩
  intro T e hT short he hr a ax F ca cx sizeA sizeX pair f₀ v₀
  obtain ⟨e1,je,se,me⟩ := rad e he hr
  let g := fun t x => F.val t x-1
  let A := fun t => spatialL1 L (a t)
  let X := fun t => spatialL1 L (ax t)
  have cg : Continuous (Function.uncurry g) := F.cont.sub continuous_const
  have Ac (s : ℝ) : Continuous (a s) := ca.comp (continuous_const.prodMk continuous_id)
  have Xc (s : ℝ) : Continuous (ax s) := cx.comp (continuous_const.prodMk continuous_id)
  have cA : Continuous A := continuous_parametric_intervalIntegral_of_continuous' ca.abs 0 L
  have cX : Continuous X := continuous_parametric_intervalIntegral_of_continuous' cx.abs 0 L
  have Ap (s : ℝ) : 0 ≤ A s := integral_nonneg_of_forall hL.le (fun x => abs_nonneg (a s x))
  have Xp (s : ℝ) : 0 ≤ X s := integral_nonneg_of_forall hL.le (fun x => abs_nonneg (ax s x))
  have Amax (s : ℝ) (hs : s ∈ Icc 0 T) : A s ≤ J*e :=
    (integral_abs_bound hL.le (Ac s).continuousOn).trans (mul_le_mul_of_nonneg_left (sizeA s hs) jp)
  have A1 (s : ℝ) (hs : s ∈ Icc 0 T) : 4*L*A s ≤ 1/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (Amax s hs) (show 0 ≤ 4*L by positivity),se]
  have Xsum : (∫ s in 0..T, X s) ≤ J*e := by
    have cp : Continuous (Function.uncurry (fun s x => (ax s x)^2)) := cx.pow 2
    have cL : Continuous (fun s => spatialL2 L (ax s)) :=
      Real.continuous_sqrt.comp (continuous_parametric_intervalIntegral_of_continuous' cp 0 L)
    have h := integral_mono_on (μ := volume) (f := X) (g := fun s => J*spatialL2 L (ax s))
      hT.le (cX.intervalIntegrable _ _) ((continuous_const.mul cL).intervalIntegrable _ _)
      (fun s _ => integral_abs_bound hL.le (Xc s).continuousOn)
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left sizeX jp)
  have dg (s x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt (g s) (F.dx s x) x :=
    ((F.space s x (uIcc_of_le hL.le ▸ hx)).1).sub_const 1
  have dv (s x : ℝ) (hx : x ∈ Icc 0 L) := (F.space s x (uIcc_of_le hL.le ▸ hx)).2.1
  have w (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      F.dxx s x = -a s x*(1+g s x) := by simpa [g] using (pair s hs x hx).1
  have u (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      F.dt s x = ax s x*(1+g s x)-(1+2*a s x)*F.dx s x := by simpa [g] using (pair s hs x hx).2
  have Tmem : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have terminal := terminal_H2 hL (Ac T).continuousOn (dg T) (dv T) (w T Tmem)
    (show g T 0 = 0 by simp [g,f₀]) v₀ (by
      have h := mul_le_mul_of_nonneg_left (sizeA T Tmem) (mul_nonneg hL.le jp)
      change L*J*spatialL2 L (a T) ≤ 1/2
      nlinarith only [h,se,mul_nonneg (mul_nonneg hL.le jp) he])
  refine ⟨?_,terminal⟩
  have vbound (s : ℝ) (hs : s ∈ Icc 0 T) := velocity_L1 hL (Ac s).continuousOn (Xc s).continuousOn
    (dg s) (dv s) (w s hs) (u s hs) ((Amax s hs).trans je) (A1 s hs)
  have cgs (s : ℝ) : Continuous (g s) := cg.comp (continuous_const.prodMk continuous_id)
  have vlT : spatialL1 L (g T) ≤ J*(2*L^2+2*L+2)*e := by
    have h := (valueL2_le_H2 L (g T) (F.dx T) (F.dxx T)).trans terminal
    have h' := h.trans (mul_le_mul_of_nonneg_left (sizeA T Tmem) (by positivity))
    have z := (integral_abs_bound hL.le (cgs T).continuousOn).trans (mul_le_mul_of_nonneg_left h' jp)
    simpa [spatialL1,J,mul_assoc] using z
  intro t ht
  have gb : spatialL1 L (g t) ≤ G*e := uniform_L1 hL hT short he e1 cg F.contT
    (fun s _ x hx => (F.time s x (uIcc_of_le hL.le ▸ hx)).sub_const 1)
    cA cX (fun s _ => Ap s) (fun s _ => Xp s) Amax Xsum vlT vbound ht
  have values (x : ℝ) (hx : x ∈ Icc 0 L) : |g t x| ≤ M*e ∧ |F.dx t x| ≤ V*e := by
    obtain ⟨mg,mv⟩ := unanchored_bounds hL (Ac t).continuousOn (dg t) (dv t) (w t ht)
      ((Amax t ht).trans je) (A1 t ht) hx
    change |g t x| ≤ 66/L*spatialL1 L (g t)+8*L*A t at mg
    change |F.dx t x| ≤ (16/L^2+132/L)*spatialL1 L (g t)+4*A t at mv
    change _ ≤ (66/L*G+8*L*J)*e ∧ _ ≤ ((16/L^2+132/L)*G+4*J)*e
    constructor
    · nlinarith only [mg,mul_le_mul_of_nonneg_left gb (show 0 ≤ 66/L by positivity),
        mul_le_mul_of_nonneg_left (Amax t ht) (show 0 ≤ 8*L by positivity)]
    · nlinarith only [mv,mul_le_mul_of_nonneg_left gb (show 0 ≤ 16/L^2+132/L by positivity),
        mul_le_mul_of_nonneg_left (Amax t ht) (show (0:ℝ) ≤ 4 by norm_num)]
  constructor
  · intro x hx
    have q := (abs_le.mp (values x hx).1).1
    dsimp only [g] at q
    linarith only [q,me]
  · have h := H2_of_pointwise hL (Ac t).continuousOn (cgs t).continuousOn (F.contX t).continuousOn
      (fun x hx => (values x hx).1) (fun x hx => (values x hx).2) (by linarith only [me]) (w t ht)
    change _ ≤ (J*(M+V)+2)*e
    change spatialH2 L (g t) (F.dx t) (F.dxx t) ≤ J*(M*e+V*e)+2*spatialL2 L (a t) at h
    linarith only [h,sizeA t ht]

end KdVFull.Lift
