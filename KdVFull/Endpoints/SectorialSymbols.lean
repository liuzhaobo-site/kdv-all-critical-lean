module
public import KdVFull.Endpoints.LogContour

@[expose] public section
noncomputable section
open Set Complex MeasureTheory
namespace KdVFull.Endpoints

/-- An admissible contour outside the right half-plane. -/
def dunfordAngle : ℝ := 2*Real.pi/3

theorem dunfordAngle_pos : 0<dunfordAngle := by unfold dunfordAngle; positivity
theorem dunfordAngle_lt_pi : dunfordAngle<Real.pi := by unfold dunfordAngle; linarith [Real.pi_pos]
theorem cos_dunfordAngle : Real.cos dunfordAngle = -(1/2:ℝ) := by
  rw [show dunfordAngle=Real.pi-Real.pi/3 by unfold dunfordAngle; ring,Real.cos_pi_sub,Real.cos_pi_div_three]

theorem cos_central {t : ℝ} (ht : |t|≤dunfordAngle) : -(1/2:ℝ)≤Real.cos t := by
  rw [←cos_dunfordAngle,←Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) dunfordAngle_lt_pi.le ht

theorem cos_outer {t : ℝ} (ht : dunfordAngle≤|t|) (ht' : |t|≤Real.pi) : Real.cos t≤ -(1/2:ℝ) := by
  rw [←cos_dunfordAngle,←Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi dunfordAngle_pos.le ht' ht

theorem norm_exp_log_power (α : ℝ) (w : ℂ) : ‖Complex.exp ((α:ℂ)*w)‖=Real.exp (α*w.re) := by
  simp [Complex.norm_exp,Complex.mul_re]

theorem envelope_of_two_bounds {M C α x : ℝ} (near : M≤Real.exp (α*x)*C)
    (far : M≤Real.exp (α*x)*(C/Real.exp x)) : M≤stripEnvelope α C x := by
  unfold stripEnvelope
  split_ifs
  · simpa [mul_comm] using near
  · convert far using 1
    rw [show (α-1)*x=α*x-x by ring,Real.exp_sub]
    ring

theorem integrable_logRay_of_bound {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} {α C : ℝ} (ha : α∈Ioo 0 1) (hF : Continuous F)
    (bound : ∀ x, ‖F x‖≤stripEnvelope α C x) : Integrable F :=
  (stripEnvelope_properties ha C).1.mono' hF.aestronglyMeasurable (ae_of_all _ bound)

/-- The rational remainders introduced by moving the regularizer
across the Dunford resolvent are holomorphic inside the original sector. -/
def rationalCorrection (α : ℝ) (j : ℕ) (w : ℂ) :=
  Complex.exp ((α:ℂ)*w)*(Complex.exp w/(1+Complex.exp w))^j/(1+Complex.exp w)

private theorem denominator {w : ℂ} (hθ : |w.im|≤dunfordAngle) :
    (1+Real.exp w.re)/2 ≤ ‖1+Complex.exp w‖ := by
  have h := cos_central hθ
  have sq := Complex.normSq_add 1 (Complex.exp w)
  rw [Complex.normSq_eq_norm_sq (1+Complex.exp w),Complex.normSq_eq_norm_sq (Complex.exp w),
    Complex.norm_exp] at sq
  simp only [Complex.normSq_one,one_mul,Complex.conj_re,Complex.exp_re] at sq
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith only [sq,mul_nonneg (Real.exp_pos w.re).le (sub_nonneg.mpr h),sq_nonneg (Real.exp w.re-1)]

private theorem denominator_ne {w : ℂ} (hθ : |w.im|≤dunfordAngle) : 1+Complex.exp w≠0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(1+Real.exp w.re)/2) (denominator hθ))

private theorem correction_diff (α : ℝ) (j : ℕ) (w : ℂ) (h : |w.im|≤dunfordAngle) :
    DifferentiableAt ℂ (rationalCorrection α j) w := by
  unfold rationalCorrection
  fun_prop (disch := exact denominator_ne h)

private theorem correction_bound (α : ℝ) (j : ℕ) (x θ : ℝ) (hθ : |θ|≤dunfordAngle) :
    ‖rationalCorrection α j ((x:ℂ)+(θ:ℂ)*I)‖ ≤ stripEnvelope α (2^j*2) x := by
  let w : ℂ := (x:ℂ)+(θ:ℂ)*I
  have re : w.re=x := by simp [w]
  have im : w.im=θ := by simp [w]
  have h := denominator (w:=w) (im ▸ hθ)
  rw [re] at h
  have ed := Real.exp_pos x
  have N : 0< ‖1+Complex.exp w‖ := by linarith
  have q : ‖Complex.exp w/(1+Complex.exp w)‖ ≤ 2 := by
    rw [norm_div,Complex.norm_exp,re,div_le_iff₀ N]
    linarith
  have p := pow_le_pow_left₀ (norm_nonneg _) q j
  have div₁ : 1/‖1+Complex.exp w‖≤2 := (div_le_iff₀ N).mpr (by linarith)
  have div₂ : 1/‖1+Complex.exp w‖≤2/Real.exp x := (div_le_div_iff₀ N ed).mpr (by linarith)
  change ‖rationalCorrection α j w‖≤_
  rw [one_div] at div₁ div₂
  rw [rationalCorrection,norm_div,norm_mul,norm_pow,norm_exp_log_power,re,div_eq_mul_inv]
  apply envelope_of_two_bounds
  · calc
      _ ≤ Real.exp (α*x)*2^j*2 := mul_le_mul (mul_le_mul_of_nonneg_left p (Real.exp_pos _).le) div₁
        (inv_nonneg.mpr N.le) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ Real.exp (α*x)*2^j*(2/Real.exp x) := mul_le_mul (mul_le_mul_of_nonneg_left p (Real.exp_pos _).le) div₂
        (inv_nonneg.mpr N.le) (by positivity)
      _ = _ := by ring

theorem rationalCorrection_integrable {α : ℝ} (ha : α∈Ioo 0 1) (j : ℕ) {θ : ℝ} (hθ : |θ|≤dunfordAngle) :
    Integrable (fun x : ℝ => rationalCorrection α j ((x:ℂ)+(θ:ℂ)*I)) :=
  integrable_logRay_of_bound ha (continuous_iff_continuousAt.mpr (fun x =>
    (correction_diff α j _ (by simpa using hθ)).continuousAt.comp
      ((Complex.continuous_ofReal.add continuous_const).continuousAt (x:=x)))) (fun x => correction_bound α j x θ hθ)

/-- The two Dunford rays give opposite contributions for every scalar
rational correction. The deformation runs through the positive sector. -/
theorem rationalCorrection_rays {α : ℝ} (ha : α∈Ioo 0 1) (j : ℕ) :
    (∫ x : ℝ, rationalCorrection α j ((x:ℂ)+((-dunfordAngle:ℝ):ℂ)*I)) =
    ∫ x : ℝ, rationalCorrection α j ((x:ℂ)+(dunfordAngle:ℂ)*I) := by
  have θ {t : ℝ} (ht : t∈uIcc (-dunfordAngle) dunfordAngle) : |t|≤dunfordAngle := by
    rw [uIcc_of_le (by linarith [dunfordAngle_pos])] at ht
    exact abs_le.mpr ht
  obtain ⟨h,h₁,h₂⟩ := stripEnvelope_properties ha (2^j*2)
  exact logarithmicRay_deformation _ _ _ (fun z hz => correction_diff α j z (θ hz)) _ h h₁ h₂
    (fun x t ht => correction_bound α j x t (θ ht))

end KdVFull.Endpoints
