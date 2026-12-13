module
public import KdVFull.Spectrum.MissingCoordinates

@[expose] public section
noncomputable section
open KdV KdV.Spectrum Real MeasureTheory
open KdVFull.Literature.LargeTime
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/-- The two real initial modes give the actual adjoint wave at every time and phase. -/
theorem rotatingWave_phase_state {L k l} (hL : 0<L) (F : FrequencyData L k l) (d t : ℝ) :
    (rotatingWave F d).state hL.le t =
      cos (d-F.p*t) • modeState hL F 0 + sin (d-F.p*t) • modeState hL F (π/2) := by
  let a := cos (d-F.p*t)
  let b := sin (d-F.p*t)
  apply Lp.ext
  filter_upwards [fieldState_ae hL.le _ (rotatingWave F d).smooth.continuous t,
    Lp.coeFn_add (a • modeState hL F 0) (b • modeState hL F (π/2)),
    Lp.coeFn_smul a (modeState hL F 0),Lp.coeFn_smul b (modeState hL F (π/2)),
    modeState_ae hL F 0, modeState_ae hL F (π/2)] with x hw hsum h₁ h₂ u v
  change _ = (a • modeState hL F 0 + b • modeState hL F (π/2)) x
  rw [hsum]
  change _ = (a • modeState hL F 0) x + (b • modeState hL F (π/2)) x
  change ((rotatingWave F d).state hL.le t) x = _ at hw
  rw [h₁,h₂,hw]
  change modeJet 0 _ _ _ _ d t x = a * (modeState hL F 0) x + b * (modeState hL F (π/2)) x
  rw [u,v]
  simp only [modeJet,mix,jet,Nat.cast_zero,pow_zero,mul_zero,sub_zero,zero_mul,add_zero,one_mul,
    a,b,show ∀ r : ℝ, r*x-F.p*t+d = r*x+(d-F.p*t) by intro r; ring,cos_add,cos_pi_div_two,sin_pi_div_two]
  ring

theorem missingCoordinates_rotating_phase {k l : ℕ} (hk : 0<k) (i : StrictPair (form k l))
    (y : IntervalL2 (length k l)) (d t : ℝ) :
    ⟪(rotatingWave (strictData i) d).state (length_pos hk).le t,y⟫ =
      (Complex.exp (-(((d-(strictData i).p*t):ℝ):ℂ)*Complex.I)*missingCoordinates hk y i).re := by
  rw [rotatingWave_phase_state (length_pos hk),inner_add_left,real_inner_smul_left,real_inner_smul_left,
    missingCoordinates_apply]
  simp only [Complex.mul_re,Complex.exp_re,Complex.exp_im,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.mul_im]
  generalize d-(strictData i).p*t = θ
  simp

end KdVFull.Spectrum
