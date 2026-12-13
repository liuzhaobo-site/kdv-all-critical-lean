module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

open Set MeasureTheory

@[expose] public section

namespace KdVFull.Static

/-- Integrated forced spectral balance. Its right-hand side vanishes for
loops whose two endpoint eigenvalues both equal 1/4. -/
theorem forcedBalanceIntegral {T : ℝ} (hT : 0 ≤ T) {eigen B source : ℝ → ℝ}
    (heigen : ContinuousOn eigen (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hsource : ContinuousOn source (Icc 0 T))
    (hbalance : ∀ t ∈ Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t + source t) t) :
    (∫ t in 0..T, Real.exp (-(4 * ∫ x in 0..t, B x)) * source t) =
      (eigen T - 1 / 4) * Real.exp (-(4 * ∫ x in 0..T, B x)) - (eigen 0 - 1 / 4) := by
  let H : ℝ → ℝ := fun t => ∫ x in 0..t, B x
  have hc : ContinuousOn H (Icc 0 T) := by
    simpa [H, uIcc_of_le hT] using (intervalIntegral.continuousOn_primitive_interval
      (a := 0) (b := T) (μ := volume)
      (show IntegrableOn B (uIcc 0 T) volume by
        rw [uIcc_of_le hT]
        exact hB.integrableOn_Icc))
  have hH (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt H (B x) x := by
    have hi : IntervalIntegrable B volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact hB.mono (Icc_subset_Icc le_rfl hx.2.le)
    have ho := hB.mono (Ioo_subset_Icc_self : Ioo 0 T ⊆ _)
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ho.stronglyMeasurableAtFilter isOpen_Ioo x hx) (ho.continuousAt (isOpen_Ioo.mem_nhds hx))
  let F := fun t => (eigen t - 1/4) * Real.exp (-(4 * H t))
  have hF : ContinuousOn F (Icc 0 T) :=
    (heigen.sub continuousOn_const).mul ((continuousOn_const.mul hc).neg.rexp)
  have hF' (x : ℝ) (hx : x ∈ Ioo 0 T) :
      HasDerivAt F (Real.exp (-(4*H x)) * source x) x := by
    convert ((hbalance x hx).sub_const (1 / 4)).mul
      (((hH x hx).const_mul 4).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hi : ContinuousOn (fun x => Real.exp (-(4*H x)) * source x) (Icc 0 T) :=
    ((continuousOn_const.mul hc).neg.rexp).mul hsource
  simpa [F,H] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF hF'
    (hi.intervalIntegrable_of_Icc hT)

/-- Propagation of the gap at 1/4 on a closed time interval from the unforced scalar
balance with coefficient `B`. Only continuity at the two endpoints is used. -/
theorem propagateGap {T : ℝ} (hT : 0 ≤ T) {eigen B : ℝ → ℝ}
    (heigen : ContinuousOn eigen (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hbalance : ∀ t ∈ Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t) :
    eigen T - 1 / 4 = (eigen 0 - 1 / 4) * Real.exp (4 * ∫ t in 0..T, B t) := by
  let H : ℝ → ℝ := fun t => ∫ x in 0..t, B x
  have eq := forcedBalanceIntegral hT heigen hB (source := fun _ => 0) continuousOn_const
    (by simpa using hbalance)
  have heq : (eigen T - 1/4) * Real.exp (-(4 * H T)) = eigen 0 - 1/4 := by
    simpa [H,sub_eq_zero] using eq.symm
  calc eigen T - 1/4 = ((eigen T - 1/4) * Real.exp (-(4 * H T))) *
          Real.exp (4 * H T) := by rw [mul_assoc, ← Real.exp_add]; simp
       _ = _ := by rw [heq]

/-- The threshold is reached at one endpoint exactly when reached at the other. -/
theorem thresholdIff {T : ℝ} (hT : 0 ≤ T) {eigen B : ℝ → ℝ}
    (heigen : ContinuousOn eigen (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t) :
    eigen T = 1 / 4 ↔ eigen 0 = 1 / 4 := by
  simp only [← sub_eq_zero (a := eigen T) (b := 1/4), propagateGap hT heigen hB hd,
    mul_eq_zero, Real.exp_ne_zero, or_false, sub_eq_zero]

/-- If `|B| ≤ K`, the terminal absolute gap decays by at most exp(-4KT). -/
theorem terminalGapLower {T K : ℝ} (hT : 0 ≤ T) {eigen B : ℝ → ℝ}
    (heigen : ContinuousOn eigen (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t)
    (bound : ∀ t ∈ Icc 0 T, -K ≤ B t) :
    |eigen 0 - 1/4| * Real.exp (-4*K*T) ≤ |eigen T - 1/4| := by
  have hi : IntervalIntegrable B volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hT] using hB
  have lo := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_const : IntervalIntegrable (fun _ => -K) volume 0 T) hi bound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at lo
  rw [propagateGap hT heigen hB hd, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)

/-- Assembly of the quantitative endpoint estimate from the initial min--max
shift, the uniform flux coefficient bound and the terminal spectral Lipschitz
bound. The analytic estimates remain explicit inputs. -/
theorem terminalStateNormFromSpectralEstimates
    {T M Cflux Clip c ρ yNorm : ℝ} {eigen B : ℝ → ℝ} (hT : 0 ≤ T) (hClip : 0 < Clip)
    (heigen : ContinuousOn eigen (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1)*B t) t)
    (hflux : ∀ t ∈ Icc 0 T, -(Cflux*M) ≤ B t)
    (hinit : eigen 0 ≤ 1/4-c*ρ) (hfinal : |eigen T - 1/4| ≤ Clip*yNorm) :
    (c/Clip)*ρ*Real.exp (-(4*Cflux)*M*T) ≤ yNorm := by
  have hb := terminalGapLower hT heigen hB hd hflux
  have hi : c*ρ ≤ |eigen 0 - 1/4| := by linarith [neg_le_abs (eigen 0-1/4)]
  have he := mul_le_mul_of_nonneg_right hi (Real.exp_pos (-4*(Cflux*M)*T)).le
  have hbound := he.trans (hb.trans hfinal)
  have hdiv : (c*ρ*Real.exp (-4*(Cflux*M)*T))/Clip ≤ yNorm :=
    (div_le_iff₀ hClip).mpr (by simpa [mul_comm Clip] using hbound)
  convert hdiv using 1
  ring_nf

end KdVFull.Static
