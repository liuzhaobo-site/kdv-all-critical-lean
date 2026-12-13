module
public import KdVFull.Literature.LargeTimeMultiplier

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdVFull.Rotating KdV.Estimates
namespace KdVFull.Literature.LargeTime

def linearMomentCost (L : ℝ) := 18/L+16*(L*sqrt L)^2

/-- The primitive's adverse bulk term is absorbed on a sufficiently short window.
No smallness constraint is imposed on the linear trajectory. -/
theorem quadratic_bulk_lower {L κ kp : ℝ} (hL : 0<L) (hk : 0≤κ) (hkp : 1/2≤kp)
    (small : linearMomentCost L*κ ≤ 1/4) (h : ℝ → ℝ) (ch : Continuous h) :
    let P := fun x => ∫ y in L..x, h y
    (spatialL2 L h)^2 / 4 ≤ (∫ x in 0..L, kp*(h x)^2) +
      2*(∫ x in 0..L, (kp*cubic L x+κ*(cubicDx L x+cubicDxxx L x))*(P x)^2 -
        3*(κ*cubicDx L x)*(h x)^2+2*(κ*cubic L x)*P x*h L) +
      κ*((h L)^2+(h 0)^2) := by
  let P := fun x => ∫ y in L..x, h y
  let r := spatialL2 L h
  have hr : 0≤r := sqrt_nonneg _
  have cp : Continuous P := intervalIntegral.continuous_primitive (f:=h) (a:=L) ch.intervalIntegrable
  let b := fun x => (kp*cubic L x+κ*(cubicDx L x+cubicDxxx L x))*(P x)^2 -
    3*(κ*cubicDx L x)*(h x)^2+2*(κ*cubic L x)*P x*h L
  have cb : Continuous b := by unfold b cubic cubicDx cubicDxxx; fun_prop
  have pr (x : ℝ) (hx : x∈Icc 0 L) : |P x|≤sqrt L*r := by
    dsimp only [P]; rw [intervalIntegral.integral_symm,abs_neg]
    exact ((intervalIntegral.abs_integral_le_integral_abs hx.2).trans
      (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl (ae_of_all _ (fun y => abs_nonneg _))
        (ch.abs.intervalIntegrable ..))).trans (integral_abs_bound hL.le ch.continuousOn)
  have lower (x : ℝ) (hx : x∈Icc 0 L) : -(3*κ*(3/L))*(h x)^2-2*κ*sqrt L*r*|h L| ≤ b x := by
    obtain ⟨w0,w1,dx,_⟩ := cubic_bounds hL hx
    have wx : cubicDx L x ≤ 3/L := (le_abs_self _).trans dx
    have ndx : 0≤cubicDx L x+cubicDxxx L x := by dsimp [cubicDx,cubicDxxx]; positivity
    have lead : 0 ≤ (kp*cubic L x+κ*(cubicDx L x+cubicDxxx L x))*(P x)^2 :=
      mul_nonneg (add_nonneg (mul_nonneg (by linarith) w0) (mul_nonneg hk ndx)) (sq_nonneg _)
    have absx : |2*(κ*cubic L x)*P x*h L| ≤ 2*(κ*1)*(sqrt L*r)*|h L| := by
      simp only [abs_mul,abs_of_nonneg hk,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      gcongr
      exact pr x hx
    dsimp only [b]
    nlinarith only [lead,absx,neg_le_abs (2*(κ*cubic L x)*P x*h L),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wx hk) (sq_nonneg (h x))]
  have int := intervalIntegral.integral_mono_on (μ := volume) hL.le
    ((((continuous_const.mul (ch.pow 2)).sub continuous_const).intervalIntegrable 0 L)) (cb.intervalIntegrable 0 L) lower
  change (∫ x in 0..L, -(3*κ*(3/L))*(h x)^2-2*κ*sqrt L*r*|h L|) ≤ _ at int
  rw [intervalIntegral.integral_sub (f:= fun x => -(3*κ*(3/L))*(h x)^2)
    (g := fun _ => 2*κ*sqrt L*r*|h L|) ((continuous_const.mul (ch.pow 2)).intervalIntegrable 0 L)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,←spatialL2_sq hL.le] at int
  have young := @right_source_absorption κ (L*sqrt L) r (h L) hk
  have er : (spatialL2 L h)^2=r^2 := rfl
  change r^2/4 ≤ _ + 2*(∫ x in 0..L, b x) + _
  rw [intervalIntegral.integral_const_mul,← spatialL2_sq hL.le,er]
  unfold linearMomentCost at small
  rw [er] at int
  simp only [div_eq_mul_inv] at int small
  nlinarith only [int,young,mul_nonneg hk (sq_nonneg (h L)),mul_nonneg hk (sq_nonneg (h 0)),
    mul_le_mul_of_nonneg_right small (sq_nonneg r),mul_le_mul_of_nonneg_right hkp (sq_nonneg r)]

end KdVFull.Literature.LargeTime
