module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped Interval

@[expose] public section

namespace KdVFull.Static

/-- Two-time Green subtraction for Dirichlet eigenprofiles with absolutely
continuous representatives of each profile and its first weak derivative.
This avoids differentiating either eigenfunction in the time variable. -/
theorem twoTimeGreen {L ls lt : ℝ} {as_ at_ u ux v vx : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 L) (hu' : AbsolutelyContinuousOnInterval ux 0 L)
    (hv : AbsolutelyContinuousOnInterval v 0 L) (hv' : AbsolutelyContinuousOnInterval vx 0 L)
    (h0 : u 0 = 0 ∧ v 0 = 0) (hL : u L = 0 ∧ v L = 0)
    (heq : ∀ᵐ x, x ∈ Ι 0 L → deriv u x = ux x ∧ deriv v x = vx x ∧
      deriv ux x = -(as_ x+ls)*u x ∧ deriv vx x = -(at_ x+lt)*v x)
    (hpot : IntervalIntegrable (fun x => (at_ x-as_ x)*(u x*v x)) volume 0 L) :
    (lt-ls) * (∫ x in 0..L, u x * v x) = -(∫ x in 0..L, (at_ x-as_ x)*(u x*v x)) := by
  let W := fun x => u x * vx x - ux x * v x
  have hW : AbsolutelyContinuousOnInterval W 0 L := (hu.fun_mul hv').sub (hu'.fun_mul hv)
  have hp := hW.integral_deriv_eq_sub
  have hcalc : (∫ x in 0..L, deriv W x) =
      ∫ x in 0..L, (-((at_ x-as_ x)*(u x*v x)) - (lt-ls)*(u x*v x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hu.ae_differentiableAt, hu'.ae_differentiableAt,
      hv.ae_differentiableAt, hv'.ae_differentiableAt, heq] with x du du' dv dv' he hx
    have hxc := uIoc_subset_uIcc hx
    have hd := (((du hxc).hasDerivAt.mul (dv' hxc).hasDerivAt).sub
      ((du' hxc).hasDerivAt.mul (dv hxc).hasDerivAt)).deriv
    change deriv W x = _ at hd
    obtain ⟨h1,h2,h3,h4⟩ := he hx
    rw [hd,h1,h2,h3,h4]
    ring
  have huv : IntervalIntegrable (fun x => u x*v x) volume 0 L :=
    (hu.continuousOn.mul hv.continuousOn).intervalIntegrable
  have hneg : IntervalIntegrable (fun x => -((at_ x-as_ x)*(u x*v x))) volume 0 L := hpot.neg
  rw [intervalIntegral.integral_sub hneg (huv.const_mul (lt-ls)),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hcalc
  simp [W,h0.1,h0.2,hL.1,hL.2] at hp
  linarith

end KdVFull.Static
