module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped Interval

@[expose] public section

namespace KdVFull.Static

/-- Spatial reduction in the forced balance. Absolutely continuous traces suffice
for the last integration by parts, so the third derivative of the squared
eigenfunction need only satisfy its equation almost everywhere. -/
theorem integratedSpectralFlux {L eig : ℝ} {a w wxxx G : ℝ → ℝ}
    (ha : AbsolutelyContinuousOnInterval a 0 L)
    (hw : AbsolutelyContinuousOnInterval w 0 L)
    (h0 : a 0 = 0) (hL : a L = 0)
    (hthird : ∀ᵐ x, x ∈ Ι 0 L →
      wxxx x = -4*(a x + eig)*deriv w x - 2*deriv a x*w x)
    (hG : IntervalIntegrable (fun x => G x * deriv w x) volume 0 L)
    (haW : IntervalIntegrable (fun x => a x * deriv w x) volume 0 L) :
    (∫ x in 0..L, (G x * deriv w x - a x*(deriv w x + wxxx x) - 3*a x^2*deriv w x)) =
      (4*eig-1) * (∫ x in 0..L, a x * deriv w x) + ∫ x in 0..L, G x * deriv w x := by
  let P := fun x => a x * a x * w x
  have hP : AbsolutelyContinuousOnInterval P 0 L := (ha.fun_mul ha).fun_mul hw
  calc _ = ∫ x in 0..L, ((4*eig-1) * (a x * deriv w x) + G x * deriv w x + deriv P x) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [ha.ae_differentiableAt, hw.ae_differentiableAt, hthird] with x hax hwx hx hxI
          have he := uIoc_subset_uIcc hxI
          have hd := (((hax he).hasDerivAt.mul (hax he).hasDerivAt).mul (hwx he).hasDerivAt).deriv
          change deriv P x = _ at hd
          rw [hd, hx hxI, Pi.mul_apply]
          ring
       _ = _ := by
          have hi := haW.const_mul (4*eig-1)
          rw [intervalIntegral.integral_add (hi.add hG) hP.intervalIntegrable_deriv,
            intervalIntegral.integral_add hi hG, intervalIntegral.integral_const_mul,
            hP.integral_deriv_eq_sub]
          simp [P, h0, hL]

end KdVFull.Static
