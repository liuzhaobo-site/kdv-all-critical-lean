module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

open Set MeasureTheory

@[expose] public section

namespace KdVFull.Static

/-- The square-eigenfunction identity using the first derivative of the spatial
eigenvalue equation. The inputs may be pointwise Sobolev jets at a.e. x. -/
theorem eigenSquareThird {a ax eig φ φx φxx φxxx : ℝ}
    (h2 : φxx = -(a+eig)*φ) (h3 : φxxx = -ax*φ-(a+eig)*φx) :
    6*φx*φxx + 2*φ*φxxx = -4*(a+eig)*(2*φ*φx)-2*ax*φ^2 := by
  rw [h2, h3]
  ring

/-- Pointwise divergence form of the spectral flux. -/
theorem spectralFlux {a ax eig w wx wxxx : ℝ}
    (h3 : wxxx = -4*(a+eig)*wx-2*ax*w) :
    -a*(wx+wxxx)-3*a^2*wx = (4*eig-1)*a*wx + (a^2*wx+2*a*ax*w) := by
  rw [h3]
  ring

/-- The boundary contribution in the flux identity integrates to zero.
Only the derivative of the product and its integrability are used. -/
theorem integralFluxDerivativeZero {L : ℝ} (hL : 0 ≤ L)
    {a ax w wx : ℝ → ℝ}
    (hcont : ContinuousOn (fun x => a x ^ 2 * w x) (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt (fun y => a y ^ 2 * w y)
      (a x ^ 2 * wx x + 2 * a x * ax x * w x) x)
    (hint : IntervalIntegrable (fun x => a x ^ 2 * wx x + 2 * a x * ax x * w x)
      volume 0 L)
    (hzero : a 0 = 0) (hLzero : a L = 0) :
    (∫ x in 0..L, (a x ^ 2 * wx x + 2 * a x * ax x * w x)) = 0 := by
  simpa [hzero, hLzero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont hd hint

end KdVFull.Static
