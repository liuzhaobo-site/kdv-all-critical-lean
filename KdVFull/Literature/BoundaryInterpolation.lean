module
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace KdVFull.Literature

/-- The inhomogeneous two-exponential part of Appendix C, (C.3), at L.
A and B are the endpoint values of its homogeneous exponentials. -/
def rightValue (v₀ vL A B d : ℂ) := vL + (-v₀+d)*A - d*B

theorem printed_endpoint (v₀ vL A B : ℂ) (h : B ≠ A) :
    rightValue v₀ vL A B ((vL-v₀)/(B-A)) = v₀*(1-A) := by
  unfold rightValue
  field_simp [sub_ne_zero.mpr h]
  ring

theorem corrected_endpoint (v₀ vL A B : ℂ) (h : B ≠ A) :
    rightValue v₀ vL A B ((vL-v₀*A)/(B-A)) = 0 := by
  unfold rightValue
  field_simp [sub_ne_zero.mpr h]
  ring

/-- The third wave in the conjugate of y_{-2λ}, independently of the first
two coefficients and of the boundary-value problem. -/
theorem conjugate_wave (s : ℝ) : star (-Complex.exp (s * Complex.I)) =
    -Complex.exp (-(s : ℂ) * Complex.I) := by
  rw [star_neg]
  change -((starRingEnd ℂ) _) = _
  rw [← Complex.exp_conj]
  simp

end KdVFull.Literature
