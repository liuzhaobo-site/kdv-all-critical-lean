module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral

/-- The backward integral inequality for the spatial norm. The budget B
includes both the terminal value and the time integral of the forcing.
The coefficient may be large pointwise. -/
theorem backward_gronwall {k z : ℝ → ℝ} {T B : ℝ} (hk : Continuous k)
    (hz : Continuous z) (kpos : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hzle : ∀ t ∈ Icc 0 T, z t ≤ B + ∫ s in t..T, k s*z s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    z t ≤ B * Real.exp (∫ s in t..T, k s) := by
  let m := fun t => B + ∫ s in t..T, k s*z s
  let K := fun t => ∫ s in T..t, k s
  have dm (s : ℝ) : HasDerivAt m (-(k s*z s)) s := by
    have c := hk.mul hz
    exact (integral_hasDerivAt_left (c.intervalIntegrable s T)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add B
  have dK (s : ℝ) : HasDerivAt K (k s) s := (hk.integral_hasStrictDerivAt T s).hasDerivAt
  let F := fun s => Real.exp (K s)*m s
  have dF (s : ℝ) : HasDerivAt F
      (Real.exp (K s)*k s*m s + Real.exp (K s)*(-(k s*z s))) s :=
    (dK s).exp.mul (dm s)
  have hmono : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s _ => (dF s).continuousAt.continuousWithinAt)
      (fun s _ => (dF s).hasDerivWithinAt)
    intro s hs
    have hs' := interior_subset hs
    have hcomp := mul_le_mul_of_nonneg_left (hzle s hs') (kpos s hs')
    nlinarith only [mul_le_mul_of_nonneg_left hcomp (Real.exp_nonneg (K s))]
  have h := hmono ht ⟨ht.1.trans ht.2,le_rfl⟩ ht.2
  have epos := Real.exp_pos (K t)
  have h₁ : Real.exp (K t)*m t ≤ B := by simpa [F,m,K] using h
  have h₂ := le_div_iff₀ epos |>.mpr (mul_comm (m t) _ ▸ h₁)
  have he : Real.exp (∫ s in t..T, k s) = (Real.exp (K t))⁻¹ := by
    rw [← Real.exp_neg]
    exact congrArg Real.exp (integral_symm (a := T) (b := t))
  rw [he,← div_eq_mul_inv]
  exact (hzle t ht).trans h₂

end KdVFull.Lift
