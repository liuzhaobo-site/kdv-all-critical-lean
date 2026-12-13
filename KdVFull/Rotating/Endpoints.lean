module
public import KdV.Positivity.Affine
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set MeasureTheory
namespace KdVFull.Rotating

/-- The derivative of fₓ² fixes the spatial constant at the left endpoint. -/
theorem endpoint_recovery {z : ℝ} {f fx fxx y : ℝ → ℝ}
    (hfx : ∀ x ∈ uIcc 0 z, HasDerivAt fx (fxx x) x)
    (hode : ∀ x ∈ uIcc 0 z, fxx x = -y x*f x/6)
    (hi : IntervalIntegrable (fun x => y x*f x*fx x) volume 0 z) :
    2*(fx z)^2 + 2*(f z-2)*fxx z =
      2*(fx 0)^2 + y z*(1-(f z-1)^2)/3 -
        (2/3)*(∫ x in 0..z, y x*f x*fx x) := by
  have hv : (∫ x in 0..z, y x*f x*fx x) = -3*(fx z)^2-(-3*(fx 0)^2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -3*(fx x)^2) _ hi
    intro x hx
    convert ((hfx x hx).fun_pow 2).const_mul (-3) using 1
    rw [hode x hx]
    ring
  rw [hode z right_mem_uIcc,hv]
  ring

/-- The clamped boundary data give the exact projection before estimates. -/
theorem projected_recovery {L : ℝ} {θ θ₁ H f fx fxx y : ℝ → ℝ}
    (hθ : ∀ x ∈ uIcc 0 L, HasDerivAt θ (θ₁ x) x)
    (hθ₁ : ∀ x ∈ uIcc 0 L, HasDerivAt θ₁ (H x) x)
    (hf : ∀ x ∈ uIcc 0 L, HasDerivAt f (fx x) x)
    (hfx : ∀ x ∈ uIcc 0 L, HasDerivAt fx (fxx x) x)
    (hode : ∀ x ∈ uIcc 0 L, fxx x = -y x*f x/6)
    (hH : ContinuousOn H (uIcc 0 L)) (h₂ : ContinuousOn fxx (uIcc 0 L))
    (hc : Continuous (fun x => y x*f x*fx x))
    (ha : θ 0 = 0) (hb : θ L = 0) (hc₁ : θ₁ 0 = 0) (hd : θ₁ L = 0) :
    (∫ x in 0..L, H x*((f x-2)^2-1)) =
      ∫ z in 0..L, θ z*(2*(fx 0)^2 + y z*(1-(f z-1)^2)/3 -
        (2/3)*(∫ x in 0..z, y x*f x*fx x)) := by
  have h₀c : ContinuousOn f (uIcc 0 L) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h₁c : ContinuousOn fx (uIcc 0 L) := fun x hx => (hfx x hx).continuousAt.continuousWithinAt
  let v := fun x => (f x-2)^2-1
  let v₁ := fun x => 2*(f x-2)*fx x
  let v₂ := fun x => 2*(fx x)^2+2*(f x-2)*fxx x
  have hv (x) (hx : x ∈ uIcc 0 L) : HasDerivAt v (v₁ x) x := by
    convert (((hf x hx).sub_const 2).fun_pow 2).sub_const 1 using 1
    dsimp [v₁]
    ring
  have hv₁ (x) (hx : x ∈ uIcc 0 L) : HasDerivAt v₁ (v₂ x) x := by
    convert ((((hf x hx).sub_const 2).const_mul 2).mul (hfx x hx)) using 1
    dsimp [v₂]
    ring
  have hv₂ : ContinuousOn v₂ (uIcc 0 L) :=
    (continuousOn_const.mul (h₁c.pow 2)).add
      ((continuousOn_const.mul (h₀c.sub continuousOn_const)).mul h₂)
  rw [show (∫ x in 0..L, H x*((f x-2)^2-1)) = ∫ x in 0..L, θ x*v₂ x from
    KdV.Positivity.clamped_ibp_twice hθ hθ₁ hv hv₁ hH hv₂ ha hb hc₁ hd]
  apply intervalIntegral.integral_congr
  intro z hz
  have hsub : uIcc 0 z ⊆ uIcc 0 L := uIcc_subset_uIcc left_mem_uIcc hz
  exact congrArg (fun r : ℝ => θ z*r) (endpoint_recovery
    (fun x hx => hfx x (hsub hx)) (fun x hx => hode x (hsub hx)) (hc.intervalIntegrable 0 z))

/-- Step 2's cubic term can be absorbed with an explicit universal constant. -/
theorem cubic_coefficient_bound {f : ℝ} (hf : 0 < f) :
    |(f-1)*(3*f+1)/(f+1)^2| ≤ 2*|f-1| := by
  have hden : 0 < (f+1)^2 := by positivity
  rw [abs_div, abs_mul, abs_of_pos (show 0 < 3*f+1 by linarith), abs_of_pos hden,
    div_le_iff₀ hden]
  have hrat : 3*f+1 ≤ 2*(f+1)^2 := by nlinarith [sq_nonneg f]
  nlinarith [mul_le_mul_of_nonneg_left hrat (abs_nonneg (f-1))]

end KdVFull.Rotating
