module
public import KdV.Moment.Balance
public import KdV.Moment.Green
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Set MeasureTheory
namespace KdVFull.Rotating
noncomputable section

def rightPrimitive (L : ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) := ∫ y in L..x, h t y

theorem primitive_right (L t : ℝ) (h : ℝ → ℝ → ℝ) : rightPrimitive L h t L = 0 := by
  simp [rightPrimitive]

theorem primitive_space (L t x : ℝ) {h : ℝ → ℝ → ℝ} (hc : Continuous (h t)) :
    HasDerivAt (rightPrimitive L h t) (h t x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The lower limit L fixes the integration constant in KP. The spatial
derivatives and the conservation law are needed only between L and x. -/
theorem primitive_evolution (L t x : ℝ) {h rate : ℝ → ℝ → ℝ}
    {hx hxx hxxx F Fx : ℝ → ℝ}
    (hc : ∀ s, Continuous (h s)) (hr : Continuous (Function.uncurry rate))
    (ht : ∀ y ∈ uIcc L x, ∀ s, HasDerivAt (fun r => h r y) (rate s y) s)
    (hd : ∀ y ∈ uIcc L x, HasDerivAt (h t) (hx y) y ∧
      HasDerivAt hxx (hxxx y) y ∧ HasDerivAt F (Fx y) y)
    (he : ∀ y ∈ uIcc L x, rate t y + hx y + hxxx y = Fx y)
    (hL : F L = hxx L) :
    HasDerivAt (fun s => rightPrimitive L h s x)
      (h t L + F x - h t x - hxx x) t := by
  have rate_c : Continuous (rate t) := hr.comp (continuous_const.prodMk continuous_id)
  have heq : (∫ y in L..x, rate t y) =
      (F x - h t x - hxx x) - (F L - h t L - hxx L) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => F y - h t y - hxx y)
      _ (rate_c.intervalIntegrable ..)
    intro y hy
    obtain ⟨h₁,h₃,hF⟩ := hd y hy
    convert (hF.sub h₁).sub h₃ using 1
    linarith [he y hy]
  have heq' : (∫ y in L..x, rate t y) = h t L + F x - h t x - hxx x := by
    rw [heq,hL]
    ring
  rw [← heq']
  exact KdV.Moment.integral_time_derivative L x t h rate hc hr ht

/-- Actual second derivative of the squared primitive at the right endpoint. -/
theorem square_right_second (L t : ℝ) {h : ℝ → ℝ → ℝ} {hx : ℝ}
    (hc : Continuous (h t)) (hd : HasDerivAt (h t) hx L) :
    HasDerivAt (fun y => 2*rightPrimitive L h t y*h t y) (2*(h t L)^2) L := by
  convert ((primitive_space L t L hc).const_mul 2).mul hd using 1
  rw [primitive_right]
  ring

/-- Integrating the weighted carré term leaves exactly κ h(L)², even when h(L) ≠ 0. -/
theorem weighted_square_boundary (κ h₀ hL PL P₀ w₀ w₁ w₂ wL wL₁ wL₂
    h₀x hLx : ℝ) (hP : PL = 0) (hw₀ : w₀ = 0) (hw₁ : w₁ = 0)
    (hw₂ : w₂ = 0) (hwL : wL = 1) :
    let flux := fun w wx wxx P h hx =>
      κ*(3*w*h^2 - w*P^2 - w*(2*h^2+2*P*hx) + wx*(2*P*h) - wxx*P^2)
    flux wL wL₁ wL₂ PL hL hLx - flux w₀ w₁ w₂ P₀ h₀ h₀x = κ*hL^2 := by
  subst_vars
  dsimp
  ring

theorem cubic_weight_jets {L : ℝ} (hL : L ≠ 0) :
    let w := fun x : ℝ => (x/L)^3
    let w₁ := fun x : ℝ => 3*x^2/L^3
    let w₂ := fun x : ℝ => 6*x/L^3
    (∀ x, HasDerivAt w (w₁ x) x ∧ HasDerivAt w₁ (w₂ x) x) ∧
      w 0 = 0 ∧ w₁ 0 = 0 ∧ w₂ 0 = 0 ∧ w L = 1 := by
  dsimp
  refine ⟨?_, by simp, by simp, by simp, by simp [hL]⟩
  intro x
  constructor
  · convert ((hasDerivAt_id' x).div_const L).fun_pow 3 using 1
    norm_num [div_eq_mul_inv]; ring
  · convert (((hasDerivAt_id' x).fun_pow 2).const_mul 3).div_const (L^3) using 1
    norm_num; ring

end
end KdVFull.Rotating
