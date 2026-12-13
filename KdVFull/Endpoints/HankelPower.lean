module
public import KdVFull.Endpoints.RegularizedPowers
public import KdVFull.Endpoints.LogContour

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 14
open Set KdV MeasureTheory Complex
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0<L)

local notation "R" => complexPositiveResolvent hL
local notation "Op" => (IntervalCL2 L →L[ℂ] IntervalCL2 L)

/-- Logarithmic radial integrand on each bank of the negative axis. The
logarithm there has boundary values x±πi and −exp(x) is the spectral parameter. -/
def hankelBank (α θ x : ℝ) : Op :=
  Complex.exp ((α:ℂ)*((x:ℂ)+(θ:ℂ)*I)) • (R (Real.exp x) * (1-R 1))

private theorem bank_factor (α θ x : ℝ) : hankelBank hL α θ x =
    Complex.exp (((α*θ:ℝ):ℂ)*I) • (Real.exp x • regularizedKernel hL α (Real.exp x)) := by
  have scale : Real.exp x*(Real.exp x)^(α-1) = Real.exp (α*x) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos x),Real.log_exp,←Real.exp_add]
    congr 1
    ring
  let U : Op := R (Real.exp x) * (1-R 1)
  have hsm : Real.exp (α*x) • U = ((Real.exp (α*x):ℝ):ℂ) • U := by
    exact RCLike.real_smul_eq_coe_smul (K:=ℂ) (Real.exp (α*x)) U
  change _ = _ • (Real.exp x • ((Real.exp x)^(α-1) • U))
  rw [smul_smul,scale,hsm,smul_smul]
  change Complex.exp _ • U = _ • U
  apply congrArg (· • U)
  rw [Complex.ofReal_exp,←Complex.exp_add]
  push_cast
  ring

theorem hankelBank_integrable {α : ℝ} (ha : α∈Ioo 0 1) (θ : ℝ) : Integrable (hankelBank hL α θ) := by
  have h := (integrable_comp_exp _).mpr (regularized_kernel_integrable hL ha)
  rw [funext (bank_factor hL α θ)]
  exact h.smul (Complex.exp (((α*θ:ℝ):ℂ)*I))

theorem hankelBank_integral (α θ : ℝ) : ∫ x, hankelBank hL α θ x =
    Complex.exp (((α*θ:ℝ):ℂ)*I) • ∫ t in Ioi 0, regularizedKernel hL α t := by
  simp only [bank_factor,integral_smul,integral_comp_exp]

/-- The jump of the canonical logarithm yields the full operator-valued
Balakrishnan multiplier, with the factor (2πi)⁻¹ and its orientation. -/
theorem hankel_jump_eq_regularized (α : ℝ) :
    ((2*(Real.pi:ℂ)*I)⁻¹) •
      ((∫ x, hankelBank hL α Real.pi x) - (∫ x, hankelBank hL α (-Real.pi) x)) =
    regularizedFraction hL α := by
  let B : Op := ∫ t in Ioi 0, regularizedKernel hL α t
  have e : ((2*(Real.pi:ℂ)*I)⁻¹) * (Complex.exp (((α*Real.pi:ℝ):ℂ)*I)-
      Complex.exp (((α*(-Real.pi):ℝ):ℂ)*I)) = ((Real.sin (Real.pi*α)/Real.pi:ℝ):ℂ) := by
    have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    rw [show α*(-Real.pi) = -(α*Real.pi) by ring,Complex.ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg]
    push_cast
    rw [mul_comm (Real.pi:ℂ) (α:ℂ)]
    field_simp
    ring
  rw [hankelBank_integral,hankelBank_integral]
  change _ • (_ • B - _ • B)= (Real.sin (Real.pi*α)/Real.pi) • B
  rw [← sub_smul,smul_smul,e]
  exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) _ B).symm

end KdVFull.Endpoints
