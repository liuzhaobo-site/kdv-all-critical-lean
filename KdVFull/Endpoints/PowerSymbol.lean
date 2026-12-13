module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace KdVFull.Endpoints

/-- The exact normalizing constant in the positive-axis power formula.
Tonelli's kernel factors into the two Gamma integrals after switching
integration variables. -/
theorem scalar_resolvent_integral {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫ t in Ioi 0, rpowIntegrand₀₁ a t 1) = π / sin (π*a) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let k (t u : ℝ) := t^(a-1)*exp (-(t+1)*u)
  have row {t : ℝ} (ht : 0<t) : (∫ u, k t u ∂μ)=rpowIntegrand₀₁ a t 1 := by
    dsimp [μ,k]
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(t+1)<0),
      rpowIntegrand₀₁_eq_pow_div ha ht.le zero_le_one]
    simp only [mul_zero,exp_zero,mul_one,neg_div_neg_eq]
    ring
  have hi : Integrable (Function.uncurry k) (μ.prod μ) := by
    apply (integrable_prod_iff (by dsimp [Function.uncurry,k]; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      change IntegrableOn (fun y => t^(a-1)*exp (-(t+1)*y)) (Ioi 0)
      exact (integrableOn_exp_mul_Ioi (by linarith only [show 0<t from ht] : -(t+1)<0) 0).const_mul (t^(a-1))
    · apply (integrableOn_rpowIntegrand₀₁_Ioi ha zero_le_one).congr
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      rw [←row ht]
      apply integral_congr_ae
      filter_upwards with u
      exact (norm_of_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)).symm
  have col {u : ℝ} (hu : 0<u) : (∫ t, k t u ∂μ) = exp (-u)*u^(-a)*Gamma a := by
    have e (t : ℝ) : k t u = exp (-u)*(t^(a-1)*exp (-(u*t))) := by
      dsimp only [k]
      rw [show -(t+1)*u= -u+ -(u*t) by ring,Real.exp_add]; ring
    simp only [e,μ,integral_const_mul,integral_rpow_mul_exp_neg_mul_Ioi ha.1 hu,
      one_div,Real.inv_rpow hu.le,Real.rpow_neg hu.le]
    ring
  have hb : 0<1-a := sub_pos.mpr ha.2
  calc
    _ = ∫ t, ∫ u, k t u ∂μ ∂μ :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht => (row ht).symm))
    _ = ∫ u, ∫ t, k t u ∂μ ∂μ := integral_integral_swap hi
    _ = ∫ u in Ioi 0, exp (-u)*u^(-a)*Gamma a :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ hu => col hu))
    _ = Gamma a*Gamma (1-a) := by
      rw [integral_mul_const,Gamma_eq_integral hb,show 1-a-1= -a by ring,mul_comm]
    _ = _ := Real.Gamma_mul_Gamma_one_sub a

/-- The scalar symbol of the resolvent integral is exactly the principal
positive power, with the value at zero included. -/
theorem positive_power_symbol {a x : ℝ} (ha : a∈Ioo 0 1) (hx : 0≤x) :
    sin (π*a)/π * (∫ t in Ioi 0, t^(a-1)*x/(t+x))=x^a := by
  have eq := setIntegral_congr_fun (μ:=volume) measurableSet_Ioi (fun t (ht : t∈Ioi (0:ℝ)) =>
    rpowIntegrand₀₁_eq_pow_div ha ht.le hx)
  rw [←eq,integral_rpowIntegrand₀₁_eq_rpow_mul_const ha hx,scalar_resolvent_integral ha]
  have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
    (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr ha.2)] : π*a<π)
  field_simp

end KdVFull.Endpoints
