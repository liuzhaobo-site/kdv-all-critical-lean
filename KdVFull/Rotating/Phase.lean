module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KdVFull.Rotating
open Real
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The half-angle argument works on an entire sector containing all three phases. -/
theorem phase_sandwich {τ θ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ π/6)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 2*π/3) :
    sin (τ-θ) ≤ sin τ ∧ sin τ ≤ sin (τ+θ) := by
  constructor <;> rw [← sub_nonneg, sin_sub_sin] <;>
    apply mul_nonneg <;> first
    | exact mul_nonneg (by norm_num)
        (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))
    | exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

noncomputable def kappa (p T t : ℝ) : ℝ := sin (p*(t+T))/p

theorem kappa_derivative (T t : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (kappa p T) (cos (p*(t+T))) t := by
  have h := ((((hasDerivAt_id t).add_const T).const_mul p).sin.div_const p)
  convert h using 1
  · rfl
  · simp [hp.ne']

/-- Eq. weightsign, including both endpoints, the nonnegative mean coefficient,
the time derivative, and constants independent of the horizon. -/
theorem weight_bounds {p T t θ : ℝ} (hp : 0 < p) (ht : t ∈ Set.Icc 0 T)
    (hcap : 2*p*T ≤ π/6) (hθ : 0 ≤ θ) (hθ' : θ ≤ 2*π/3) :
    let τ := p*(t+T)
    sin (τ-θ)/p ≤ kappa p T t ∧ kappa p T t ≤ sin (τ+θ)/p ∧
    0 ≤ 2*kappa p T t*sin θ/p ∧ 1/2 ≤ deriv (kappa p T) t ∧
    T/2 ≤ kappa p T t ∧ kappa p T t ≤ 2*T := by
  let τ := p*(t+T)
  have hT := ht.1.trans ht.2
  have hτ : 0 ≤ τ := mul_nonneg hp.le (add_nonneg ht.1 hT)
  have hτ' : τ ≤ π/6 := by dsimp [τ]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ht.2)]
  obtain ⟨hl,hr⟩ := phase_sandwich hτ hτ' hθ hθ'
  have hhalf : (1/2:ℝ) ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  have hlow := (mul_le_mul_of_nonneg_right hhalf hτ).trans
    (mul_le_sin hτ (by linarith [pi_pos]))
  have hk : 0 ≤ kappa p T t := div_nonneg
    (sin_nonneg_of_nonneg_of_le_pi hτ (by linarith [pi_pos])) hp.le
  refine ⟨div_le_div_of_nonneg_right hl hp.le, div_le_div_of_nonneg_right hr hp.le,
    div_nonneg (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hθ
      (by linarith [pi_pos]))) hp.le, ?_, ?_, ?_⟩
  · rw [(kappa_derivative T t hp).deriv, ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hτ (by linarith [pi_pos]) (by linarith [pi_pos])
  · apply (le_div_iff₀ hp).mpr
    dsimp [τ] at hlow
    nlinarith [mul_nonneg hp.le ht.1]
  · apply (div_le_iff₀ hp).mpr
    obtain h := sin_le hτ
    dsimp [τ] at h
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ht.2)]

end KdVFull.Rotating
