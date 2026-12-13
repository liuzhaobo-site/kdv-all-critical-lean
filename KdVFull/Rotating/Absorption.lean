module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace KdVFull.Rotating

/-- 3/8 ≤ b/h² ≤ 5/8 whenever |h| ≤ 1/5 (the inequalities also hold at h=0). -/
theorem density_comparison (h : ℝ) (hh : |h| ≤ 1/5) :
    (3/8)*h^2 ≤ h^2/(2*(1+h)) ∧ h^2/(2*(1+h)) ≤ (5/8)*h^2 := by
  have ⟨hm,hp⟩ := abs_le.mp hh
  have hd : 0 < 2*(1+h) := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1/5-h by linarith) (sq_nonneg h), sq_nonneg h]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1/5+h by linarith) (sq_nonneg h)]

theorem gradient_boundary_nonnegative (κ H₀ HL v₀ vL : ℝ)
    (hl : κ ≤ H₀) (hr : HL ≤ κ) :
    0 ≤ 2*(κ-HL)*vL^2 - 2*(κ-H₀)*v₀^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg vL),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg v₀)]

/-- The paper's remainder budget implies its two-sided coercive estimate. E=∫h²,
A=h(0)², B=h(L)², W=∫wP², U=∫b, G is the gradient boundary trace. -/
theorem moment_absorption {κ κ' E A B W U G b₀ bL R : ℝ}
    (hk : 0 ≤ κ) (hkp : 1/2 ≤ κ') (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hG : 0 ≤ G) (hU : (3/8)*E ≤ U)
    (ha : (3/8)*A ≤ b₀) (hb : bL ≤ (5/8)*B)
    (hR : |R| ≤ E/16 + κ*(A+B)/16 + κ*B/8) :
    E/8+κ*(A+B)/8 ≤ κ'*(U+W)+G+κ*(B-bL+b₀)+R := by
  have hU' : 0 ≤ U+W := by linarith
  have hlo := (abs_le.mp hR).1
  nlinarith [mul_nonneg (sub_nonneg.mpr hkp) hU',
    mul_nonneg hk (sub_nonneg.mpr ha), mul_nonneg hk (sub_nonneg.mpr hb),
    mul_nonneg hk hA, mul_nonneg hk hB]

/-- Quantified choice of a second small parameter after fixing T. -/
theorem absorption_scales {C T : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hsmall : 2*C*T ≤ 1/32) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc 0 δ, ∀ κ ∈ Set.Icc (T/2) (2*T),
      C*(ε+κ) ≤ 1/16 ∧ C*ε ≤ κ/16 := by
  refine ⟨min (1/(32*C)) (T/(32*C)), lt_min (by positivity) (by positivity), ?_⟩
  intro ε hε κ hκ
  have h₁ := (le_div_iff₀ (by positivity : 0 < 32*C)).mp
    (hε.2.trans (min_le_left ..))
  have h₂ := (le_div_iff₀ (by positivity : 0 < 32*C)).mp
    (hε.2.trans (min_le_right ..))
  constructor <;> nlinarith [hκ.1, mul_le_mul_of_nonneg_left hκ.2 hC.le]

end KdVFull.Rotating
