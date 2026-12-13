module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Positivity

open Set MeasureTheory Filter
open scoped Topology

@[expose] public section

namespace KdVFull.Static

/-- A nonzero analytic real trial profile has positive weighted square mass
on the interval for each nonnegative continuous bump positive somewhere inside. -/
theorem analyticTrialMass {ψ v : ℝ → ℝ} {L : ℝ}
    (hb : Continuous ψ) (hnn : ∀ x ∈ Icc 0 L, 0 ≤ ψ x)
    (hpos : ∃ x ∈ Ioo 0 L, 0 < ψ x)
    (hv : AnalyticOnNhd ℝ v univ) (hnz : v ≠ 0) :
    0 < ∫ x in 0..L, ψ x * (v x)^2 := by
  obtain ⟨x, hx, hψ⟩ := hpos
  have hp : ∃ y ∈ Ioo 0 L, 0 < ψ y ∧ v y ≠ 0 := by
    by_contra! hn
    apply hnz
    apply hv.eq_of_eventuallyEq analyticOnNhd_const (z₀ := x)
    have hneigh : ∀ᶠ y in 𝓝 x, 0 < ψ y := hb.continuousAt (Ioi_mem_nhds hψ)
    filter_upwards [isOpen_Ioo.mem_nhds hx, hneigh] with y hy hψy
    exact hn y hy hψy
  obtain ⟨y, hy, hyψ, hyv⟩ := hp
  have cv : Continuous v := continuousOn_univ.mp hv.continuousOn
  have hp' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (lt_trans hx.1 hx.2) (f := fun _ => (0:ℝ)) (g := fun z => ψ z*(v z)^2)
    continuousOn_const (hb.mul (cv.pow 2)).continuousOn
    (fun z hz => mul_nonneg (hnn z ⟨hz.1.le,hz.2⟩) (sq_nonneg _))
    ⟨y, Ioo_subset_Icc_self hy, mul_pos hyψ (sq_pos_of_ne_zero hyv)⟩
  simpa using hp'

/-- Finite combinations of the free sine modes give the analytic profiles
required by `analyticTrialMass`. This works at arbitrary real frequencies. -/
theorem sineTrialAnalytic {ι : Type*} (modes : Finset ι) (coeff freq : ι → ℝ) :
    AnalyticOnNhd ℝ (fun x => ∑ j ∈ modes, coeff j * Real.sin (freq j*x)) univ := by
  apply modes.analyticOnNhd_fun_sum
  intro j _ x _
  exact analyticAt_const.mul (Real.analyticAt_sin.comp
    (analyticAt_const.mul (analyticAt_id (𝕜 := ℝ) (z := x))))

end KdVFull.Static
