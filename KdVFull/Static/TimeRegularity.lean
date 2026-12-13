module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped Interval

@[expose] public section

namespace KdVFull.Static

/-- An absolutely continuous spectral curve with a continuous a.e. derivative
satisfies the spectral balance everywhere on the closed time interval, using
one-sided derivatives at both endpoints. -/
theorem continuousBalanceFromAE {T : ℝ} (hT : 0 ≤ T) {eigen flux : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval eigen 0 T)
    (hc : ContinuousOn flux (Icc 0 T))
    (hae : ∀ᵐ x, x ∈ Ι 0 T → deriv eigen x = flux x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt eigen (flux t) (Icc 0 T) t := by
  have heq (r : ℝ) (hr : r ∈ Icc 0 T) : eigen r = eigen 0 + ∫ x in 0..r, flux x := by
    have hs : uIcc 0 r ⊆ uIcc 0 T := by
      rw [uIcc_of_le hr.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hr.2
    have hsub := (hac.mono hs).integral_deriv_eq_sub
    have hi : (∫ x in 0..r, deriv eigen x) = ∫ x in 0..r, flux x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with x hx hxr
      apply hx
      rw [uIoc_of_le hr.1] at hxr
      rw [uIoc_of_le hT]
      exact ⟨hxr.1,hxr.2.trans hr.2⟩
    linarith
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hi : IntervalIntegrable flux volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    exact hc.mono (uIcc_subset_Icc ⟨le_rfl,hT⟩ ht)
  have hd : HasDerivWithinAt (fun r => ∫ x in 0..r, flux x) (flux t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add (eigen 0)).congr_of_mem heq ht

end KdVFull.Static
