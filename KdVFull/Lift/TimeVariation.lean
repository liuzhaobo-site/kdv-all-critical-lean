module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral

/-- Time integration on the actual space-time rectangle gives a backward
estimate in the spatial L¹ norm without differentiating a norm at zero. -/
theorem time_variation {g gt : ℝ → ℝ → ℝ} {L t T : ℝ} (hL : 0 ≤ L) (ht : t ≤ T)
    (cg : Continuous (Function.uncurry g)) (ct : Continuous (Function.uncurry gt))
    (dt : ∀ s ∈ Icc t T, ∀ x ∈ Icc 0 L, HasDerivAt (fun q => g q x) (gt s x) s) :
    (∫ x in 0..L, |g t x|) ≤ (∫ x in 0..L, |g T x|) + ∫ s in t..T, ∫ x in 0..L, |gt s x| := by
  have swapC : Continuous (Function.uncurry (fun x s => |gt s x|)) :=
    ct.abs.comp continuous_swap
  have cip : Continuous (fun x => ∫ s in t..T, |gt s x|) :=
    continuous_parametric_intervalIntegral_of_continuous' swapC t T
  have gc (s : ℝ) : Continuous (fun x => |g s x|) :=
    cg.abs.comp (continuous_const.prodMk continuous_id)
  have r := integral_mono_on (μ := volume) (f := fun x => |g t x|)
    (g := fun x => |g T x| + ∫ s in t..T, |gt s x|) hL ((gc t).intervalIntegrable _ _)
    (((gc T).add cip).intervalIntegrable _ _) (fun x hx => by
      have c : Continuous (fun s => gt s x) := ct.comp (continuous_id.prodMk continuous_const)
      have h := integral_eq_sub_of_hasDerivAt
        (fun q hq => dt q (uIcc_of_le ht ▸ hq) x hx) (c.intervalIntegrable t T)
      calc
        |g t x| = |g T x-(g T x-g t x)| := by rw [sub_sub_cancel]
        _ ≤ |g T x| + |g T x-g t x| := abs_sub _ _
        _ ≤ _ := add_le_add le_rfl (h ▸ abs_integral_le_integral_abs ht))
  have hi : IntegrableOn (Function.uncurry (fun x s => |gt s x|)) (uIoc 0 L ×ˢ uIoc t T) := by
    apply (swapC.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  rw [integral_add ((gc T).intervalIntegrable _ _) (cip.intervalIntegrable _ _),
    intervalIntegral_intervalIntegral_swap hi] at r
  exact r

end KdVFull.Lift
