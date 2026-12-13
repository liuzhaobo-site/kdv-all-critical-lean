module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

open Filter
open scoped Topology

@[expose] public section

namespace KdVFull.Static

/-- Two-time subtraction of normalized eigenvalue equations gives the
Feynman–Hellmann derivative at each time of strong dual differentiability.
Here `test s` represents φ(t)φ(s); no derivative of the eigenfunction is assumed. -/
theorem derivativeOfTwoTimeIdentity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → E →L[ℝ] ℝ} {adot : E →L[ℝ] ℝ} {t : ℝ} {eigen overlap : ℝ → ℝ}
    {test : ℝ → E} {square : E} (ha : HasDerivAt a adot t)
    (ho : Tendsto overlap (𝓝[≠] t) (𝓝 1))
    (hw : Tendsto test (𝓝[≠] t) (𝓝 square))
    (htwo : ∀ᶠ s in 𝓝[≠] t, (eigen s - eigen t) * overlap s =
      -((a s - a t) (test s))) :
    HasDerivAt eigen (-(adot square)) t := by
  have happ : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hlim : Tendsto (fun s => (slope a t s) (test s)) (𝓝[≠] t) (𝓝 (adot square)) :=
    (happ.tendsto (adot, square)).comp (ha.tendsto_slope.prodMk_nhds hw)
  rw [hasDerivAt_iff_tendsto_slope]
  have hquot := hlim.neg.div ho (one_ne_zero : (1:ℝ) ≠ 0)
  simp only [div_one] at hquot
  apply hquot.congr'
  filter_upwards [htwo, ho.eventually_ne (one_ne_zero : (1:ℝ) ≠ 0),
      self_mem_nhdsWithin] with s hs hnon hsne
  have hst : s - t ≠ 0 := sub_ne_zero.mpr hsne
  simp only [slope, vsub_eq_sub, smul_apply,
    smul_eq_mul, Pi.div_apply]
  field_simp [hnon, hst]
  linarith

/-- A quantitative version of the two-time bound used to deduce absolute
continuity in the dual topology. -/
theorem twoTimeLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (difference : E →L[ℝ] ℝ) (test : E) {gap overlap K : ℝ}
    (htwo : gap * overlap = -(difference test)) (ho : 1/2 ≤ |overlap|)
    (hK : ‖test‖ ≤ K) :
    |gap| ≤ (2*K) * ‖difference‖ := by
  have hp := congrArg abs htwo
  rw [abs_mul, abs_neg] at hp
  have hn : |difference test| ≤ ‖difference‖ * K :=
    (difference.le_opNorm test).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left ho (abs_nonneg gap)]

end KdVFull.Static
