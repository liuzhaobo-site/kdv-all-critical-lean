module
public import KdVFull.Static.EnergyDistribution
public import KdV.Control.TestOperator
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
open scoped ContDiff
namespace KdVFull.Static

def tensorTest {T L : ℝ} (g : SmoothInput T) (v : SmoothInput L) : SpaceTimeField :=
  fun z => g z.1 * v z.2

theorem tensorTest_interior {T L : ℝ} (g : SmoothInput T) (v : SmoothInput L) :
    InteriorTest L T (tensorTest g v) := by
  have incl : tsupport (tensorTest g v) ⊆ tsupport g ×ˢ tsupport v := by
    apply closure_minimal _ ((isClosed_tsupport g).prod (isClosed_tsupport v))
    rintro ⟨t,x⟩ hx
    change g t*v x ≠ 0 at hx
    exact ⟨subset_tsupport _ ((mul_ne_zero_iff.mp hx).1),
      subset_tsupport _ ((mul_ne_zero_iff.mp hx).2)⟩
  exact ⟨(g.contDiff.comp contDiff_fst).mul (v.contDiff.comp contDiff_snd),
    (g.hasCompactSupport.prod v.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) incl,
    incl.trans (Set.prod_mono g.tsupport_subset v.tsupport_subset)⟩

def dualSpatialRate {L : ℝ} (β : ℝ) (a p : IntervalL2 L) (G : SpatialL1 L)
    (v : SmoothInput L) :=
  (∫ x, a x * testDerivative v x ∂intervalMeasure L) -
  (∫ x, testDerivative (testDerivative v) x * p x ∂intervalMeasure L) +
  ∫ x, (β*(a x)^2-G x) * testDerivative v x ∂intervalMeasure L

private theorem smooth_pair_integrable {L : ℝ} (a : IntervalL2 L) (v : SmoothInput L) :
    Integrable (fun x => a x * v x) (intervalMeasure L) :=
  (Lp.memLp a).integrable_mul (smooth_memLp v)

theorem flux_test_integrable {L : ℝ} (β : ℝ) (a : IntervalL2 L) (G : SpatialL1 L)
    (v : SmoothInput L) :
    Integrable (fun x => (β*(a x)^2-G x)*v x) (intervalMeasure L) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 L) v.contDiff.continuous.continuousOn
  apply (((Lp.memLp a).integrable_sq.const_mul β).sub ((Lp.memLp G).integrable (by norm_num))).mul_bdd
    v.contDiff.continuous.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact hB x (Ioo_subset_Icc_self hx)

/-- The PDE against every smooth tensor, after one weak spatial integration
by parts. Only two derivatives of the spatial test remain. -/
theorem DistributionLaw.tensor_identity {L T β : ℝ} (hL : 0 < L)
    {u p : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L} (law : DistributionLaw L T β u G)
    (slices : ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (u t) (p t))
    (g : SmoothInput T) (v : SmoothInput L) :
    (∫ t, deriv g t * (∫ x, u t x*v x ∂intervalMeasure L) +
      g t * dualSpatialRate β (u t) (p t) (G t) v ∂intervalMeasure T) = 0 := by
  rw [← law _ (tensorTest_interior g v)]
  apply integral_congr_ae
  filter_upwards [slices] with t ht
  let d := testDerivative v
  let dd := testDerivative d
  let ddd := testDerivative dd
  have hd (x : ℝ) : deriv (fun z => tensorTest g v (t,z)) x = g t*d x :=
    ((v.contDiff.differentiable (by decide) x).hasDerivAt.const_mul (g t)).deriv
  have htime (x : ℝ) : deriv (fun s => tensorTest g v (s,x)) t = deriv g t*v x :=
    ((g.contDiff.differentiable (by decide) t).hasDerivAt.mul_const (v x)).deriv
  have h3 (x : ℝ) : iteratedDeriv 3 (fun z => tensorTest g v (t,z)) x = g t*ddd x := by
    change iteratedDeriv 3 (fun z => g t*v z) x = _
    rw [iteratedDeriv_const_mul_field (n := 3) (g t) v]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    rfl
  let a := u t
  let f := fun x => (β*(a x)^2-G t x)*d x
  have J := ht.weak hL dd
  have j : (∫ x, a x*ddd x ∂intervalMeasure L) = -(∫ x, dd x*p t x ∂intervalMeasure L) := by
    calc
      _ = ∫ x, deriv dd x * u t x ∂intervalMeasure L :=
        integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
      _ = _ := J
  unfold dualSpatialRate
  change deriv g t*(∫ x, a x*v x ∂intervalMeasure L) +
    g t*((∫ x, a x*d x ∂intervalMeasure L) - (∫ x, dd x*p t x ∂intervalMeasure L) +
      ∫ x, f x ∂intervalMeasure L) = _
  rw [← neg_eq_iff_eq_neg.mpr j,sub_neg_eq_add]
  let w := fun x => a x*d x + a x*ddd x + f x
  have iw₁ : Integrable (fun x => a x*d x + a x*ddd x) (intervalMeasure L) :=
    (smooth_pair_integrable a d).add (smooth_pair_integrable a ddd)
  have iF : Integrable f (intervalMeasure L) := flux_test_integrable β a (G t) d
  have iw : Integrable w (intervalMeasure L) := iw₁.add iF
  have sw : (∫ x, w x ∂intervalMeasure L) =
      (∫ x, a x*d x ∂intervalMeasure L) + (∫ x, a x*ddd x ∂intervalMeasure L) +
        ∫ x, f x ∂intervalMeasure L := by
    dsimp only [w]
    rw [integral_add iw₁ iF,integral_add (smooth_pair_integrable a d) (smooth_pair_integrable a ddd)]
  rw [← sw]
  calc
    _ = ∫ x, deriv g t*(a x*v x) + g t*w x ∂intervalMeasure L := by
      rw [integral_add ((smooth_pair_integrable a v).const_mul _) (iw.const_mul _),
        integral_const_mul,integral_const_mul]
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ _)
      intro x
      simp only [testAiry,htime,hd,h3,w,f,a]
      ring
end KdVFull.Static
