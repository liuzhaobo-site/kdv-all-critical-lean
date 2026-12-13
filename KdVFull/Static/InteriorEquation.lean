module
public import KdVFull.Static.EnergyDistribution
public import KdV.Control.WeakLimit
public import KdV.Control.NguyenSolution
public import KdV.Control.ClassicalGreen
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
open Set MeasureTheory KdV Filter
open scoped ContDiff Topology
namespace KdVFull.Static

private theorem space_smooth {L T : ℝ} {φ : SpaceTimeField} (h : InteriorTest L T φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => φ (t,x)) := h.1.comp (contDiff_const.prodMk contDiff_id)

private theorem dx_test {L T : ℝ} (hL : 0 < L) {φ : SpaceTimeField} (h : InteriorTest L T φ)
    (n : ℕ) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    dxField L n φ t x = iteratedDeriv n (fun z => φ (t,z)) x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
    ((space_smooth h t).contDiffAt.of_le (by simp)) hx

private theorem slice_derivative_zero {φ : SpaceTimeField} {t x : ℝ} (h : (t,x) ∉ tsupport φ) :
    deriv (fun z => φ (t,z)) x = 0 := by
  apply deriv_of_notMem_tsupport
  apply notMem_tsupport_iff_eventuallyEq.mpr
  exact (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
    ((continuous_const.prodMk continuous_id).tendsto x)

theorem interior_as_adjoint {L T : ℝ} (hL : 0 < L) {φ : SpaceTimeField} (h : InteriorTest L T φ) :
    AdjointTest L T φ ∧ (∀ x, φ (0,x)=0) ∧ ∀ t, dxField L 1 φ t L = 0 := by
  have left (t : ℝ) : (t,0) ∉ tsupport φ := fun hx => (lt_irrefl 0) (h.2.2 hx).2.1
  have right (t : ℝ) : (t,L) ∉ tsupport φ := fun hx => (lt_irrefl L) (h.2.2 hx).2.2
  refine ⟨⟨(h.1.of_le (by simp)).contDiffOn,fun x _ => image_eq_zero_of_notMem_tsupport
    (fun hx => (lt_irrefl T) (h.2.2 hx).1.2),fun t _ => ⟨image_eq_zero_of_notMem_tsupport (left t),
    image_eq_zero_of_notMem_tsupport (right t),?_⟩⟩,fun x => image_eq_zero_of_notMem_tsupport
    (fun hx => (lt_irrefl 0) (h.2.2 hx).1.1),fun t => ?_⟩
  · rw [dx_test hL h _ _ (left_mem_Icc.mpr hL.le),iteratedDeriv_one]
    exact slice_derivative_zero (left t)
  · rw [dx_test hL h _ _ (right_mem_Icc.mpr hL.le),iteratedDeriv_one]
    exact slice_derivative_zero (right t)

private theorem test_airy_eq {L T : ℝ} (hL : 0 < L)
    {φ : SpaceTimeField} (h : InteriorTest L T φ) {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo 0 L) :
    dtField T φ t x + dxField L 1 φ t x + dxField L 3 φ t x = testAiry φ t x := by
  rw [dtField,derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),dx_test hL h _ _ (Ioo_subset_Icc_self hx),
    dx_test hL h _ _ (Ioo_subset_Icc_self hx),iteratedDeriv_one]
  rfl

/-- The nonlinearity tested in the energy weak identity equals its
conservative distributional representative for every H¹ Dirichlet slice. -/
theorem conservative_pair {L : ℝ} (hL : 0 < L) {y p : IntervalL2 L}
    (hd : DirichletSlice L y p) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (v0 : v 0 = 0) (vL : v L = 0) :
    (∫ x, y x*p x*v x ∂intervalMeasure L) =
      -(∫ x, (1/2:ℝ)*(y x)^2*deriv v x ∂intervalMeasure L) := by
  let F := fun x : ℝ => ∫ z in (0:ℝ)..x, p z
  have ip : IntervalIntegrable (⇑p) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (Lp.memLp p).integrable (by norm_num)
  have ac : AbsolutelyContinuousOnInterval F 0 L :=
    ip.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have cv : AbsolutelyContinuousOnInterval v 0 L :=
    (hv.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have eq := (ac.fun_mul ac).integral_mul_deriv_eq_deriv_mul cv
  simp only [vL,v0,mul_zero,sub_zero,zero_sub] at eq
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at eq
  have aeD : ∀ᵐ x ∂intervalMeasure L, HasDerivAt F (p x) x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [ip.ae_hasDerivAt_integral] with x hx hi
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hi) 0 left_mem_uIcc
  have A : (∫ x, (F x*F x)*deriv v x ∂intervalMeasure L) =
      2*(∫ x, (1/2:ℝ)*(y x)^2*deriv v x ∂intervalMeasure L) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hd.1] with x H
    change y x = F x at H
    rw [H]; ring
  have B : (∫ x, deriv (fun z => F z*F z) x * v x ∂intervalMeasure L) =
      2*(∫ x, y x*p x*v x ∂intervalMeasure L) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [aeD,hd.1] with x dx H
    change y x = F x at H
    change deriv (F*F) x * v x = _
    rw [(dx.mul dx).deriv,H]; ring
  change (∫ x, (F x*F x)*deriv v x ∂intervalMeasure L) =
    -(∫ x, deriv (fun z => F z*F z) x * v x ∂intervalMeasure L) at eq
  linarith only [eq,A,B]

theorem energySolution_distribution {L T : ℝ} (hL : 0 < L) (_hT : 0 < T)
    {y₀ : IntervalL2 L} {u : IntervalL2 T} {y : ℝ → IntervalL2 L}
    (hy : EnergySolution L T y₀ u y) : DistributionKdV L T y := by
  obtain ⟨cy,_,_,p,mp,hd,weak⟩ := hy
  refine ⟨⟨cy,p,mp,hd⟩,?_⟩
  intro φ hφ
  obtain ⟨adj,start,right⟩ := interior_as_adjoint hL hφ
  have hi := weak φ adj
  simp only [start,right,mul_zero,integral_zero,add_zero,zero_add] at hi
  rw [←hi]
  apply integral_congr_ae
  filter_upwards [hd,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t slice ht
  let v := fun x => φ (t,x)
  have sv := space_smooth hφ t
  obtain ⟨v0,vL,_⟩ := adj.2.2 t (Ioo_subset_Icc_self ht)
  have ibp := conservative_pair hL slice sv v0 vL
  have ca : Continuous (fun x => testAiry φ t x) := by
    unfold testAiry
    have time : Continuous (fun x => deriv (fun s => φ (s,x)) t) := by
      have htfield : Continuous (fun z : ℝ × ℝ => fderiv ℝ φ z (1,0)) :=
        (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      apply (htfield.comp (continuous_const.prodMk continuous_id)).congr
      intro x
      have d := (hφ.1.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      exact d.deriv.symm
    exact (time.add (contDiff_infty_iff_deriv.mp sv).2.continuous).add
      (sv.continuous_iteratedDeriv 3 (by simp))
  have ia : Integrable (fun x => y t x*testAiry φ t x) (intervalMeasure L) :=
    (Lp.memLp (y t)).integrable_mul (continuousOn_interval_memLp ca.continuousOn)
  have bounded {w : ℝ → ℝ} (cw : Continuous w) {f : ℝ → ℝ} (int : Integrable f (intervalMeasure L)) :
      Integrable (fun x => f x*w x) (intervalMeasure L) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) cw.continuousOn
    apply int.mul_bdd cw.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact hB x (Ioo_subset_Icc_self hx)
  have ip : Integrable (fun x => y t x*p t x*v x) (intervalMeasure L) :=
    bounded sv.continuous ((Lp.memLp (y t)).integrable_mul (Lp.memLp (p t)))
  have iq : Integrable (fun x => (1/2:ℝ)*(y t x)^2*deriv v x) (intervalMeasure L) :=
    bounded ((contDiff_infty_iff_deriv.mp sv).2.continuous)
    ((Lp.memLp (y t)).integrable_sq.const_mul (1/2:ℝ))
  calc
    _ = ∫ x, y t x*testAiry φ t x + (1/2:ℝ)*(y t x)^2*deriv v x ∂intervalMeasure L := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℝ 1 (intervalMeasure L)] with x hx
      change y t x*testAiry φ t x + ((1/2:ℝ)*(y t x)^2 - (0:SpatialL1 L) x)*deriv v x = _
      rw [show (0:SpatialL1 L) x = 0 from hx,sub_zero]
    _ = ∫ x, y t x*testAiry φ t x - y t x*p t x*v x ∂intervalMeasure L := by
      change (∫ x, y t x*p t x*v x ∂intervalMeasure L) = -(∫ x, (1/2:ℝ)*(y t x)^2*deriv v x ∂intervalMeasure L) at ibp
      rw [integral_add ia iq,integral_sub ia ip,ibp,sub_neg_eq_add]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      rw [test_airy_eq hL hφ ht hx]
end KdVFull.Static
