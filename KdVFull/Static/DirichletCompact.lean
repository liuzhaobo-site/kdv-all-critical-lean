module

public import KdVFull.Static.PotentialForm
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section
noncomputable section
open Set Metric MeasureTheory KdV
open scoped RealInnerProductSpace
namespace KdVFull.Static

private theorem segmentIntegralBound {L x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L)
    (g : IntervalL2 L) : |∫ t in x..y, g t| ≤ Real.sqrt (y-x)*‖g‖ := by
  let A := Ioo x y
  have hs : A ⊆ Ioo 0 L := Ioo_subset_Ioo hx hy
  have hm : intervalMeasure L A = volume A := by
    rw [intervalMeasure,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hs]
  let e := indicatorConstLp 2 (μ := intervalMeasure L) (s := A) measurableSet_Ioo
    (measure_ne_top _ _) (1 : ℝ)
  have hn : ‖e‖ = Real.sqrt (y-x) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real,hm,A,Real.volume_Ioo,sub_nonneg.mpr hxy,Real.sqrt_eq_rpow]
  have hI : (intervalMeasure L).restrict A = volume.restrict A := by
    rw [intervalMeasure,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hs]
  have he := L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ g (s := A) measurableSet_Ioo
    (1:ℝ) (measure_ne_top _ _)
  have hi : ⟪e,g⟫ = ∫ t in x..y, g t := by
    rw [intervalIntegral.integral_of_le hxy,integral_Ioc_eq_integral_Ioo]
    simpa [hI,Real.inner_apply] using he
  rw [← hi,← hn]
  exact abs_real_inner_le_norm e g

/-- The actual continuous primitive on the interval is 1/2-Hölder,
with the L² norm of its weak derivative as Hölder constant. -/
theorem primitiveHolder {L : ℝ} (hL : 0 ≤ L) (g : IntervalL2 L) (x y : Icc 0 L) :
    dist (primitiveProfileCLM hL g x) (primitiveProfileCLM hL g y) ≤
      Real.sqrt (dist x y)*‖g‖ := by
  have hint (s : Icc 0 L) : IntervalIntegrable (⇑g) volume 0 (s:ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le s.property.1]
    have hi : IntegrableOn (⇑g) (Ioo 0 L) volume := (Lp.memLp g).integrable (by norm_num)
    exact hi.mono_set (Ioo_subset_Ioo le_rfl s.property.2)
  have ordered (a b : Icc 0 L) (hab : a ≤ b) :
      dist (primitiveProfileCLM hL g b) (primitiveProfileCLM hL g a) ≤ Real.sqrt (dist b a)*‖g‖ := by
    change |integralAt b g-integralAt a g| ≤ Real.sqrt (|(b:ℝ)-(a:ℝ)|) * ‖g‖
    rw [integralAt_eq,integralAt_eq,intervalIntegral.integral_interval_sub_left (hint b) (hint a),
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ (b:ℝ) from hab))]
    exact segmentIntegralBound a.property.1 hab b.property.2 g
  rcases le_total x y with h|h
  · rw [dist_comm, dist_comm x y]
    exact ordered x y h
  · exact ordered y x h

/-- Compactness into the uniform norm on the closed spatial interval. -/
theorem primitiveProfileCompact {L : ℝ} (hL : 0 ≤ L) :
    IsCompactOperator (primitiveProfileCLM hL) := by
  let E := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0:ℝ) L) ℝ
  let A := (fun g => E (primitiveProfileCLM hL g)) '' closedBall 0 1
  have bounds : ∀ f : BoundedContinuousFunction (Icc (0:ℝ) L) ℝ, ∀ x, f ∈ A → f x ∈ Icc (-Real.sqrt L) (Real.sqrt L) := by
    rintro _ x ⟨g,hg,rfl⟩
    have hg' : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    change integralAt x g ∈ _
    rw [integralAt_eq]
    apply abs_le.mp
    simpa only [mul_one] using (primitive_l2_bound x.property g).trans
      (mul_le_mul_of_nonneg_left hg' (Real.sqrt_nonneg L))
  have heq : Equicontinuous ((↑) : A → Icc (0:ℝ) L → ℝ) := by
    intro x
    rw [equicontinuousAt_iff]
    intro ε he
    refine ⟨ε^2,sq_pos_of_pos he,?_⟩
    rintro y hy ⟨_,g,hg,rfl⟩
    have hg' : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    have hh := (primitiveHolder hL g x y).trans
      (mul_le_mul_of_nonneg_left hg' (Real.sqrt_nonneg _))
    rw [mul_one] at hh
    exact hh.trans_lt ((Real.sqrt_lt' he).mpr (by rwa [dist_comm]))
  have hc := BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc A bounds heq
  apply (isCompactOperator_iff_image_closedBall_subset_compact (primitiveProfileCLM hL).toLinearMap
    (r := 1) (by norm_num)).mpr
  refine ⟨E.symm '' closure A,hc.image E.symm.continuous,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_,subset_closure ⟨g,hg,rfl⟩,E.symm_apply_apply _⟩

/-- The Dirichlet H¹₀ form domain embeds compactly in L²(0,L). -/
theorem formStateCompact {L : ℝ} (hL : 0 ≤ L) : IsCompactOperator (formState hL) :=
  ((primitiveProfileCompact hL).clm_comp (profileToLp hL)).comp_clm (rightTraceCLM hL).ker.subtypeL

end KdVFull.Static
