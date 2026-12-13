module

public import KdVFull.Static.DirichletResolvent
public import KdV.Control.TestOperator
public import KdV.Control.Density

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

private abbrev testLp {L : ℝ} (φ : SmoothInput L) := (smooth_memLp φ).toLp

/-- Every compactly supported smooth test and its literal derivative lift
together to the Dirichlet form domain. -/
theorem testInFormDomain {L : ℝ} (hL : 0 ≤ L) (φ : SmoothInput L) :
    ∃ v : FormDomain hL, formState hL v = (smooth_memLp φ).toLp ∧
      v.val = (smooth_memLp (testDerivative φ)).toLp := by
  have h0 : φ 0 = 0 := (test_iterate_boundary φ 0).1
  have hb : φ L = 0 := (test_iterate_boundary φ 0).2.1
  have hprim (t : ℝ) (ht : t ∈ Icc 0 L) :
      (∫ x in 0..t, testLp (testDerivative φ) x) = φ t := by
    have he : (∫ x in 0..t, testLp (testDerivative φ) x) = ∫ x in 0..t, deriv φ x := by
      simp only [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
        ((smooth_memLp (testDerivative φ)).coeFn_toLp : ⇑(testLp (testDerivative φ)) =ᵐ[intervalMeasure L] deriv φ))
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((contDiff_infty_iff_deriv.mp φ.contDiff).1 x).hasDerivAt)
      ((testDerivative φ).contDiff.continuous.intervalIntegrable 0 t),h0,sub_zero]
  apply formState_surjectiveOnSlices hL
  refine ⟨?_,(hprim L ⟨hL,le_rfl⟩).trans hb⟩
  filter_upwards [(smooth_memLp φ).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo]
    with t ht hI
  exact ht.trans (hprim t (Ioo_subset_Icc_self hI)).symm

theorem formState_denseRange {L : ℝ} (hL : 0 ≤ L) : DenseRange (formState hL) := by
  intro x
  apply closure_mono _ ((smoothControls_dense L) x)
  rintro y ⟨φ,hφ⟩
  obtain ⟨v,hv,_⟩ := testInFormDomain hL φ
  exact ⟨v,hv.trans (Lp.ext ((smooth_memLp φ).coeFn_toLp.trans hφ.symm))⟩

private theorem gradient_ne_zero {L : ℝ} (hL : 0 ≤ L) (a f : IntervalL2 L) (hf : f ≠ 0) :
    dirichletSolutionGradient hL a f ≠ 0 := by
  intro hz
  apply hf
  apply (formState_denseRange hL).eq_of_inner_left ℝ
  intro v
  rw [← dirichletResolvent_weak hL a f,hz,map_zero,inner_zero_left]
  rfl

theorem dirichletResolvent_positive {L : ℝ} (hL : 0 ≤ L) (a f : IntervalL2 L) (hf : f ≠ 0) :
    0 < ⟪f,dirichletResolvent hL a f⟫ := by
  let d := dirichletSolutionGradient hL a f
  change 0 < ⟪f,formState hL d⟫
  rw [← dirichletResolvent_weak]
  obtain ⟨c,hc,hco⟩ := shiftedBilinear_coercive hL a
  exact (mul_pos (mul_pos hc (norm_pos_iff.mpr (gradient_ne_zero hL a f hf)))
    (norm_pos_iff.mpr (gradient_ne_zero hL a f hf))).trans_le (hco d)

theorem dirichletResolvent_injective {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) :
    Function.Injective (dirichletResolvent hL a) := by
  intro f g he
  by_contra hn
  have hp := dirichletResolvent_positive hL a (f-g) (sub_ne_zero.mpr hn)
  simp only [map_sub,he,sub_self,inner_zero_right,lt_self_iff_false] at hp

theorem dirichletResolvent_eigenvalue_pos {L μ : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L)
    (hμ : Module.End.HasEigenvalue (dirichletResolvent hL a).toLinearMap μ) : 0 < μ :=
  eigenvalue_pos_of_pos hμ (fun f hf => dirichletResolvent_positive hL a f hf)

private theorem testPair {L : ℝ} (v : IntervalL2 L) (φ : SmoothInput L) :
    ⟪v,testLp φ⟫ = ∫ x, φ x*v x ∂intervalMeasure L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(smooth_memLp φ).coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,mul_comm]

/-- The weak second derivative is the literal L² function c u − a u − f.
Thus the variational inverse solves the distributional H² Dirichlet problem. -/
theorem dirichletResolvent_H2 {L : ℝ} (hL : 0 < L) (a f : IntervalL2 L) :
    let d := dirichletSolutionGradient hL.le a f
    let u := dirichletResolvent hL.le a f
    let q := dirichletShift a • u - potentialTimesState hL.le a d - f
    DirichletSlice L u d.val ∧ HasIntervalWeakDeriv L u d.val ∧ HasIntervalWeakDeriv L d.val q := by
  dsimp only
  let d := dirichletSolutionGradient hL.le a f
  let u := formState hL.le d
  let q := dirichletShift a • u - potentialTimesState hL.le a d - f
  change DirichletSlice L u d.val ∧ HasIntervalWeakDeriv L u d.val ∧ HasIntervalWeakDeriv L d.val q
  have hd := formState_dirichlet d
  refine ⟨hd,(weakDeriv_iff_primitive hL (Lp.memLp _) (Lp.memLp _)).mpr
    ⟨0,hd.1.mono (fun x hx => by simpa [weakPrimitive] using hx)⟩,?_⟩
  intro φ
  obtain ⟨v,hv,hv'⟩ := testInFormDomain hL.le φ
  have hw := dirichletResolvent_weak hL.le a f v
  rw [shiftedBilinear_apply,hv] at hw
  change ⟪d.val,v.val⟫ - ⟪potentialTimesState hL.le a d,testLp φ⟫ +
    dirichletShift a * ⟪u,testLp φ⟫ = ⟪f,testLp φ⟫ at hw
  rw [hv'] at hw
  change (∫ x, testDerivative φ x * d.val x ∂intervalMeasure L) =
    -(∫ x, φ x * q x ∂intervalMeasure L)
  rw [← testPair,← testPair]
  simp only [q,inner_sub_left,real_inner_smul_left]
  linarith only [hw]

/-- A nonzero resolvent eigenvector yields a nonzero H² Dirichlet eigenfunction
of the differential expression, with eigenvalue μ⁻¹−c. -/
theorem dirichletResolvent_eigenODE {L μ : ℝ} (hL : 0 < L) (a f : IntervalL2 L) (hf : f ≠ 0)
    (hR : dirichletResolvent hL.le a f = μ • f) :
    ∃ u p q : IntervalL2 L, u ≠ 0 ∧ u = μ • f ∧ DirichletSlice L u p ∧
      HasIntervalWeakDeriv L u p ∧ HasIntervalWeakDeriv L p q ∧
      ∀ᵐ x ∂intervalMeasure L, q x = -(a x + (μ⁻¹-dirichletShift a))*u x := by
  let d := dirichletSolutionGradient hL.le a f
  let u := dirichletResolvent hL.le a f
  let q := dirichletShift a • u - potentialTimesState hL.le a d - f
  have hu : u ≠ 0 := by
    intro hh
    exact hf ((dirichletResolvent_injective hL.le a) (hh.trans (map_zero _).symm))
  have hm : μ ≠ 0 := by intro hh; simp only [hh,zero_smul] at hR; exact hu hR
  obtain ⟨hs,hd,hd2⟩ := dirichletResolvent_H2 hL a f
  refine ⟨u,d.val,q,hu,hR,hs,hd,hd2,?_⟩
  have he : ⇑u =ᵐ[intervalMeasure L] (μ • (⇑f : ℝ → ℝ)) := by
    change ⇑(dirichletResolvent hL.le a f) =ᵐ[intervalMeasure L] _
    rw [hR]
    exact Lp.coeFn_smul _ _
  filter_upwards [Lp.coeFn_sub (dirichletShift a • u - potentialTimesState hL.le a d) f,
    Lp.coeFn_sub (dirichletShift a • u) (potentialTimesState hL.le a d),Lp.coeFn_smul (dirichletShift a) u,
    potentialTimesState_ae hL.le a d,he] with x hq ht hc hp huf
  change u x = μ * f x at huf
  change potentialTimesState hL.le a d x = u x*a x at hp
  change (dirichletShift a • u - potentialTimesState hL.le a d - f : IntervalL2 L) x = _
  rw [hq,Pi.sub_apply,ht,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hp,huf]
  field_simp
  ring

end KdVFull.Static
