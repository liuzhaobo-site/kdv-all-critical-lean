module

public import KdVFull.Static.DirichletRegularity
public import KdVFull.Static.PolynomialTrials

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

private theorem derivPrimitiveAE {L : ℝ} (hL : 0 < L) (v : IntervalL2 L) (c : ℝ) :
    deriv (weakPrimitive c v) =ᵐ[intervalMeasure L] ⇑v := by
  have hint : IntervalIntegrable (⇑v) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (Lp.memLp v).integrable (by norm_num)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hint.ae_hasDerivAt_integral] with x hx hi
  exact ((hx (by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hi) 0 (by simp)).const_add c).deriv

/-- Weak integration by parts against every H¹₀ form-domain test. -/
theorem dirichletWeakGreen {L : ℝ} (hL : 0 < L) (p q : IntervalL2 L)
    (hp : HasIntervalWeakDeriv L p q) (v : FormDomain hL.le) :
    ⟪p,v.val⟫ = -⟪q,formState hL.le v⟫ := by
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL (Lp.memLp _) (Lp.memLp _)).mp hp
  let P := weakPrimitive c q
  let V := weakPrimitive 0 v.val
  have hV : ⇑(formState hL.le v) =ᵐ[intervalMeasure L] V :=
    (formState_dirichlet v).1.mono (fun x hx => by simpa [V,weakPrimitive] using hx)
  have h0 : V 0 = 0 := by simp [V,weakPrimitive]
  have hR : V L = 0 := by simpa [V,weakPrimitive] using (formState_dirichlet v).2
  have hI := (weakPrimitive_ac hL (Lp.memLp q) c).integral_mul_deriv_eq_deriv_mul
    (weakPrimitive_ac hL (Lp.memLp v.val) 0)
  change (∫ x in 0..L, P x*deriv V x) =
    P L*V L-P 0*V 0-(∫ x in 0..L, deriv P x*V x) at hI
  simp only [h0,hR,mul_zero,sub_zero,zero_sub,intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo] at hI
  rw [L2.inner_def,L2.inner_def]
  trans (∫ x, P x*deriv V x ∂intervalMeasure L)
  · apply integral_congr_ae
    filter_upwards [hc,derivPrimitiveAE hL v.val 0] with x hp' hv
    change deriv V x = _ at hv
    rw [Real.inner_apply,hp',hv]
  · rw [hI]
    congr 1
    apply integral_congr_ae
    filter_upwards [hV,derivPrimitiveAE hL q c] with x hv hq
    change deriv P x = _ at hq
    rw [Real.inner_apply,hv,hq]

/-- The real Dirichlet graph u ↦ −u″−a u on H²∩H¹₀, with both
distributional derivatives and the endpoint conditions in the form coordinates. -/
def dirichletOperatorGraph {L : ℝ} (hL : 0 ≤ L) (a u f : IntervalL2 L) : Prop :=
  ∃ d : FormDomain hL, ∃ q : IntervalL2 L, formState hL d = u ∧
    HasIntervalWeakDeriv L d.val q ∧ f = -q - potentialTimesState hL a d

/-- The compact variational inverse is exactly the inverse of the shifted
H² Dirichlet differential graph, in both directions, for any real L² potential. -/
theorem dirichletOperatorGraph_iff {L : ℝ} (hL : 0 < L) (a u f : IntervalL2 L) :
    dirichletOperatorGraph hL.le a u f ↔ u = dirichletResolvent hL.le a (f+dirichletShift a • u) := by
  constructor
  · rintro ⟨d,q,rfl,hq,rfl⟩
    apply congrArg (formState hL.le)
    apply dirichletResolvent_unique
    intro v
    rw [shiftedBilinear_apply,inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left]
    change ⟪d.val,v.val⟫ - _ + _ = _
    rw [dirichletWeakGreen hL _ _ hq]
  · intro hi
    let b := f+dirichletShift a • u
    let d := dirichletSolutionGradient hL.le a b
    have hu : formState hL.le d = u := hi.symm
    let q := dirichletShift a • formState hL.le d - potentialTimesState hL.le a d - b
    refine ⟨d,q,hu,(dirichletResolvent_H2 hL a b).2.2,?_⟩
    simp only [q,hu,b]
    abel

theorem dirichletOperatorGraph_singleValued {L : ℝ} (hL : 0 < L) (a u : IntervalL2 L)
    {f g : IntervalL2 L} (hf : dirichletOperatorGraph hL.le a u f)
    (hg : dirichletOperatorGraph hL.le a u g) : f = g := by
  have eq := ((dirichletOperatorGraph_iff hL a u f).mp hf).symm.trans
    ((dirichletOperatorGraph_iff hL a u g).mp hg)
  exact add_right_cancel ((dirichletResolvent_injective hL.le a) eq)

/-- A nonzero vector is a differential eigenfunction if and only if it is an
eigenvector of the compact resolvent at the reciprocal shifted eigenvalue. -/
theorem dirichletEigen_iff {L : ℝ} (hL : 0 < L) (a u : IntervalL2 L) (hu : u ≠ 0) (ell : ℝ) :
    dirichletOperatorGraph hL.le a u (ell • u) ↔
      ell+dirichletShift a ≠ 0 ∧ dirichletResolvent hL.le a u = (ell+dirichletShift a)⁻¹ • u := by
  rw [dirichletOperatorGraph_iff hL,← add_smul,map_smul]
  constructor
  · intro h
    have h0 : ell+dirichletShift a ≠ 0 := by intro hz; simp [hz] at h; exact hu h
    refine ⟨h0,?_⟩
    conv_rhs => rw [h]
    rw [smul_smul,inv_mul_cancel₀ h0,one_smul]
  · rintro ⟨h0,h⟩
    rw [h,smul_smul,mul_inv_cancel₀ h0,one_smul]

/-- For every positive interval length and real L² potential, the actual
Dirichlet differential graph has a nonzero H² eigenfunction. -/
theorem existsDirichletEigenfunction {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) :
    ∃ ell : ℝ, ∃ u : IntervalL2 L, u ≠ 0 ∧ dirichletOperatorGraph hL.le a u (ell • u) := by
  let R := dirichletResolvent hL.le a
  have hn : R ≠ 0 := by
    intro hz
    have h := dirichletResolvent_injective hL.le a
    change Function.Injective R at h
    have hu : polyLp L 1 = polyLp L 0 := h (by rw [hz]; rfl)
    exact one_ne_zero (polyLp_injective hL hu)
  have hh := ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero
    (dirichletResolvent_compact hL.le a) (dirichletResolvent_symmetric hL.le a)
  have ex := mt hh.mp hn
  push Not at ex
  obtain ⟨μ,hμ,h0⟩ := ex
  obtain ⟨u,hu,hu0⟩ := hμ.exists_hasEigenvector
  change u ∈ Module.End.eigenspace R.toLinearMap μ at hu
  have he : R u = μ • u := Module.End.mem_eigenspace_iff.mp hu
  refine ⟨μ⁻¹-dirichletShift a,u,hu0,(dirichletEigen_iff hL a u hu0 _).mpr ?_⟩
  simpa only [sub_add_cancel,inv_inv,ne_eq,inv_eq_zero] using And.intro h0 he

end KdVFull.Static
