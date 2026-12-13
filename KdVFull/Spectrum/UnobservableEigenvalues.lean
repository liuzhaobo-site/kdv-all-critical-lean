module
public import KdVFull.Spectrum.UnobservableEigenspace
public import KdVFull.Spectrum.UnobservableHermitian

@[expose] public section
noncomputable section
open Set MeasureTheory KdV Complex Module KdVFull.Static.CubicProfiles
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Spectrum

private theorem imaginary_graph_conservative {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (b : ℝ) (u v : IntervalL2 L) (hu : OperatorGraph L u (b • v))
    (hv : OperatorGraph L v ((-b) • u)) :
    u ∈ conservativeStates hL hT ∧ v ∈ conservativeStates hL hT := by
  let R := Linear.positiveFamily hL
  let S := fun t => R.homogeneous t
  let E := fun t => ‖S t u‖^2 + ‖S t v‖^2
  have d (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt E 0 (Icc 0 T) t := by
    let P := R.solutionOperator hL ht.1
    have du := (R.homogeneous_derivative hL hT.le ht hu).norm_sq
    have dv := (R.homogeneous_derivative hL hT.le ht hv).norm_sq
    have h := du.add dv
    change HasDerivWithinAt E (2*⟪P u,-P (b • v)⟫+2*⟪P v,-P ((-b) • u)⟫) _ _ at h
    convert h using 1
    rw [map_smul,map_smul,inner_neg_right,inner_neg_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (P u) (P v)]
    ring
  have eq : E T=E 0 := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope E hT (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (Ioo_subset_Icc_self hs)).differentiableWithinAt.mono Ioo_subset_Icc_self)
    rw [((d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hT.ne'))
  dsimp only [E,S] at eq
  rw [R.homogeneous_zero hL,R.homogeneous_zero hL] at eq
  have lb (x : IntervalL2 L) := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (R.homogeneous_contraction hL hT.le x)
  exact ⟨(conservativeStates_iff hL hT u).mpr ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [eq,lb u,lb v])),
    (conservativeStates_iff hL hT v).mpr ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [eq,lb u,lb v]))⟩

private theorem graph_component {L : ℝ} (_hL : 0 < L) (f : S) (P : ℂ →L[ℝ] ℝ)
    (a b : IntervalL2 L) (ha : ⇑a =ᵐ[intervalMeasure L] fun t => P (f.val t))
    (hb : ⇑b =ᵐ[intervalMeasure L] fun t => P ((K f).val t))
    (f0 : f.val 0=0) (fL : f.val L=0) (pL : (D f).val L=0) : OperatorGraph L a b := by
  let val := fun (g : S) s => P (g.val s)
  have h (g : S) (s : ℝ) : HasDerivAt (val g) (val (D g) s) s :=
    P.hasFDerivAt.comp_hasDerivAt s (((contDiff_infty_iff_deriv.mp g.property).1 s).hasDerivAt)
  have c (g : S) : Continuous (val g) := P.continuous.comp (show ContDiff ℝ ∞ g.val from g.property).continuous
  have pr (g : S) (s : ℝ) (_hs : s ∈ Icc 0 L) : val g s-val g 0=∫ t in (0:ℝ)..s, val (D g) t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h g t) ((c _).intervalIntegrable _ _)).symm
  refine ⟨val f,val (D f),val (D (D f)),val (D (D (D f))),continuousOn_interval_memLp (c _).continuousOn,ha,?_,
    by simp [val,f0],by simp [val,fL],by simp [val,pL],fun t ht => ⟨pr f t ht,pr _ t ht,pr _ t ht⟩⟩
  filter_upwards [hb] with t ht
  simpa [val,K] using ht

theorem realize_mode {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (b : ℝ)
    (M : OverdeterminedMode L (-(b:ℂ)*I)) :
    ∃ w : complexStates hL hT, hermitianGenerator hL hT w=(b:ℂ) • w ∧ w≠0 ∧
      ⇑w.val =ᵐ[intervalMeasure L] M.f.val := by
  have cf := (show ContDiff ℝ ∞ M.f.val from M.f.property).continuous
  let z : IntervalCL2 L := (segment_memLp (T := L) 2 cf).toLp M.f.val
  have rz : ⇑z =ᵐ[intervalMeasure L] M.f.val := (segment_memLp (T := L) 2 cf).coeFn_toLp
  let u := rePart L z
  let v := imPart L z
  have ur : ⇑u =ᵐ[intervalMeasure L] fun t => (M.f.val t).re :=
    (Complex.reCLM.coeFn_compLpL z).trans (rz.mono (fun t ht => congrArg Complex.re ht))
  have vr : ⇑v =ᵐ[intervalMeasure L] fun t => (M.f.val t).im :=
    (Complex.imCLM.coeFn_compLpL z).trans (rz.mono (fun t ht => congrArg Complex.im ht))
  have eq (t : ℝ) (ht : t ∈ Icc 0 L) : (K M.f).val t=(-(b:ℂ)*I)*M.f.val t := M.ode t ht
  have gu := graph_component hL M.f Complex.reCLM u (b • v) ur (by
    filter_upwards [Lp.coeFn_smul b v,vr,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hs vi hm
    simp [hs,vi,eq t (Ioo_subset_Icc_self hm),mul_re,mul_im]) M.left.1 M.right.1 M.right.2
  have gv := graph_component hL M.f Complex.imCLM v ((-b) • u) vr (by
    filter_upwards [Lp.coeFn_smul (-b) u,ur,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hs ui hm
    change ((-b) • u) t=(-b)*u t at hs
    rw [hs,ui]
    simp [eq t (Ioo_subset_Icc_self hm),mul_re,mul_im]) M.left.1 M.right.1 M.right.2
  obtain ⟨um,vm⟩ := imaginary_graph_conservative hL hT b u v gu gv
  let w : complexStates hL hT := ⟨z,um,vm⟩
  have G : complexGenerator hL hT w=(-(b:ℂ)*I) • w := by
    obtain ⟨r,i⟩ := complexGenerator_parts hL hT w
    apply Subtype.ext
    apply complex_ext
    · rw [r]
      change _=rePart L ((-(b:ℂ)*I) • z)
      rw [re_complex_smul]
      simpa using operatorGraph_singleValued hL (conservativeGenerator_graph hL hT (partsEquiv hL hT w).1) gu
    · rw [i]
      change _=imPart L ((-(b:ℂ)*I) • z)
      rw [im_complex_smul]
      simpa using operatorGraph_singleValued hL (conservativeGenerator_graph hL hT (partsEquiv hL hT w).2) gv
  refine ⟨w,?_,?_,rz⟩
  · change I • complexGenerator hL hT w=(b:ℂ) • w
    rw [G,smul_smul,show I*(-(b:ℂ)*I)=(b:ℂ) by linear_combination -(b:ℂ)*I_sq]
  · intro zero
    have ez : z=0 := congrArg Subtype.val zero
    rw [ez] at rz
    have a := ((Lp.coeFn_zero ℂ 2 (intervalMeasure L)).symm.trans rz)
    have re := interval_trace_unique hL (a.mono (fun t ht => congrArg Complex.re ht)) continuousOn_const
      (Complex.continuous_re.comp cf).continuousOn
    have im := interval_trace_unique hL (a.mono (fun t ht => congrArg Complex.im ht)) continuousOn_const
      (Complex.continuous_im.comp cf).continuousOn
    obtain ⟨s,hs,hn⟩ := M.nonzero
    exact hn (Complex.ext (re hs).symm (im hs).symm)

theorem mode_is_eigenvalue {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (b : ℝ)
    (M : OverdeterminedMode L (-(b:ℂ)*I)) : Module.End.HasEigenvalue (hermitianGenerator hL hT) (b:ℂ) := by
  obtain ⟨w,hw,nz,_⟩ := realize_mode hL hT b M
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw,nz⟩

end KdVFull.Spectrum
