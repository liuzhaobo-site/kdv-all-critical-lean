module
public import KdVFull.Endpoints.PositiveComplex
public import KdVFull.Endpoints.PaperStatements
public import KdV.Operator.ComplexSobolev

@[expose] public section
noncomputable section
open Set KdV MeasureTheory Filter intervalIntegral
open scoped Topology
namespace KdVFull.Endpoints

private theorem primitive_deriv {L : ℝ} {f g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 L)) (h : ∀ x ∈ Icc 0 L, f x - f 0 = ∫ s in 0..x, g s)
    {x : ℝ} (hx : x ∈ Ioo 0 L) : HasDerivAt f (g x) x := by
  have hc' := hc.mono Ioo_subset_Icc_self
  have hi : IntervalIntegrable g volume 0 x :=
    (hc.mono (show uIcc 0 x ⊆ Icc 0 L by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  have hp := (integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc' x hx)
    (hc'.continuousAt (isOpen_Ioo.mem_nhds hx))).const_add (f 0)
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  change f y = f 0 + _
  linarith [h y (Ioo_subset_Icc_self hy)]

private theorem kernel_profile {L : ℝ} (hL : 0 < L) {x : IntervalL2 L}
    (hg : OperatorGraph L x 0) : ∃ A : ℝ, A*(1-Real.cos L)=0 ∧
    ⇑x =ᵐ[intervalMeasure L] fun t => A*(1-Real.cos (t-L)) := by
  obtain ⟨v,p,q,d,hd,hx,hf,hv0,hvL,hpL,H⟩ := hg
  have hdI : IntegrableOn d (Icc 0 L) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := d) (μ := volume)).mpr
      (hd.integrable (by norm_num))
  have hcq := operator_primitive_cont hL.le hdI (fun t ht => (H t ht).2.2)
  have hcp := operator_primitive_cont hL.le (hcq.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).2.1)
  have hcv := operator_primitive_cont hL.le (hcp.integrableOn_compact isCompact_Icc) (fun t ht => (H t ht).1)
  have hda : d =ᵐ[intervalMeasure L] -p := by
    filter_upwards [hf, Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with t ht hz
    change d t = -(p t)
    simp only [hz, Pi.zero_apply] at ht
    linarith
  have hrel (t : ℝ) (ht : t ∈ Icc 0 L) : q t = q 0 - v t := by
    have ha : d =ᵐ[volume.restrict (Ioo 0 t)] -p :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hda
    have hi : (∫ r in 0..t, d r) = -(∫ r in 0..t, p r) := by
      rw [← intervalIntegral.integral_neg]
      simp only [integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae ha
    linarith [(H t ht).2.2, (H t ht).1]
  have hrep := homogeneous_terminal_profile (A := q 0) hL.le hcv hcp
    (fun t ht => primitive_deriv hcp (fun y hy => (H y hy).1) ht)
    (fun t ht => (hrel t (Ioo_subset_Icc_self ht)) ▸
      primitive_deriv hcq (fun y hy => (H y hy).2.1) ht) hvL hpL
  have hinit := hrep 0 ⟨le_rfl,hL.le⟩
  rw [hv0, zero_sub, Real.cos_neg] at hinit
  refine ⟨q 0,hinit.symm,hx.trans ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact hrep t (Ioo_subset_Icc_self ht)

theorem cos_eq_one_iff_static {L : ℝ} (hL : 0 < L) :
    Real.cos L = 1 ↔ Paper.IsStaticLength L := by
  constructor
  · intro h
    obtain ⟨m,e⟩ := (Real.cos_eq_one_iff L).mp h
    have hm : 0 < (m:ℝ) := pos_of_mul_pos_left (e.symm ▸ hL) (by positivity : 0 ≤ 2*Real.pi)
    have hip : 0 < m := by exact_mod_cast hm
    refine ⟨m.toNat,by omega,?_⟩
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hip.le,mul_comm]
    exact e.symm
  · rintro ⟨n,_,rfl⟩
    simpa [mul_comm] using Real.cos_nat_mul_two_pi n

def staticWave (L : ℝ) : IntervalL2 L :=
  (continuousOn_interval_memLp (show ContinuousOn (fun t : ℝ => 1-Real.cos t) (Icc 0 L) by fun_prop)).toLp _

theorem staticWave_ae (L : ℝ) :
    ⇑(staticWave L) =ᵐ[intervalMeasure L] fun t => 1-Real.cos t := MemLp.coeFn_toLp _

def complexStaticWave (L : ℝ) : IntervalCL2 L := embedReal L (staticWave L)

theorem complexStaticWave_ae (L : ℝ) :
    ⇑(complexStaticWave L) =ᵐ[intervalMeasure L] fun t => ((1-Real.cos t : ℝ):ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (staticWave L),staticWave_ae L] with t h k
  exact h.trans (congrArg Complex.ofReal k)

private theorem staticWave_graph {L : ℝ} (hc : Real.cos L=1) :
    OperatorGraph L (staticWave L) 0 := by
  have hs : Real.sin L = 0 := by nlinarith [Real.sin_sq_add_cos_sq L]
  refine ⟨fun t => 1-Real.cos t,Real.sin,Real.cos,fun t => -Real.sin t,
    continuousOn_interval_memLp (by fun_prop),staticWave_ae L,?_,by simp,by simp [hc],hs,?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with t h
    simpa using h
  · intro b _
    refine ⟨?_,?_,?_⟩ <;> symm <;> apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun t _ => by simpa using (Real.hasDerivAt_cos t).const_sub 1
    · exact Real.continuous_sin.intervalIntegrable _ _
    · exact fun t _ => Real.hasDerivAt_sin t
    · exact Real.continuous_cos.intervalIntegrable _ _
    · exact fun t _ => Real.hasDerivAt_cos t
    · exact Real.continuous_sin.neg.intervalIntegrable _ _

private theorem real_kernel_static {L : ℝ} (hL : 0 < L) (hc : Real.cos L=1)
    {x : IntervalL2 L} (h : OperatorGraph L x 0) : ∃ A : ℝ, x=A • staticWave L := by
  obtain ⟨A,_,ha⟩ := kernel_profile hL h
  have hs : Real.sin L=0 := by nlinarith [Real.sin_sq_add_cos_sq L]
  refine ⟨A,Lp.ext ?_⟩
  filter_upwards [ha,Lp.coeFn_smul A (staticWave L),staticWave_ae L] with t ht hsm hw
  simp [ht,hsm,hw,Real.cos_sub,hc,hs]

private theorem real_kernel_other {L : ℝ} (hL : 0 < L) (hc : Real.cos L≠1)
    {x : IntervalL2 L} (h : OperatorGraph L x 0) : x=0 := by
  obtain ⟨A,ha,he⟩ := kernel_profile hL h
  have hz := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hc.symm)
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with t ht h0
  exact (show x t = 0 by simpa [hz] using ht).trans h0.symm

/-- At a static length the kernel of the physical complex H³ graph is ℂ(1−cos x). -/
theorem complex_kernel_static {L : ℝ} (hL : 0 < L) (hs : Paper.IsStaticLength L)
    (x : IntervalCL2 L) : ComplexSobolevKdVGraph L x 0 ↔
      x ∈ Submodule.span ℂ {complexStaticWave L} := by
  rw [← complexOperatorGraph_iff_sobolev hL,Submodule.mem_span_singleton]
  have hc := (cos_eq_one_iff_static hL).mpr hs
  constructor
  · intro g
    obtain ⟨a,ea⟩ := real_kernel_static hL hc (by simpa using g.1)
    obtain ⟨b,eb⟩ := real_kernel_static hL hc (by simpa using g.2)
    refine ⟨⟨a,b⟩,complex_ext ?_ ?_⟩
    · simp [re_complex_smul,complexStaticWave,ea]
    · simp [im_complex_smul,complexStaticWave,eb]
  · rintro ⟨c,rfl⟩
    have gg : ComplexOperatorGraph L (complexStaticWave L) 0 := by
      have gz : OperatorGraph L (0:IntervalL2 L) 0 := ((Linear.positiveFamily hL).graph zero_lt_one _ _).mpr (by simp)
      simpa [ComplexOperatorGraph,complexStaticWave] using And.intro (staticWave_graph hc) gz
    have e := (complexPositive_graph hL zero_lt_one _ _).mp gg
    apply (complexPositive_graph hL zero_lt_one _ _).mpr
    simpa using congrArg (c • ·) (show complexStaticWave L = complexPositiveResolvent hL 1 (complexStaticWave L) by simpa using e)

/-- At every other positive length the physical complex H³ kernel is zero. -/
theorem complex_kernel_nonstatic {L : ℝ} (hL : 0 < L) (hs : ¬ Paper.IsStaticLength L)
    (x : IntervalCL2 L) : ComplexSobolevKdVGraph L x 0 ↔ x=0 := by
  rw [← complexOperatorGraph_iff_sobolev hL]
  have hc := fun h => hs ((cos_eq_one_iff_static hL).mp h)
  constructor
  · intro g
    exact complex_ext (by simpa using real_kernel_other hL hc (by simpa using g.1))
      (by simpa using real_kernel_other hL hc (by simpa using g.2))
  · rintro rfl
    exact (complexPositive_graph hL zero_lt_one _ _).mpr (by simp)

theorem complexStaticWave_ne_zero {L : ℝ} (hs : Paper.IsStaticLength L) : complexStaticWave L ≠ 0 := by
  rintro hz
  obtain ⟨n,hn,rfl⟩ := hs
  have hr := congrArg (rePart _) hz
  simp [complexStaticWave] at hr
  have hL : 0 < 2*Real.pi*(n:ℝ) := by positivity
  have eq := (staticWave_ae (2*Real.pi*n)).symm
  rw [hr] at eq
  have H := interval_trace_unique hL (eq.trans (Lp.coeFn_zero ℝ 2 _)) (by fun_prop) (by fun_prop)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := H (x:=Real.pi) ⟨Real.pi_pos.le,by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hn')]⟩
  norm_num at hp

end KdVFull.Endpoints
