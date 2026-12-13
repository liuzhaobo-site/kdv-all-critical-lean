module
public import KdVFull.Endpoints.PositiveComplex
public import KdVFull.Linear.Generator
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import KdV.Operator.ComplexSobolev

@[expose] public section
noncomputable section
open Set KdV MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace KdVFull.Endpoints

/-- The complex KdV solution operators, extended constantly to negative times. -/
def complexEvolution {L : ℝ} (hL : 0 < L) (t : ℝ) : IntervalCL2 L →L[ℂ] IntervalCL2 L :=
  complexify ((Linear.positiveFamily hL).solutionOperator hL (le_max_left 0 t))

private theorem evolution_parts {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (x : IntervalCL2 L) :
    rePart L (complexEvolution hL t x) = (Linear.positiveFamily hL).homogeneous t (rePart L x) ∧
    imPart L (complexEvolution hL t x) = (Linear.positiveFamily hL).homogeneous t (imPart L x) := by
  have h := complexify_parts ((Linear.positiveFamily hL).solutionOperator hL (le_max_left 0 t)) x
  change _ = (Linear.positiveFamily hL).homogeneous (max 0 t) _ ∧
    _ = (Linear.positiveFamily hL).homogeneous (max 0 t) _ at h
  exact ⟨h.1.trans (congrArg (fun s => (Linear.positiveFamily hL).homogeneous s (rePart L x)) (max_eq_right ht)),
    h.2.trans (congrArg (fun s => (Linear.positiveFamily hL).homogeneous s (imPart L x)) (max_eq_right ht))⟩

theorem complexEvolution_zero {L : ℝ} (hL : 0 < L) :
    complexEvolution hL 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 x
  apply complex_ext
  · exact ((evolution_parts hL le_rfl x).1).trans ((Linear.positiveFamily hL).homogeneous_zero hL _)
  · exact ((evolution_parts hL le_rfl x).2).trans ((Linear.positiveFamily hL).homogeneous_zero hL _)

theorem complexEvolution_add {L s t : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    complexEvolution hL (s+t) = (complexEvolution hL s).comp (complexEvolution hL t) := by
  ext1 x
  change complexEvolution hL (s+t) x = complexEvolution hL s (complexEvolution hL t x)
  apply complex_ext
  · rw [(evolution_parts hL (add_nonneg hs ht) _).1,(evolution_parts hL hs _).1,
      (evolution_parts hL ht _).1,(Linear.positiveFamily hL).homogeneous_add_time hL hs ht]
  · rw [(evolution_parts hL (add_nonneg hs ht) _).2,(evolution_parts hL hs _).2,
      (evolution_parts hL ht _).2,(Linear.positiveFamily hL).homogeneous_add_time hL hs ht]

private theorem norm_sq_parts {L : ℝ} (w : IntervalCL2 L) :
    ‖w‖^2 = ‖rePart L w‖^2 + ‖imPart L w‖^2 := by
  have h := realPart_inner w w
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  change (((‖w‖:ℂ)^2).re:ℝ) = _ at h
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using h

theorem complexEvolution_contraction {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    ‖complexEvolution hL t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_parts,norm_sq_parts x,(evolution_parts hL ht _).1,(evolution_parts hL ht _).2]
  apply add_le_add <;>
    exact pow_le_pow_left₀ (norm_nonneg _) ((Linear.positiveFamily hL).homogeneous_contraction hL ht _) 2

private def combine (L : ℝ) : IntervalL2 L × IntervalL2 L →L[ℝ] IntervalCL2 L :=
  (embedReal L).comp (ContinuousLinearMap.fst ℝ _ _) +
    Complex.I • (embedReal L).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem recombine {L : ℝ} (x : IntervalCL2 L) : combine L (rePart L x,imPart L x) = x := by
  apply complex_ext <;> simp [combine,re_complex_smul,im_complex_smul]

private def pairOrbit {L : ℝ} (hL : 0 < L) (x : IntervalCL2 L) (t : ℝ) : IntervalL2 L × IntervalL2 L :=
  ((Linear.positiveFamily hL).homogeneous t (rePart L x),
   (Linear.positiveFamily hL).homogeneous t (imPart L x))

private theorem orbit_eq {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (x : IntervalCL2 L) :
    complexEvolution hL t x = combine L (pairOrbit hL x t) := by
  rw [←recombine (complexEvolution hL t x),(evolution_parts hL ht _).1,(evolution_parts hL ht _).2]
  rfl

theorem complexEvolution_strongly_continuous {L : ℝ} (hL : 0 < L) (x : IntervalCL2 L) :
    ContinuousOn (fun t => complexEvolution hL t x) (Ici 0) := by
  intro t ht
  let R := Linear.positiveFamily hL
  have hT : 0 ≤ t+1 := by have : 0 ≤ t := ht; linarith
  have hc : ContinuousOn (pairOrbit hL x) (Icc 0 (t+1)) :=
    (R.homogeneous_continuous hL hT _).prodMk (R.homogeneous_continuous hL hT _)
  have h := ((combine L).continuous.comp_continuousOn hc).congr (fun s hs => orbit_eq hL hs.1 x)
  exact (h t ⟨ht,by linarith⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : t<t+1))))

/-- The right infinitesimal generator has exactly the paper's complex H³ graph with sign −A. -/
theorem complexEvolution_generator {L : ℝ} (hL : 0 < L) (x f : IntervalCL2 L) :
    ComplexSobolevKdVGraph L x f ↔
      HasDerivWithinAt (fun t => complexEvolution hL t x) (-f) (Ici 0) 0 := by
  rw [←complexOperatorGraph_iff_sobolev hL]
  let R := Linear.positiveFamily hL
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · intro g
    have d := ((combine L).hasFDerivAt).comp_hasDerivWithinAt 0
      (((R.generator_iff hL _ _).mp g.1).prodMk ((R.generator_iff hL _ _).mp g.2))
    have eq : combine L (-rePart L f,-imPart L f) = -f := by simpa using recombine (-f)
    rw [eq] at d
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin (s := Ici 0) (t := Icc (0:ℝ) 1) _ (Icc_mem_nhdsGE zero_lt_one)
    exact d.congr_of_mem (fun t ht => orbit_eq hL ht.1 x) h0
  · intro d
    have d' := d.mono ((show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self))
    constructor
    · apply (R.generator_iff hL _ _).mpr
      have h := (rePart L).hasFDerivAt.comp_hasDerivWithinAt 0 d'
      rw [map_neg] at h
      exact h.congr_of_mem (fun t ht => (evolution_parts hL ht.1 _).1.symm) h0
    · apply (R.generator_iff hL _ _).mpr
      have h := (imPart L).hasFDerivAt.comp_hasDerivWithinAt 0 d'
      rw [map_neg] at h
      exact h.congr_of_mem (fun t ht => (evolution_parts hL ht.1 _).2.symm) h0

/-- Accretivity and full range of every positive shift of the physical complex graph. -/
theorem complex_maximal_accretive {L : ℝ} (hL : 0 < L) :
    (∀ x f : IntervalCL2 L, ComplexSobolevKdVGraph L x f → 0 ≤ (⟪f,x⟫_ℂ).re) ∧
    ∀ r : ℝ, 0 < r → ∀ b : IntervalCL2 L, ∃ x f : IntervalCL2 L,
      ComplexSobolevKdVGraph L x f ∧ b = r • x + f := by
  constructor
  · intro x f h
    obtain ⟨hr,hi⟩ := (complexOperatorGraph_iff_sobolev hL _ _).mpr h
    rw [realPart_inner]
    exact add_nonneg (Linear.graph_accretive hL hr) (Linear.graph_accretive hL hi)
  · intro r hr b
    exact ⟨_,_,(complexOperatorGraph_iff_sobolev hL _ _).mp (complexPositive_solves hL hr b),
      (add_sub_cancel ..).symm⟩

end KdVFull.Endpoints
