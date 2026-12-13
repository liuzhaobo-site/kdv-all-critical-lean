module
public import KdVFull.Spectrum.UnobservableComplex

@[expose] public section
noncomputable section
open Set Filter MeasureTheory KdV Complex Module
namespace KdVFull.Spectrum

structure EigenJet {L : ℝ} (z : IntervalCL2 L) (lam : ℂ) where
  w : ℝ → ℂ
  p : ℝ → ℂ
  q : ℝ → ℂ
  represents : ⇑z =ᵐ[intervalMeasure L] w
  dw : ∀ s ∈ Icc 0 L, HasDerivWithinAt w (p s) (Icc 0 L) s
  dp : ∀ s ∈ Icc 0 L, HasDerivWithinAt p (q s) (Icc 0 L) s
  dq : ∀ s ∈ Icc 0 L, HasDerivWithinAt q (lam*w s-p s) (Icc 0 L) s
  left : w 0=0 ∧ p 0=0
  right : w L=0 ∧ p L=0

private def complexPair (f g : ℝ → ℝ) (s : ℝ) : ℂ := (f s:ℂ)+(g s:ℂ)*I

private theorem complexPair_deriv {L s : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivWithinAt f u (Icc 0 L) s) (hg : HasDerivWithinAt g v (Icc 0 L) s) :
    HasDerivWithinAt (complexPair f g) ((u:ℂ)+(v:ℂ)*I) (Icc 0 L) s :=
  hf.ofReal_comp.add (hg.ofReal_comp.mul_const I)

theorem eigenJet_of_generator {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (z : complexStates hL hT) (b : ℝ)
    (hg : complexGenerator hL hT z=(-(b:ℂ)*I) • z) : Nonempty (EigenJet z.val (-(b:ℂ)*I)) := by
  let r := (partsEquiv hL hT z).1
  let i := (partsEquiv hL hT z).2
  obtain ⟨U⟩ := invisibleJet_exists hL hT r
  obtain ⟨V⟩ := invisibleJet_exists hL hT i
  obtain ⟨a,c⟩ := complexGenerator_parts hL hT z
  rw [hg] at a c
  change rePart L ((-(b:ℂ)*I) • z.val)=(conservativeGenerator hL hT r).val at a
  change imPart L ((-(b:ℂ)*I) • z.val)=(conservativeGenerator hL hT i).val at c
  have A : (conservativeGenerator hL hT r).val=b • i.val := by simpa [r,i,partsEquiv,re_complex_smul] using a.symm
  have C : (conservativeGenerator hL hT i).val=(-b) • r.val := by simpa [r,i,partsEquiv,im_complex_smul] using c.symm
  have ur : ⇑(conservativeGenerator hL hT r).val =ᵐ[intervalMeasure L] fun s => b*V.v s := by
    rw [A]; exact (Lp.coeFn_smul b i.val).trans (V.xv.const_smul b)
  have vi : ⇑(conservativeGenerator hL hT i).val =ᵐ[intervalMeasure L] fun s => (-b)*U.v s := by
    rw [C]; exact (Lp.coeFn_smul (-b) r.val).trans (U.xv.const_smul (-b))
  have U' := U.derivatives hL (continuousOn_const.mul V.cv) ur
  have V' := V.derivatives hL (continuousOn_const.mul U.cv) vi
  refine ⟨⟨complexPair U.v V.v,complexPair U.p V.p,complexPair U.q V.q,?_,
    fun s hs => complexPair_deriv (U' s hs).1 (V' s hs).1,fun s hs => complexPair_deriv (U' s hs).2.1 (V' s hs).2.1,?_,?_,?_⟩⟩
  · filter_upwards [U.xv,V.xv,Complex.reCLM.coeFn_compLpL z.val,Complex.imCLM.coeFn_compLpL z.val] with s hu hv hr hi
    change r.val s=(z.val s).re at hr
    change i.val s=(z.val s).im at hi
    dsimp only [complexPair]
    rw [←hu,←hv]
    rw [hr,hi,Complex.re_add_im]
  · intro s hs
    convert complexPair_deriv (U' s hs).2.2 (V' s hs).2.2 using 1
    dsimp [complexPair]
    push_cast
    linear_combination -((b:ℂ)*(V.v s:ℂ))*I_sq
  · simp [complexPair,U.left,V.left]
  · simp [complexPair,U.right,V.right]

theorem EigenJet.mode {L : ℝ} (hL : 0 < L) {z : IntervalCL2 L} {lam : ℂ}
    (J : EigenJet z lam) (nz : z≠0) : Nonempty (OverdeterminedMode L lam) := by
  apply mode_of_interval_jet hL lam J.w J.p J.q J.dw J.dp J.dq J.left.1 J.left.2 J.right.1 J.right.2
  by_contra! zero
  apply nz
  apply Lp.ext
  filter_upwards [J.represents,Lp.coeFn_zero ℂ 2 (intervalMeasure L),ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs hz hm
  exact hs.trans ((zero s (Ioo_subset_Icc_self hm)).trans hz.symm)

private abbrev VJet := ℂ × ℂ × ℂ
private def odeMap (lam : ℂ) : VJet →L[ℂ] VJet :=
  let X := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let V := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let Q := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  V.prod (Q.prod (lam • X-V))

theorem EigenJet.eq_smul {L : ℝ} {y z : IntervalCL2 L} {lam : ℂ}
    (J : EigenJet y lam) (K : EigenJet z lam) (c : ℂ) (e : J.q 0=c*K.q 0) : y=c • z := by
  let U := fun s => (J.w s,J.p s,J.q s)
  let V := fun s => (K.w s,K.p s,K.q s)
  let B := odeMap lam
  have du (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivWithinAt U (B (U s)) (Icc 0 L) s :=
    (J.dw s hs).prodMk ((J.dp s hs).prodMk (J.dq s hs))
  have dv (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivWithinAt (fun r => c • V r) (B (c • V s)) (Icc 0 L) s := by
    rw [map_smul]
    exact ((K.dw s hs).prodMk ((K.dp s hs).prodMk (K.dq s hs))).const_smul c
  have same : EqOn U (fun s => c • V s) (Icc 0 L) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => B) (s := fun _ => univ)
      (fun _ _ => B.lipschitzWith.lipschitzOnWith) (fun s hs => (du s hs).continuousWithinAt)
      (fun s hs => (du s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
      (fun _ _ => mem_univ _) (fun s hs => (dv s hs).continuousWithinAt)
      (fun s hs => (dv s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) (fun _ _ => mem_univ _)
    simp [U,V,J.left,K.left,e]
  apply Lp.ext
  filter_upwards [J.represents,K.represents,Lp.coeFn_smul c z,ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hy hz hs hm
  exact hy.trans ((congrArg Prod.fst (same (Ioo_subset_Icc_self hm))).trans ((congrArg (fun k : ℂ => c*k) hz.symm).trans hs.symm))

theorem EigenJet.curvature_ne_zero {L : ℝ} {z : IntervalCL2 L} {lam : ℂ} (J : EigenJet z lam) (nz : z≠0) :
    J.q 0≠0 := by
  intro h
  exact nz (by simpa using J.eq_smul J 0 (by simp [h]))

end KdVFull.Spectrum
