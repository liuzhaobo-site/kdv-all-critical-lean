module

public import KdVFull.Static.DirichletFree
public import KdV.Paper.Obstruction

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

private def trialGrad {L : ℝ} (hL : 0 < L) (j : ℕ) (c : Fin (j+1) → ℝ) : FormDomain hL.le :=
  ∑ i, c i • orderedGradient hL 0 i.val

private theorem trialState {L : ℝ} (hL : 0 < L) (j : ℕ) (c : Fin (j+1) → ℝ) :
    formState hL.le (trialGrad hL j c) = ∑ i, c i • orderedState hL 0 i.val := by
  simp only [trialGrad,map_sum,map_smul,(orderedGradient_spec hL 0 _).1]

private theorem trialNorm {L : ℝ} (hL : 0 < L) (j : ℕ) (c : Fin (j+1) → ℝ) :
    ‖formState hL.le (trialGrad hL j c)‖^2 = ∑ i, (c i)^2 := by
  rw [trialState,← real_inner_self_eq_norm_sq]
  have H := ((orderedState_orthonormal hL 0).comp (Fin.val : Fin (j+1) → ℕ) Fin.val_injective).inner_sum
    c c Finset.univ
  simpa only [Function.comp_apply,RCLike.conj_to_real,pow_two] using H

private theorem trialEnergy {L : ℝ} (hL : 0 < L) (j : ℕ) (c : Fin (j+1) → ℝ) :
    dirichletForm 0 (trialGrad hL j c) ≤ orderedValue hL 0 j * ‖formState hL.le (trialGrad hL j c)‖^2 := by
  let d := trialGrad hL j c
  have h := shiftedBilinear_diagonal hL.le 0 d
  have e : shiftedBilinear hL.le 0 d d = ∑ i, (orderedValue hL 0 i.val+dirichletShift (0:IntervalL2 L))*(c i)^2 := by
    conv_lhs => arg 1; rw [show d = ∑ i, c i • orderedGradient hL 0 i.val from rfl]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,(orderedGradient_spec hL 0 _).2]
    apply Finset.sum_congr rfl
    intro i _
    have hi := ((orderedState_orthonormal hL 0).comp (Fin.val : Fin (j+1) → ℕ) Fin.val_injective).inner_right_fintype c i
    rw [show formState hL.le d = _ from trialState hL j c]
    simp only [Function.comp_apply] at hi
    rw [hi]
    ring
  rw [e] at h
  have hle : (∑ i : Fin (j+1), (orderedValue hL 0 i.val+dirichletShift (0:IntervalL2 L))*(c i)^2) ≤
      (orderedValue hL 0 j+dirichletShift (0:IntervalL2 L))*(∑ i, (c i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (add_le_add_left ((orderedValue_strictMono hL 0).monotone (Nat.le_of_lt_succ i.isLt)) _) (sq_nonneg _))
  rw [h,← trialNorm hL j c] at hle
  change dirichletForm 0 d ≤ orderedValue hL 0 j*‖formState hL.le d‖^2
  linarith

private theorem potentialPair {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) (d : FormDomain hL) :
    potentialEnergy a (formState hL d) = ⟪potentialTimesState hL a d,formState hL d⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialTimesState_ae hL a d] with x hx
  rw [Real.inner_apply,hx]
  ring

private theorem trialMass_pos {L : ℝ} (hL : 0 < L) (j : ℕ) (ψ : SmoothInput L)
    (hne : testState ψ ≠ 0) (hnn : ∀ x, 0 ≤ ψ x) (c : Fin (j+1) → ℝ)
    (hn : ‖formState hL.le (trialGrad hL j c)‖ = 1) :
    0 < potentialEnergy (testState ψ) (formState hL.le (trialGrad hL j c)) := by
  have hpos : ∃ x ∈ Ioo 0 L, 0 < ψ x := by
    by_contra! h
    apply hne
    apply Lp.ext
    filter_upwards [(smooth_memLp ψ).coeFn_toLp,Lp.coeFn_zero (E := ℝ) 2 (intervalMeasure L),
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hz hi
    exact hx.trans ((le_antisymm (h x hi) (hnn x)).trans hz.symm)
  have hj (i : Fin (j+1)) : ∃ t : ℝ, ∀ x : Icc (0:ℝ) L,
      orderedValueProfile hL 0 i.val x = t * Real.sin (Real.sqrt (orderedValue hL 0 i.val)*x.val) := by
    obtain ⟨hg,h1,P,_⟩ := orderedState_spec hL 0 i.val
    have hz : orderedState hL 0 i.val ≠ 0 := by intro h; simp [h] at h1
    obtain ⟨_,t,_,ht⟩ := freeEigenProfileSine hL hz hg P
    exact ⟨t,fun x => ((orderedProfiles_identified hL 0 i.val P x).1.trans (ht x x.property))⟩
  choose amp hamp using hj
  let k := fun i : Fin (j+1) => Real.sqrt (orderedValue hL 0 i.val)
  let F := fun x : ℝ => ∑ i, (c i*amp i)*Real.sin (k i*x)
  let d := trialGrad hL j c
  let U := primitiveProfileCLM hL.le d.val
  have hu (x : Icc (0:ℝ) L) : U x = F x := by
    let V := (primitiveProfileCLM hL.le).comp (rightTraceCLM hL.le).ker.subtypeL
    have hh : V d = ∑ i, c i • orderedValueProfile hL 0 i.val := by
      change V (∑ i, c i • orderedGradient hL 0 i.val) = _
      rw [map_sum]
      simp only [map_smul,orderedValueProfile,V,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]
    have e := congrArg (fun f : OnSegment L ℝ => f x) hh
    change U x = _ at e
    rw [e]
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,hamp,F,k,mul_assoc]
  have hae : ⇑(formState hL.le d) =ᵐ[intervalMeasure L] F := by
    have hh := profileToLp_ae hL.le U
    filter_upwards [hh,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hv hi
    change formState hL.le d x = U (projIcc 0 L hL.le x) at hv
    rw [hv,hu,projIcc_of_mem hL.le (Ioo_subset_Icc_self hi)]
  have hnz : F ≠ 0 := by
    intro hz
    rw [hz] at hae
    have he : formState hL.le d = 0 := Lp.ext (hae.trans (Lp.coeFn_zero ..).symm)
    change ‖formState hL.le d‖ = 1 at hn
    simp [he] at hn
  have H := analyticTrialMass ψ.contDiff.continuous (fun x _ => hnn x) hpos
    (sineTrialAnalytic Finset.univ (fun i => c i*amp i) k) hnz
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at H
  change 0 < ∫ x, testState ψ x * (formState hL.le d x)^2 ∂intervalMeasure L
  refine lt_of_lt_of_eq H (integral_congr_ae ?_)
  filter_upwards [hae,(smooth_memLp ψ).coeFn_toLp] with x h1 h2
  change testState ψ x = ψ x at h2
  rw [h1,h2]

/-- A prescribed nonnegative smooth bump lowers the j-th actual spectral
level by at least a positive multiple of its amplitude, for all amplitudes. -/
theorem orderedValue_bump {L : ℝ} (hL : 0 < L) (j : ℕ) (ψ : SmoothInput L)
    (hne : testState ψ ≠ 0) (hnn : ∀ x, 0 ≤ ψ x) :
    ∃ δ > (0:ℝ), ∀ r > (0:ℝ), orderedValue hL (r • testState ψ) j ≤ orderedValue hL 0 j - δ*r := by
  let X := Fin (j+1) → ℝ
  let W : X → FormDomain hL.le := trialGrad hL j
  have cw : Continuous W := by
    change Continuous (fun c : Fin (j+1) → ℝ => ∑ i, c i • orderedGradient hL 0 i.val)
    fun_prop
  let V := fun c : X => formState hL.le (W c)
  let S := {c : X | ‖V c‖ = 1}
  let i₀ : Fin (j+1) := ⟨0,Nat.zero_lt_succ _⟩
  have hS : IsCompact S := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    refine ⟨isClosed_eq (((formState hL.le).continuous.comp cw).norm) continuous_const,?_⟩
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1,?_⟩
    intro c hc
    change ‖V c‖ = 1 at hc
    have hh := trialNorm hL j c
    change ‖V c‖^2 = _ at hh
    rw [hc] at hh
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi := Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ i)
    change |c i| ≤ 1
    nlinarith [sq_abs (c i)]
  have ne : S.Nonempty := by
    refine ⟨Pi.single i₀ 1,?_⟩
    have hh := trialNorm hL j (Pi.single i₀ 1)
    change ‖V (Pi.single i₀ 1)‖^2 = _ at hh
    have he : (∑ i, ((Pi.single i₀ 1 : X) i)^2) = 1 := by simp [Pi.single_apply]
    rw [he] at hh
    change ‖V (Pi.single i₀ 1)‖ = 1
    nlinarith [norm_nonneg (V (Pi.single i₀ 1))]
  let m := fun c : X => potentialEnergy (testState ψ) (V c)
  have cm : Continuous m := by
    have hm : m = fun c => ⟪potentialTimesState hL.le (testState ψ) (W c),V c⟫ :=
      funext (fun c => potentialPair _ _ _)
    rw [hm]
    exact ((potentialTimesState hL.le (testState ψ)).continuous.comp cw).inner ((formState hL.le).continuous.comp cw)
  obtain ⟨c₀,hc₀,hmin⟩ := hS.exists_isMinOn ne cm.continuousOn
  refine ⟨m c₀,trialMass_pos hL j ψ hne hnn c₀ hc₀,?_⟩
  intro r hr
  let b := fun i : Fin (j+1) => orderedGradient hL 0 i.val
  let E := Submodule.span ℝ (range b)
  have hi : LinearIndependent ℝ b := by
    apply LinearIndependent.of_comp (formState hL.le).toLinearMap
    convert ((orderedState_orthonormal hL 0).comp Fin.val Fin.val_injective).linearIndependent using 1
    funext i
    exact (orderedGradient_spec hL 0 i.val).1
  let P : RayleighTrial hL.le (j+1) := {
    space := E
    finite := FiniteDimensional.span_of_finite ℝ (finite_range b)
    dimension := by simpa [E] using finrank_span_eq_card hi
    normalized := ⟨b i₀,Submodule.subset_span ⟨i₀,rfl⟩,by
      change ‖formState hL.le (orderedGradient hL 0 i₀.val)‖ = 1
      rw [(orderedGradient_spec hL 0 i₀.val).1,(orderedState_spec hL 0 i₀.val).2.1]⟩ }
  rw [orderedValue_eq_minMax]
  apply csInf_le (capsBoundedBelow hL.le (j+1) (r • testState ψ))
  refine ⟨P,?_⟩
  intro d hd h1
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show d ∈ E from hd)
  change W c = d at hc
  have hnorm : c ∈ S := by change ‖formState hL.le (W c)‖ = 1; rwa [hc]
  have order := hmin hnorm
  have num := trialEnergy hL j c
  change dirichletForm 0 (W c) ≤ orderedValue hL 0 j * ‖V c‖^2 at num
  change ‖V c‖ = 1 at hnorm
  rw [hnorm,one_pow,mul_one] at num
  obtain ⟨F,hF,_⟩ := potentialFunctional (formState_dirichlet d)
  have hmass : F (testState ψ) = m c := by rw [hF]; change _ = potentialEnergy _ (formState hL.le (W c)); rw [hc]
  rw [hc] at num
  simp only [dirichletForm,← hF,map_zero,sub_zero] at num
  rw [dirichletForm,← hF,map_smul,smul_eq_mul,hmass]
  linarith [mul_le_mul_of_nonneg_left order hr.le]

end KdVFull.Static
