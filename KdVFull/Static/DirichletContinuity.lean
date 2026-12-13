module

public import KdVFull.Static.DirichletMinMax
public import KdVFull.Static.DirichletTrace
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section
noncomputable section
open KdV MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace KdVFull.Static

private theorem shiftedGradientTransfer {L : ℝ} (hL : 0 < L) (a b : IntervalL2 L) (j : ℕ) :
    let d := orderedGradient hL a j
    let u := orderedState hL a j
    let f := (orderedValue hL a j+dirichletShift b) • u + potentialTimesState hL.le (a-b) d
    d = dirichletSolutionGradient hL.le b f := by
  dsimp only
  apply dirichletResolvent_unique
  intro v
  let d := orderedGradient hL a j
  let u := orderedState hL a j
  have hd : formState hL.le d = u := (orderedGradient_spec hL a j).1
  have hp : potentialTimesState hL.le (a-b) d =
      potentialTimesState hL.le a d - potentialTimesState hL.le b d := (spatialProductCLM hL.le d.val).map_sub a b
  have H := (orderedGradient_spec hL a j).2 v
  rw [shiftedBilinear_apply] at H ⊢
  change ⟪d,v⟫ - _ + dirichletShift a * ⟪formState hL.le d,_⟫ = _ at H
  change ⟪d,v⟫ - _ + dirichletShift b * ⟪formState hL.le d,_⟫ = ⟪_ + potentialTimesState hL.le (a-b) d,_⟫
  rw [hd] at H ⊢
  rw [hp,inner_add_left,real_inner_smul_left,inner_sub_left]
  linarith

private theorem potentialPairContinuous {L : ℝ} (hL : 0 ≤ L) :
    Continuous (fun z : FormDomain hL × IntervalL2 L => potentialTimesState hL z.2 z.1) :=
  ((spatialProductCLM hL).continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_snd

/-- The ordered weak jets depend continuously on a in the actual H² norm,
expressed as the product of the three interval L² norms. -/
theorem orderedJetContinuous {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Continuous (fun a : IntervalL2 L => (orderedState hL a j,orderedGradient hL a j,orderedSecond hL a j)) := by
  rw [continuous_iff_continuousAt]
  intro b
  apply tendsto_of_subseq_tendsto
  intro A hA
  let d := fun n => orderedGradient hL (A n) j
  let u := fun n => orderedState hL (A n) j
  let ell := fun n => orderedValue hL (A n) j
  let e := orderedValue hL b j
  have he : Tendsto ell atTop (𝓝 e) := (orderedValueContinuous hL j).continuousAt.tendsto.comp hA
  have hs : Continuous (fun a : IntervalL2 L => dirichletShift a) := by unfold dirichletShift; fun_prop
  have hsc := hs.continuousAt.tendsto.comp hA
  have hcut : Tendsto (fun n => 2*(ell n+dirichletShift (A n))+1) atTop
      (𝓝 (2*(e+dirichletShift b)+1)) := ((he.add hsc).const_mul 2).add_const 1
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hcut).exists_norm_le
  have hbound (n : ℕ) : ‖(d n).val‖ ≤ C := by
    obtain ⟨g,hg,hg'⟩ := eigenGradientCutoff hL (orderedState_spec hL (A n) j).1
      (orderedState_spec hL (A n) j).2.1 le_rfl
    have hgd : d n = g := formState_injective hL ((orderedGradient_spec hL (A n) j).1.trans hg.symm)
    change ‖d n‖ ≤ C
    rw [hgd]
    exact (hg'.trans (le_abs_self _)).trans (hC _ ⟨n,rfl⟩)
  obtain ⟨K,hK,hmem⟩ := (formStateCompact hL.le).image_closedBall_subset_compact C
  have hin (n : ℕ) : u n ∈ K := hmem ⟨d n,mem_closedBall_zero_iff.mpr (hbound n),
    (orderedGradient_spec hL (A n) j).1⟩
  obtain ⟨v,_,k,hk,hv⟩ := hK.tendsto_subseq hin
  let Ak := fun n => A (k n)
  have hAk : Tendsto Ak atTop (𝓝 b) := hA.comp hk.tendsto_atTop
  have hek := he.comp hk.tendsto_atTop
  let dk := fun n => d (k n)
  let uk := fun n => u (k n)
  have hv' : Tendsto uk atTop (𝓝 v) := hv
  have hsmall : Tendsto (fun n => potentialTimesState hL.le (Ak n-b) (dk n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => Real.sqrt L*C*‖Ak n-b‖) atTop (𝓝 0) := by
      simpa using ((hAk.sub_const b).norm.const_mul (Real.sqrt L*C))
    apply squeeze_zero_norm _ ht
    intro n
    apply (primitiveProduct_bound hL.le (dk n).val (Ak n-b)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound (k n)) (Real.sqrt_nonneg _)) (norm_nonneg _)
  let F := (e+dirichletShift b) • v
  let g := dirichletSolutionGradient hL.le b F
  have hg : Tendsto dk atTop (𝓝 g) := by
    have ht := ((hek.add_const (dirichletShift b)).smul hv').add hsmall
    rw [add_zero] at ht
    exact ((dirichletSolutionGradient hL.le b).continuous.continuousAt.tendsto.comp ht).congr
      (fun n => (shiftedGradientTransfer hL (Ak n) b j).symm)
  have hgv : formState hL.le g = v := by
    have ht := (formState hL.le).continuous.continuousAt.tendsto.comp hg
    exact tendsto_nhds_unique (ht.congr (fun n => (orderedGradient_spec hL (Ak n) j).1)) hv'
  have huv : dirichletOperatorGraph hL.le b v (e • v) := by
    rw [dirichletOperatorGraph_iff hL,← add_smul]
    exact hgv.symm
  let q := -(e • v)-potentialTimesState hL.le b g
  have hp := (potentialPairContinuous hL.le).continuousAt.tendsto.comp (hg.prodMk_nhds hAk)
  have hq : Tendsto (fun n => orderedSecond hL (Ak n) j) atTop (𝓝 q) := (hek.smul hv').neg.sub hp
  have hn : ‖v‖ = 1 := tendsto_nhds_unique hv'.norm
    (tendsto_const_nhds.congr (fun n => (orderedState_spec hL (Ak n) j).2.1.symm))
  have hv0 : v ≠ 0 := by intro hh; rw [hh,norm_zero] at hn; exact zero_ne_one hn
  have hsign : 0 ≤ leftSlopeCLM hL.le q := ge_of_tendsto
    ((leftSlopeCLM hL.le).continuous.continuousAt.tendsto.comp hq)
    (.of_forall (fun n => (orderedLeftSlope_pos hL (Ak n) j).le))
  obtain ⟨P⟩ := existsDirichletEigenProfile hL b v e huv
  have hqa : ∀ᵐ x ∂intervalMeasure L, q x = -(b x+e)*P.value x := by
    filter_upwards [Lp.coeFn_sub (-(e • v)) (potentialTimesState hL.le b g),
      Lp.coeFn_neg (e • v),Lp.coeFn_smul e v,potentialTimesState_ae hL.le b g,P.represents]
      with x ht ht' hm hp' hpx
    change (-(e • v)-potentialTimesState hL.le b g : IntervalL2 L) x = _
    rw [ht,Pi.sub_apply,ht',Pi.neg_apply,hm,Pi.smul_apply,smul_eq_mul,hp',hgv,hpx]
    ring
  have htrace := (profileSlopeFormula hL P hqa).1
  have hpos : 0 < deriv P.value 0 := by
    rw [(P.derivative 0).deriv]
    exact lt_of_le_of_ne (htrace.symm ▸ hsign) (P.slope_ne_zero hL hv0).symm
  have hvb : v = orderedState hL b j := (orderedEigenfunction hL b j).unique
    ⟨huv,hn,P,hpos⟩ (orderedState_spec hL b j)
  have hgb : g = orderedGradient hL b j := formState_injective hL
    ((hgv.trans hvb).trans (orderedGradient_spec hL b j).1.symm)
  have hqb : q = orderedSecond hL b j := by unfold q orderedSecond; rw [hvb,hgb]
  refine ⟨k,?_⟩
  change Tendsto (fun n => (uk n,dk n,orderedSecond hL (Ak n) j)) atTop
    (𝓝 (orderedState hL b j,orderedGradient hL b j,orderedSecond hL b j))
  rw [← hvb,← hgb,← hqb]
  exact hv'.prodMk_nhds (hg.prodMk_nhds hq)

def orderedValueProfile {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : OnSegment L ℝ :=
  primitiveProfileCLM hL.le (orderedGradient hL a j).val

def orderedSlopeProfile {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ) : OnSegment L ℝ :=
  leftSlopeCLM hL.le (orderedSecond hL a j) • (1 : OnSegment L ℝ) +
    primitiveProfileCLM hL.le (orderedSecond hL a j)

/-- Identification of both uniform-norm profiles with the value and literal
first derivative of the normalized C¹ representative, including the endpoints. -/
theorem orderedProfiles_identified {L : ℝ} (hL : 0 < L) (a : IntervalL2 L) (j : ℕ)
    (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j)) (x : Icc (0:ℝ) L) :
    orderedValueProfile hL a j x = P.value x ∧ orderedSlopeProfile hL a j x = deriv P.value x := by
  let V := orderedValueProfile hL a j
  have he : profileToLp hL.le V = orderedState hL a j := (orderedGradient_spec hL a j).1
  have hae := profileToLp_ae hL.le V
  rw [he] at hae
  have hc : Continuous (flattenProfile hL.le V) := V.continuous.comp continuous_projIcc
  have hP := interval_trace_unique hL (hae.symm.trans P.represents) hc.continuousOn
    (P.valueAC.continuousOn.mono (by rw [uIcc_of_le hL.le]))
  have hq : ∀ᵐ t ∂intervalMeasure L, orderedSecond hL a j t =
      -(a t+orderedValue hL a j)*P.value t := by
    filter_upwards [orderedSecond_ae hL a j,P.represents] with t ht hv
    rwa [← hv]
  constructor
  · have hh := hP x.property
    simpa only [flattenProfile,projIcc_of_mem hL.le x.property] using hh
  · rw [(P.derivative x).deriv,(profileSlopeFormula hL P hq).2 x]
    simp [orderedSlopeProfile]

/-- Continuity into C¹ on the closed interval, in uniform norms on value
and slope. -/
theorem orderedProfilesContinuous {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Continuous (fun a : IntervalL2 L => (orderedValueProfile hL a j,orderedSlopeProfile hL a j)) := by
  have H := orderedJetContinuous hL j
  have g := (primitiveProfileCLM hL.le).continuous.comp (continuous_subtype_val.comp H.snd.fst)
  have q := H.snd.snd
  exact g.prodMk ((((leftSlopeCLM hL.le).continuous.comp q).smul (continuous_const (y := (1 : OnSegment L ℝ)))).add
    ((primitiveProfileCLM hL.le).continuous.comp q))

/-- Uniform H² bound on every bounded L² potential ball. -/
theorem orderedH2BoundOnBall {L : ℝ} (hL : 0 < L) (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ a : IntervalL2 L, ‖a‖ ≤ R →
      ‖orderedState hL a j‖+‖(orderedGradient hL a j).val‖+‖orderedSecond hL a j‖ ≤ C := by
  obtain ⟨K,hK,HK⟩ := orderedValueLipschitz hL j hR
  let E := |orderedValue hL 0 j| + K*R
  have hE : 0 ≤ E := add_nonneg (abs_nonneg _) (mul_nonneg hK hR)
  let D := 2*(E+(1+L*R^2/2))+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 1+D+E+Real.sqrt L*D*R
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha
  have heigen : |orderedValue hL a j| ≤ E := by
    have h := HK a 0 ha (by simpa using hR)
    rw [sub_zero] at h
    have hh := abs_sub_abs_le_abs_sub (orderedValue hL a j) (orderedValue hL 0 j)
    dsimp [E]
    linarith [mul_le_mul_of_nonneg_left ha hK]
  have hs : dirichletShift a ≤ 1+L*R^2/2 := by
    unfold dirichletShift
    gcongr
  let u := orderedState hL a j
  let d := orderedGradient hL a j
  have hn : ‖u‖ = 1 := (orderedState_spec hL a j).2.1
  obtain ⟨w,hw',hw⟩ := eigenGradientCutoff hL (orderedState_spec hL a j).1 hn
    ((le_abs_self _).trans heigen)
  have hdw : d = w := formState_injective hL ((orderedGradient_spec hL a j).1.trans hw'.symm)
  have hd : ‖d.val‖ ≤ D := by
    change ‖d‖ ≤ D
    rw [hdw]
    change ‖w‖ ≤ 2*(E+(1+L*R^2/2))+1
    linarith
  have hpot := primitiveProduct_bound hL.le d.val a
  change ‖potentialTimesState hL.le a d‖ ≤ _ at hpot
  have hs2 : ‖orderedSecond hL a j‖ ≤ E+Real.sqrt L*D*R := by
    unfold orderedSecond
    apply (norm_sub_le _ _).trans
    change ‖-(orderedValue hL a j • u)‖ + ‖potentialTimesState hL.le a d‖ ≤ _
    rw [norm_neg,norm_smul,Real.norm_eq_abs,hn,mul_one]
    exact add_le_add heigen (hpot.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
      ha (norm_nonneg a) (mul_nonneg (Real.sqrt_nonneg _) hD)))
  change ‖u‖+‖d.val‖+‖orderedSecond hL a j‖ ≤ C
  rw [hn]
  dsimp [C]
  linarith

end KdVFull.Static
