module
public import KdVFull.Linear.Generator
public import KdV.Control.NeumannLifting

@[expose] public section
noncomputable section
open Set Filter MeasureTheory KdV
open scoped Topology
namespace KdVFull.Linear
def PositiveFamily.orbitExtension {L T : ℝ} (R : PositiveFamily L) (hT : 0 ≤ T)
    (f : IntervalL2 L) (τ : ℝ) := R.homogeneous (projIcc 0 T hT τ) f

theorem PositiveFamily.orbitExtension_cont {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (f : IntervalL2 L) : Continuous (R.orbitExtension hT f) :=
  (continuousOn_iff_continuous_domRestrict.mp (R.homogeneous_continuous hL hT f)).comp continuous_projIcc

theorem PositiveFamily.orbitExtension_eq {L T : ℝ} (R : PositiveFamily L) (hT : 0 ≤ T)
    (f : IntervalL2 L) {τ : ℝ} (hτ : τ ∈ Icc 0 T) : R.orbitExtension hT f τ = R.homogeneous τ f := by
  simp [orbitExtension,projIcc_of_mem hT hτ]

/-- For temporal test functions supported in (0,T), this fixed-interval
convolution is the causal Duhamel integral with zero initial state. -/
def PositiveFamily.forcedOrbit {L T : ℝ} (R : PositiveFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) (t : ℝ) :=
  ∫ τ in (0:ℝ)..T, a (t-τ) • R.orbitExtension hT f τ

theorem PositiveFamily.forcedOrbit_deriv {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) (t : ℝ) :
    HasDerivAt (R.forcedOrbit hT a f) (R.forcedOrbit hT (testDerivative a) f t) t := by
  let y := R.orbitExtension hT f
  let F := fun s τ => a (s-τ) • y τ
  let D := fun s τ => testDerivative a (s-τ) • y τ
  have hy : Continuous y := R.orbitExtension_cont hL hT f
  have hF (s : ℝ) : Continuous (F s) := (a.contDiff.continuous.comp (continuous_const.sub continuous_id)).smul hy
  have hD : Continuous (Function.uncurry D) :=
    ((testDerivative a).contDiff.continuous.comp (continuous_fst.sub continuous_snd)).smul (hy.comp continuous_snd)
  have ht : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Icc (t-1) (t+1) ×ˢ uIcc 0 T) hD.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) ht (.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable 0 T)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun τ hτ s hs => hC (s,τ) ⟨hs,uIoc_subset_uIcc hτ⟩) intervalIntegrable_const ?_).2
  apply Eventually.of_forall
  intro τ _ s _
  have da := ((a.contDiff.differentiable (by simp) (s-τ)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const τ)).smul_const (y τ)
  simpa [F,D,testDerivative] using da

theorem PositiveFamily.forcedOrbit_initial {L T : ℝ} (R : PositiveFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) : R.forcedOrbit hT a f 0 = 0 := by
  unfold forcedOrbit
  calc
    _ = ∫ _ in (0:ℝ)..T, (0 : IntervalL2 L) := intervalIntegral.integral_congr ?_
    _ = 0 := by simp
  intro τ hτ
  have hn : 0-τ ∉ tsupport a := fun hh =>
    (not_lt_of_ge (by linarith [(uIcc_of_le hT ▸ hτ).1] : 0-τ ≤ 0)) (a.tsupport_subset hh).1
  change a (0-τ) • R.orbitExtension hT f τ = 0
  rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]


/-- Smooth time forcing with any spatial L² profile yields a strong forced
KdV trajectory with the three homogeneous spatial traces. -/
theorem PositiveFamily.forcedOrbit_graph {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L) (hT : 0 ≤ T)
    (a : SmoothInput T) (f : IntervalL2 L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    OperatorGraph L (R.forcedOrbit hT a f t) (a t • f-R.forcedOrbit hT (testDerivative a) f t) := by
  let J := R.R 1
  let z := J f
  have hz : OperatorGraph L z (f-z) := (R.graph zero_lt_one _ _).mpr (by simp [z,J])
  let F := R.orbitExtension hT f
  let G := R.orbitExtension hT z
  let w := fun u => a (t-u)
  let d := fun u => testDerivative a (t-u)
  have hF : Continuous F := R.orbitExtension_cont hL hT f
  have hG : Continuous G := R.orbitExtension_cont hL hT z
  have hw : Continuous w := a.contDiff.continuous.comp (continuous_const.sub continuous_id)
  have hd : Continuous d := (testDerivative a).contDiff.continuous.comp (continuous_const.sub continuous_id)
  have sub (u : ℝ) (hu : u ∈ Icc 0 T) :
      R.homogeneous u (f-z) = F u-G u := by
    rw [show F u = R.homogeneous u f from R.orbitExtension_eq hT _ hu,
      show G u = R.homogeneous u z from R.orbitExtension_eq hT _ hu]
    exact (R.solutionOperator hL hu.1).map_sub f z
  have hg (u : ℝ) (hu : u ∈ Icc 0 T) : G u = J (F u) := by
    have H := (R.graph zero_lt_one _ _).mp (R.evolved_graph hL hz hu.1)
    rw [sub u hu,← R.orbitExtension_eq hT z hu] at H
    simpa [G,J] using H
  have dG (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt G (G u-F u) u := by
    have H := R.homogeneous_derivative hL hT (Ioo_subset_Icc_self hu) hz
    rw [sub u (Ioo_subset_Icc_self hu),neg_sub] at H
    exact (H.congr_of_mem (fun v hv => R.orbitExtension_eq hT _ hv) (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)
  have dw (u : ℝ) : HasDerivAt w (-(d u)) u := by
    have H := (a.contDiff.differentiable (by simp) (t-u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub t)
    simpa [w,d,testDerivative,Function.comp_def,Function.comp_apply] using H
  have dprod (u : ℝ) (hu : u ∈ Ioo 0 T) : HasDerivAt (fun v => w v • G v)
      ((w u • G u-w u • F u)-d u • G u) u := by
    convert (dw u).smul (dG u hu) using 1
    simp [sub_eq_add_neg,add_comm]
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hw.smul hG).continuousOn dprod
    ((((hw.smul hG).sub (hw.smul hF)).sub (hd.smul hG)).intervalIntegrable 0 T)
  have hn : t-T ∉ tsupport a := fun hh => (not_lt_of_ge (sub_nonpos.mpr ht.2)) (a.tsupport_subset hh).1
  have he : w T = 0 := image_eq_zero_of_notMem_tsupport (f := (a : ℝ → ℝ)) hn
  have h₀ : G 0=z := (R.orbitExtension_eq hT z ⟨le_rfl,hT⟩).trans (R.homogeneous_zero hL _)
  change _ = w T • G T-w 0 • G 0 at E
  rw [he,zero_smul,show w 0 = a t by simp [w],h₀,zero_sub,
    intervalIntegral.integral_sub (f := fun u => w u • G u-w u • F u) (g := fun u => d u • G u)
      (((hw.smul hG).sub (hw.smul hF)).intervalIntegrable _ _) ((hd.smul hG).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun u => w u • G u) (g := fun u => w u • F u)
      ((hw.smul hG).intervalIntegrable _ _) ((hw.smul hF).intervalIntegrable _ _)] at E
  have reg (k : ℝ → ℝ) (ck : Continuous k) :
      (∫ u in (0:ℝ)..T, k u • G u) = J (∫ u in (0:ℝ)..T, k u • F u) := by
    calc
      _ = ∫ u in (0:ℝ)..T, J (k u • F u) := intervalIntegral.integral_congr (by
        intro u hu; change k u • G u = J (k u • F u); rw [map_smul,hg u (uIcc_of_le hT ▸ hu)])
      _ = _ := J.intervalIntegral_comp_comm ((ck.smul hF).intervalIntegrable 0 T)
  apply (R.graph zero_lt_one _ _).mpr
  simp only [one_smul,map_add,map_sub,map_smul]
  change (∫ u in (0:ℝ)..T, w u • F u) =
    J (∫ u in (0:ℝ)..T, w u • F u) + (a t • z-J (∫ u in (0:ℝ)..T, d u • F u))
  rw [← reg w hw,← reg d hd]
  linear_combination (norm := abel) -E

def PositiveFamily.initialOrbit {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (ψ : SmoothInput L) : RegularLinearOrbit L T 0 0 where
  val t := R.homogeneous t (testState ψ)
  vel t := -(R.homogeneous t (testState (testKdV ψ)))
  acc t := R.homogeneous t (testState (testKdV (testKdV ψ)))
  time _ ht := R.homogeneous_derivative hL hT ht (test_in_operatorGraph ψ)
  timeVel _ ht := by simpa only [Pi.neg_def,neg_neg] using
    (R.homogeneous_derivative hL hT ht (test_in_operatorGraph (testKdV ψ))).neg
  contAcc := R.homogeneous_continuous hL hT _
  graph _ ht := by simpa using R.evolved_graph hL (test_in_operatorGraph ψ) ht.1
  graphVel t ht := by
    have H := R.evolved_graph hL (test_in_operatorGraph (testKdV ψ)) ht.1
    simpa using operatorGraph_combine hL H H (-1) 0

def PositiveFamily.forcingOrbit {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (a : SmoothInput T) (f : IntervalL2 L) :
    RegularLinearOrbit L T (fun t => a t • f) (fun t => testDerivative a t • f) where
  val := R.forcedOrbit hT a f
  vel := R.forcedOrbit hT (testDerivative a) f
  acc := R.forcedOrbit hT (testDerivative (testDerivative a)) f
  time t _ := (R.forcedOrbit_deriv hL hT a f t).hasDerivWithinAt
  timeVel t _ := (R.forcedOrbit_deriv hL hT _ f t).hasDerivWithinAt
  contAcc t _ := (R.forcedOrbit_deriv hL hT _ f t).continuousAt.continuousWithinAt
  graph _ ht := R.forcedOrbit_graph hL hT _ f ht
  graphVel _ ht := R.forcedOrbit_graph hL hT _ f ht


def PositiveFamily.boundaryCorrection {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (g : SmoothInput T) := (R.forcingOrbit hL hT (testDerivative g) (-(shapeState L))).add
      hL
      (R.forcingOrbit hL hT g (-(slopeState L)))

theorem PositiveFamily.boundaryCorrection_initial {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (g : SmoothInput T) : (R.boundaryCorrection hL hT g).val 0 = 0 := by
  change R.forcedOrbit hT _ _ 0 + R.forcedOrbit hT _ _ 0 = 0
  rw [R.forcedOrbit_initial,R.forcedOrbit_initial,add_zero]


end KdVFull.Linear
