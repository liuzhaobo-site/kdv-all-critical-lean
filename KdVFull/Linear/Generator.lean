module
public import KdVFull.Linear.Homogeneous
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open Set Filter KdV MeasureTheory
open scoped Topology RealInnerProductSpace
namespace KdVFull.Linear

theorem PositiveFamily.scaled_bound {L : ℝ} (R : PositiveFamily L) {r : ℝ} (hr : 0 < r)
    (x : IntervalL2 L) : ‖r • R.R r x‖ ≤ ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  calc
    _ ≤ r*(r⁻¹*‖x‖) := by gcongr; exact ((R.R r).le_opNorm x).trans (by gcongr; exact R.bound hr)
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem PositiveFamily.scaled_tendsto {L : ℝ} (R : PositiveFamily L) (x : IntervalL2 L) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) • R.R ((n:ℝ)+1) x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,⟨ψ,hψ⟩,hxy⟩ := (smoothControls_dense L).exists_dist_lt x (by linarith : 0 < ε/4)
  have eq : y = testState ψ := Lp.ext (hψ.trans (smooth_memLp ψ).coeFn_toLp.symm)
  let f := testState (testKdV ψ)
  have hg : OperatorGraph L y f := eq ▸ test_in_operatorGraph ψ
  obtain ⟨N,hN⟩ := exists_nat_gt (2*‖f‖/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  let r := (n:ℝ)+1
  have hr : 0 < r := by dsimp [r]; positivity
  have a := R.yosida_bound hg hr
  change ‖r • (y-r • R.R r y)‖ ≤ ‖f‖ at a
  rw [norm_smul,Real.norm_of_nonneg hr.le] at a
  have s : dist (r • R.R r y) y < ε/2 := by
    rw [dist_comm,dist_eq_norm]
    apply (lt_div_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hne := (div_lt_iff₀ he).mp hN
    have e : 2*‖f‖ < ε*r := by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right hn' he.le]
    nlinarith [mul_le_mul_of_nonneg_left a (by norm_num : 0 ≤ (2:ℝ))]
  have b := R.scaled_bound hr (x-y)
  rw [map_sub,smul_sub] at b
  rw [← dist_eq_norm,← dist_eq_norm] at b
  change dist (r • R.R r x) x < ε
  have := dist_triangle4 (r • R.R r x) (r • R.R r y) y x
  rw [dist_comm y x] at this
  linarith

theorem PositiveFamily.homogeneous_integral {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {t : ℝ} (ht : 0 ≤ t) {x f : IntervalL2 L} (hg : OperatorGraph L x f) :
    R.homogeneous t x - x = -(∫ τ in (0:ℝ)..t, R.homogeneous τ f) := by
  let V := fun (n : ℕ) τ => R.approxOrbit (R.yosida ((n:ℝ)+1) x) n τ
  have hvel (n : ℕ) (τ : ℝ) : HasDerivAt (R.approxOrbit x n) (-V n τ) τ := by
    let B := R.yosida ((n:ℝ)+1)
    let S := R.yosidaEvolution ((n:ℝ)+1) τ
    have hd := (hasDerivAt_exp_smul_const (-B) τ).clm_apply (hasDerivAt_const τ x)
    change HasDerivAt (fun t => R.yosidaEvolution ((n:ℝ)+1) t x) (-V n τ) τ
    simpa [V,approxOrbit,yosidaEvolution,B] using hd
  have hV (n : ℕ) : Continuous (V n) := continuous_iff_continuousAt.mpr
    (fun τ => (R.yosida_deriv ((n:ℝ)+1) τ _).continuousAt)
  have hft (n : ℕ) : R.approxOrbit x n t - x = -(∫ τ in (0:ℝ)..t, V n τ) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (fun τ _ => hvel n τ) ((hV n).neg.intervalIntegrable _ _)
    simpa [approxOrbit,yosidaEvolution,intervalIntegral.integral_neg] using H.symm
  have hnorm (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : ‖V n τ‖ ≤ ‖f‖ := by
    apply (R.yosida_contraction hL (show 0 < (n:ℝ)+1 by positivity) hτ _).trans
    exact R.yosida_bound hg (by positivity)
  have hlim {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun n => V n τ) atTop (𝓝 (R.homogeneous τ f)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h₁ := Metric.tendsto_nhds.mp (R.scaled_tendsto f) (ε/2) (half_pos he)
    have h₂ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hL hτ f) (ε/2) (half_pos he)
    filter_upwards [h₁,h₂] with n h₁ h₂
    have hb := R.approx_lipschitz hL n hτ (R.yosida ((n:ℝ)+1) x) f
    change dist (V n τ) (R.approxOrbit f n τ) ≤ _ at hb
    rw [R.yosida_on_graph hg (by positivity)] at hb
    exact (dist_triangle _ (R.approxOrbit f n τ) _).trans_lt (by linarith)
  have hI : Tendsto (fun n => ∫ τ in (0:ℝ)..t, V n τ) atTop (𝓝 (∫ τ in (0:ℝ)..t, R.homogeneous τ f)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => ‖f‖)
    · exact Eventually.of_forall fun n => (hV n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => hnorm n ((uIoc_of_le ht ▸ hτ).1.le)
    · exact continuous_const.intervalIntegrable _ _
    · exact Eventually.of_forall fun τ hτ => hlim ((uIoc_of_le ht ▸ hτ).1.le)
  apply tendsto_nhds_unique ((R.tendsto_homogeneous hL ht x).sub_const x)
  exact hI.neg.congr (fun n => (hft n).symm)


theorem PositiveFamily.homogeneous_derivative {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) {x f : IntervalL2 L} (hx : OperatorGraph L x f) :
    HasDerivWithinAt (fun τ => R.homogeneous τ x) (-(R.homogeneous t f)) (Icc 0 T) t := by
  let g := fun u => R.homogeneous (projIcc 0 T hT u) f
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp
    (R.homogeneous_continuous hL hT f)).comp continuous_projIcc
  have hder := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
    (hg.intervalIntegrable 0 t) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have agree {u : ℝ} (hu : u ∈ Icc 0 T) : g u = R.homogeneous u f := by
    simp [g,projIcc_of_mem hT hu]
  rw [agree ht] at hder
  have H := hder.neg.add_const x
  apply H.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  have hi := R.homogeneous_integral hL hu.1 hx
  have eqi : (∫ τ in (0:ℝ)..u, g τ) = ∫ τ in (0:ℝ)..u, R.homogeneous τ f :=
    intervalIntegral.integral_congr (fun τ hτ => agree ((Icc_subset_Icc_right hu.2) (uIcc_of_le hu.1 ▸ hτ)))
  change R.homogeneous u x = -(∫ τ in (0:ℝ)..u, g τ) + x
  rw [eqi]
  exact eq_add_of_sub_eq hi


/-- The generator of the constructed contraction semigroup is precisely
minus the physical third-order graph, with both graph inclusions proved. -/
theorem PositiveFamily.generator_iff {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (x f : IntervalL2 L) : OperatorGraph L x f ↔
    HasDerivWithinAt (fun t => R.homogeneous t x) (-f) (Icc (0:ℝ) 1) 0 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have forward {y g : IntervalL2 L} (hg : OperatorGraph L y g) :
      HasDerivWithinAt (fun t => R.homogeneous t y) (-g) (Icc (0:ℝ) 1) 0 := by
    simpa only [R.homogeneous_zero hL] using R.homogeneous_derivative hL zero_le_one h₀ hg
  refine ⟨forward,?_⟩
  intro d
  let y := R.R 1 (x+f)
  let g := (x+f)-y
  have gy : OperatorGraph L y g := (R.graph zero_lt_one _ _).mpr (by simp [g,y])
  let energy := fun t => ‖R.homogeneous t x-R.homogeneous t y‖^2
  have de := (d.sub (forward gy)).norm_sq
  simp only [Pi.sub_apply] at de
  have mono : AntitoneOn energy (Icc (0:ℝ) 1) := by
    intro a ha b hb hab
    have hp := sub_nonneg.mpr hab
    have eq (w : IntervalL2 L) :
        R.homogeneous b w = R.solutionOperator hL hp (R.homogeneous a w) := by
      change R.homogeneous b w = R.homogeneous (b-a) (R.homogeneous a w)
      rw [← R.homogeneous_add_time hL hp ha.1,sub_add_cancel]
    dsimp only [energy]
    rw [eq x,eq y,← map_sub]
    gcongr
    exact R.homogeneous_contraction hL hp _
  have h := mono.derivWithin_nonpos (x := 0)
  change derivWithin (fun t => ‖R.homogeneous t x-R.homogeneous t y‖^2) _ 0 ≤ 0 at h
  rw [de.derivWithin (uniqueDiffOn_Icc zero_lt_one _ h₀),R.homogeneous_zero hL,
    R.homogeneous_zero hL] at h
  have e : -f-(-g)=x-y := by dsimp [g]; abel
  rw [e,real_inner_self_eq_norm_sq] at h
  have eu : x=y := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x-y‖]))
  apply (R.graph zero_lt_one _ _).mpr
  simpa [y] using eu

theorem PositiveFamily.evolved_graph {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {x f : IntervalL2 L} (hg : OperatorGraph L x f) {t : ℝ} (ht : 0 ≤ t) :
    OperatorGraph L (R.homogeneous t x) (R.homogeneous t f) := by
  apply (R.generator_iff hL _ _).mpr
  have d := (R.solutionOperator hL ht).hasFDerivAt.comp_hasDerivWithinAt 0 ((R.generator_iff hL x f).mp hg)
  rw [map_neg] at d
  apply d.congr_of_mem _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  intro s hs
  change R.homogeneous s (R.homogeneous t x) = R.homogeneous t (R.homogeneous s x)
  rw [← R.homogeneous_add_time hL hs.1 ht,add_comm, R.homogeneous_add_time hL ht hs.1]

end KdVFull.Linear
