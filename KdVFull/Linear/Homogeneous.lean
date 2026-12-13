module
public import KdVFull.Linear.Yosida
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
noncomputable section
open Set NormedSpace Filter KdV
open scoped Topology RealInnerProductSpace
namespace KdVFull.Linear

/-- Uniform comparison on the actual domain of the differential operator. -/
theorem PositiveFamily.yosida_comparison {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) {x f : IntervalL2 L} (hg : OperatorGraph L x f) :
    ‖R.yosidaEvolution r t x - R.yosidaEvolution s t x‖^2 ≤
      4*(r⁻¹+s⁻¹)*‖f‖^2*t := by
  let z := fun a τ => R.yosidaEvolution a τ x
  let v := fun a τ => R.yosida a (z a τ)
  let C := 4*(r⁻¹+s⁻¹)*‖f‖^2
  let E := fun τ => ‖z r τ-z s τ‖^2
  have der (τ : ℝ) : HasDerivAt E (2*⟪z r τ-z s τ,-v r τ-(-v s τ)⟫) τ :=
    ((R.yosida_deriv r τ _).sub (R.yosida_deriv s τ _)).norm_sq
  have upper (τ : ℝ) (hτ : 0 ≤ τ) : 2*⟪z r τ-z s τ,-v r τ-(-v s τ)⟫ ≤ C := by
    let U := v r τ
    let V := v s τ
    let Z := z r τ-z s τ
    let W := r⁻¹ • U-s⁻¹ • V
    have hmon := (physical_maximal_accretive hL).1 (R.pair hr (z r τ)) (R.pair hs (z s τ))
    have hm : 0 ≤ ⟪U-V,Z-W⟫ := by
      convert hmon using 2
      dsimp [U,V,Z,W,v]
      abel
    rw [inner_sub_right] at hm
    have hlow := real_inner_le_norm (-(U-V)) W
    rw [inner_neg_left,norm_neg] at hlow
    have hu := R.yosida_velocity hL hr hτ hg
    have hv := R.yosida_velocity hL hs hτ hg
    change ‖U‖ ≤ ‖f‖ at hu
    change ‖V‖ ≤ ‖f‖ at hv
    have hd : ‖U-V‖ ≤ 2*‖f‖ := by linarith [norm_sub_le U V]
    have hw : ‖W‖ ≤ (r⁻¹+s⁻¹)*‖f‖ := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le),add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr.le))
        (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hs.le))
    have hprod := mul_le_mul hd hw (norm_nonneg _) (by positivity)
    change 2*⟪Z,-U-(-V)⟫ ≤ C
    rw [show -U-(-V) = -(U-V) by abel,inner_neg_right,real_inner_comm]
    dsimp [C]
    nlinarith only [hm,hlow,hprod]
  have hD (τ : ℝ) := (der τ).sub ((hasDerivAt_id τ).const_mul C)
  have hmono : AntitoneOn (fun τ => E τ-C*τ) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun τ _ => (hD τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hD τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [(hD τ).deriv]
    have := upper τ (interior_subset hτ)
    simpa using sub_nonpos.mpr this
  have H := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hz : E 0 = 0 := by simp [E,z,yosidaEvolution]
  dsimp only at H
  rw [hz,mul_zero,sub_zero] at H
  exact sub_nonpos.mp H


def PositiveFamily.approxOrbit {L : ℝ} (R : PositiveFamily L) (x : IntervalL2 L) (n : ℕ) (t : ℝ) :=
  R.yosidaEvolution ((n:ℝ)+1) t x

theorem PositiveFamily.core_uniform_cauchy {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (_hT : 0 ≤ T) {x f : IntervalL2 L} (hg : OperatorGraph L x f) : UniformCauchySeqOn (R.approxOrbit x) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  let C := 8*‖f‖^2*T
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε^2)
  have hn : 0 < (N:ℝ)+1 := by positivity
  have hfrac : C/((N:ℝ)+1) < ε^2 := by
    apply (div_lt_iff₀ hn).mpr
    have := (div_lt_iff₀ (sq_pos_of_pos he)).mp hN
    nlinarith [sq_pos_of_pos he]
  refine ⟨N,?_⟩
  intro m hm n hn' t ht
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  calc
    _ ≤ 4*((((m:ℝ)+1)⁻¹)+(((n:ℝ)+1)⁻¹))*‖f‖^2*t :=
      R.yosida_comparison hL (by positivity) (by positivity) ht.1 hg
    _ ≤ 4*((((N:ℝ)+1)⁻¹)+(((N:ℝ)+1)⁻¹))*‖f‖^2*T := by
      gcongr <;> first | exact ht.1 | exact ht.2
    _ = C/((N:ℝ)+1) := by unfold C; ring
    _ < ε^2 := hfrac

theorem PositiveFamily.approx_lipschitz {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : IntervalL2 L) :
    dist (R.approxOrbit x n t) (R.approxOrbit y n t) ≤ dist x y := by
  unfold approxOrbit
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact R.yosida_contraction hL (by positivity) ht _

theorem PositiveFamily.uniform_cauchy {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (x : IntervalL2 L) : UniformCauchySeqOn (R.approxOrbit x) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  obtain ⟨y,⟨ψ,hψ⟩,hxy⟩ := (smoothControls_dense L).exists_dist_lt x (by linarith : 0 < ε/4)
  have heq : y = testState ψ := MeasureTheory.Lp.ext (hψ.trans (smooth_memLp ψ).coeFn_toLp.symm)
  have hgraph := test_in_operatorGraph ψ
  have hcore : OperatorGraph L y (testState (testKdV ψ)) := heq ▸ hgraph
  have hcy : UniformCauchySeqOn (R.approxOrbit y) atTop (Icc 0 T) := R.core_uniform_cauchy hL hT hcore
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcy (ε/2) (by linarith)
  refine ⟨N,?_⟩
  intro m hm n hn t ht
  have h₁ := R.approx_lipschitz hL m ht.1 x y
  have h₂ := R.approx_lipschitz hL n ht.1 y x
  rw [dist_comm y x] at h₂
  exact (dist_triangle4 _ (R.approxOrbit y m t) (R.approxOrbit y n t) _).trans_lt (by
    linarith [hN m hm n hn t ht])

/-- Strong limit of the Yosida evolutions of the differential operator. -/
def PositiveFamily.homogeneous {L : ℝ} (R : PositiveFamily L) (t : ℝ) (x : IntervalL2 L) :=
  limUnder atTop (fun n => R.approxOrbit x n t)

theorem PositiveFamily.homogeneous_uniform {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (x : IntervalL2 L) :
    TendstoUniformlyOn (R.approxOrbit x) (fun t => R.homogeneous t x) atTop (Icc 0 T) := by
  have H := R.uniform_cauchy hL hT x
  exact H.tendstoUniformlyOn_of_tendsto fun _ ht => (H.cauchySeq ht).tendsto_limUnder

theorem PositiveFamily.homogeneous_continuous {L T : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (hT : 0 ≤ T) (x : IntervalL2 L) : ContinuousOn (fun t => R.homogeneous t x) (Icc 0 T) :=
  (R.homogeneous_uniform hL hT x).continuousOn (Frequently.of_forall fun n t _ =>
    (R.yosida_deriv ((n:ℝ)+1) t x).continuousAt.continuousWithinAt)

theorem PositiveFamily.tendsto_homogeneous {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {t : ℝ} (ht : 0 ≤ t) (x : IntervalL2 L) :
    Tendsto (fun n => R.approxOrbit x n t) atTop (𝓝 (R.homogeneous t x)) :=
  (R.homogeneous_uniform hL ht x).tendsto_at ⟨ht,le_rfl⟩

theorem PositiveFamily.homogeneous_zero {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    (x : IntervalL2 L) : R.homogeneous 0 x = x := by
  apply tendsto_nhds_unique (R.tendsto_homogeneous hL le_rfl x)
  simp [approxOrbit,yosidaEvolution]

theorem PositiveFamily.homogeneous_contraction {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {t : ℝ} (ht : 0 ≤ t) (x : IntervalL2 L) : ‖R.homogeneous t x‖ ≤ ‖x‖ :=
  le_of_tendsto (R.tendsto_homogeneous hL ht x).norm (Eventually.of_forall fun n =>
    R.yosida_contraction hL (show 0 < (n:ℝ)+1 by positivity) ht x)

theorem PositiveFamily.homogeneous_add_time {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : IntervalL2 L) :
    R.homogeneous (s+t) x = R.homogeneous s (R.homogeneous t x) := by
  let y := R.homogeneous t x
  have law (n : ℕ) : R.approxOrbit x n (s+t) = R.approxOrbit (R.approxOrbit x n t) n s := by
    unfold approxOrbit yosidaEvolution
    rw [add_smul s t (-R.yosida ((n:ℝ)+1)),NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)]
    · rfl
    · apply Commute.symm
      change t • (-R.yosida _) * (s • (-R.yosida _)) = s • (-R.yosida _) * (t • (-R.yosida _))
      apply ContinuousLinearMap.ext
      intro u
      simp [smul_smul,mul_comm]
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (IntervalL2 L →L[ℝ] IntervalL2 L)]
      exact edist_lt_top _ _
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (IntervalL2 L →L[ℝ] IntervalL2 L)]
      exact edist_lt_top _ _
  apply tendsto_nhds_unique (R.tendsto_homogeneous hL (add_nonneg hs ht) x)
  apply (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  have h₁ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hL ht x) (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hL hs y) (ε/2) (half_pos hε)
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [law]
  have h := R.approx_lipschitz hL n hs (R.approxOrbit x n t) y
  change dist (R.approxOrbit x n t) y < ε/2 at h₁
  exact (dist_triangle _ (R.approxOrbit y n s) _).trans_lt (by linarith)

def PositiveFamily.solutionOperator {L : ℝ} (hL : 0 < L) (R : PositiveFamily L)
    {t : ℝ} (ht : 0 ≤ t) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := R.homogeneous t
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (R.tendsto_homogeneous hL ht (x+y))
        simpa [approxOrbit] using (R.tendsto_homogeneous hL ht x).add (R.tendsto_homogeneous hL ht y)
      map_smul' := by
        intro c x
        apply tendsto_nhds_unique (R.tendsto_homogeneous hL ht (c • x))
        simpa [approxOrbit] using (R.tendsto_homogeneous hL ht x).const_smul c }
    1 (fun x => (R.homogeneous_contraction hL ht x).trans_eq (one_mul _).symm)


end KdVFull.Linear
