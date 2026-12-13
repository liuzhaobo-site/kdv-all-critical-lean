module
public import KdVFull.Endpoints.StrictClassification
public import KdVFull.Static.InteriorEquation
public import KdVFull.Spectrum.ObservationSolver
public import KdVFull.Linear.Wellposedness

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
namespace KdVFull.Paper

/-- An interior nonnegative bump whose physical L² class is nonzero. -/
theorem positive_test_exists {L : ℝ} (hL : 0 < L) :
    ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧ ∀ x, 0 ≤ ψ x := by
  obtain ⟨g,cs,hc,hs,hm,_⟩ := KdV.Spectrum.normalized_direction hL
    (v := fun _ => (1:ℝ)) continuous_const (by simp [hL.ne'])
  let ψ : SmoothInput L := ⟨fun x => g x*g x,cs.mul cs,hc.mul_right,tsupport_mul_subset_left.trans hs⟩
  refine ⟨ψ,?_,fun x => mul_self_nonneg (g x)⟩
  intro zero
  have ae := (smooth_memLp ψ).coeFn_toLp.symm
  change ⇑ψ =ᵐ[intervalMeasure L] ⇑(testState ψ) at ae
  rw [zero] at ae
  have z := ae.trans (Lp.coeFn_zero ..)
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at hm
  have vi : (∫ x in Ioo 0 L, g x*1) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [z] with x hx
    change g x*g x = 0 at hx
    simp [(mul_self_eq_zero.mp hx)]
  linarith only [vi,hm]

theorem nguyen_to_energy {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {d : NeumannData L T}
    {y : ℝ → IntervalL2 L} (hy : NguyenSolution d y) : EnergySolution L T d.1 d.2 y := by
  obtain ⟨cy,hy,p,hp,hd,hw⟩ := hy
  exact nguyen_recover_traces hL hT d cy hy hp hd hw (-(weakH1Product hL.le hy hp))
    ((weakIdentity_iff_forced_of_h1 hL d hy hp hd).mp hw) (Spectrum.observationResponse hL hT)
    (fun Y _ cv V => Linear.forced_curves_unique hL hT cy cv Y V)

theorem static_control_failures (ob : StaticObstruction) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (st : IsStaticLength L) :
    ¬ Endpoints.unrestrictedNull (Endpoints.nguyenReach L T) ∧
    ¬ Endpoints.unrestrictedFromZero (Endpoints.nguyenReach L T) := by
  obtain ⟨n,hn,rfl⟩ := st
  obtain ⟨_,_,b⟩ := ob n hn
  obtain ⟨ψ,ne,nn⟩ := positive_test_exists hL
  obtain ⟨_,_,r⟩ := b ψ ne nn
  apply Endpoints.unrestricted_failures (ψ := testState ψ)
  intro ρ hr u
  constructor <;> rintro ⟨y,hy,e⟩ <;> have H := nguyen_to_energy hL hT hy
  · exact (r ρ hr T hT y (Static.energySolution_distribution hL hT H)).1 H.2.1 e
  · exact (r ρ hr T hT y (Static.energySolution_distribution hL hT H)).2.1 H.2.1 e

theorem static_rotating_bound (ob : StaticObstruction) {L : ℝ} (st : IsStaticLength L) :
    RotatingBoundAt L := by
  obtain ⟨n,hn,rfl⟩ := st
  let L : ℝ := 2*Real.pi*n
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨C,hC,b⟩ := ob n hn
  obtain ⟨ψ,ne,nn⟩ := positive_test_exists hL
  obtain ⟨c,hc,r⟩ := b ψ ne nn
  let F := Linear.uniform_neumann hL
  let d := min F.radius (1/(2*F.dataBound+1))
  have fk := F.data_nonneg
  have hd : 0 < d := lt_min F.radius_pos (by positivity)
  have small (x : ℝ) (hx : x ≤ d) : 2*F.dataBound*x ≤ 1 := by
    have e := (le_div_iff₀ (by positivity : 0<2*F.dataBound+1)).mp (hx.trans (min_le_right ..))
    by_cases hp : 0 ≤ x
    · linarith only [e,hp]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hp)).trans zero_le_one
  refine ⟨1,d,d/(‖testState ψ‖+1),c*Real.exp (-C),zero_lt_one,hd,
    div_pos hd (by positivity),mul_pos hc (Real.exp_pos _),ψ,ne,?_⟩
  intro T hT hs ρ hρ hr u hu
  let data : NeumannData L T := (ρ • testState ψ,u)
  have hfirst : ‖ρ • testState ψ‖ ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    have p := (lt_div_iff₀ (by positivity : 0<‖testState ψ‖+1)).mp hr
    linarith only [p,hρ]
  have dd : ‖data‖ ≤ d := max_le hfirst hu.le
  obtain ⟨hb,sol,un⟩ := Linear.nguyen_choice hL ⟨hT,hs⟩ data (dd.trans (min_le_left ..))
  refine ⟨⟨_,sol⟩,?_⟩
  intro y hy
  have e := nguyen_to_energy hL hT hy
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) e.1.norm
  have M : IsGreatest ((fun s => ‖y s‖) '' Icc 0 T) ‖y t‖ :=
    ⟨⟨t,ht,rfl⟩,fun _ ⟨s,hs',eq⟩ => eq ▸ hmax hs'⟩
  have mt : ‖y t‖ ≤ 1 := by
    rw [un y hy ht]
    exact (UniformLinearNeumann.eval_le _ _).trans (hb.trans (small _ dd))
  have lb := (r ρ hρ T hT y (Static.energySolution_distribution hL hT e)).2.2 _ M mt e.2.1
  calc
    c*Real.exp (-C)*ρ = c*ρ*Real.exp (-C) := by ring
    _ ≤ c*ρ*Real.exp (-C*‖y t‖*T) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc.le hρ.le)
      apply Real.exp_le_exp.mpr
      have a := mul_le_mul_of_nonneg_right mt hT.le
      have z := mul_le_mul_of_nonneg_left (a.trans (by simpa using hs)) hC.le
      linarith only [z]
    _ ≤ ‖y T‖ := lb

end KdVFull.Paper
