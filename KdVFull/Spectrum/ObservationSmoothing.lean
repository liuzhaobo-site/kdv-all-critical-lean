module
public import KdVFull.Spectrum.ObservationTrace
public import KdVFull.Static.DirichletCompact

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open MeasureTheory Set Metric KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/-- The energy solution for a rough initial state and zero control is the
positive-resolvent semigroup, at every time on the closed interval. -/
theorem homogeneous_energy_solution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (x : IntervalL2 L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energyCurve ((observationResponse hL hT).data (x,0)) t=forward L hL t x := by
  let F := observationResponse hL hT
  let R := Linear.positiveFamily hL
  let A := (evalEnergy hL.le hT.le ⟨t,ht⟩).comp (F.data.comp (ContinuousLinearMap.inl ℝ _ _))
  let C := R.solutionOperator hL ht.1
  have eval (z : IntervalL2 L) : energyCurve (F.data (z,0)) t=A z := by
    change (F.data (z,0)).val.1 (projIcc 0 T hT.le t)=(F.data (z,0)).val.1 ⟨t,ht⟩
    rw [projIcc_of_mem hT.le ht]
  rw [eval]
  change A x=C x
  apply closure_minimal (s := (smoothSubspace L : Set (IntervalL2 L))) _ (isClosed_eq A.continuous C.continuous)
    ((smoothControls_dense L) x)
  rintro z ⟨ψ,hz⟩
  have e : z=testState ψ := Lp.ext (hz.trans (smooth_memLp ψ).coeFn_toLp.symm)
  subst z
  obtain ⟨Y,cY,rY,bY,pY⟩ := forward_test_field hL hT ψ
  have r₀ := rY 0 ⟨le_rfl,hT.le⟩
  change ⇑(R.homogeneous 0 (testState ψ)) =ᵐ[intervalMeasure L] Y.val 0 at r₀
  rw [R.homogeneous_zero hL] at r₀
  have hw := classical_forcedWeak hL hT Y cY (fun _ _ => 0) pY (fun s hs => ⟨(bY s hs).1,(bY s hs).2.1⟩)
    (testState ψ) 0 0 (fun s => forward L hL s (testState ψ)) r₀ (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure T),ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs hm
      exact hs.trans (bY s (Ioo_subset_Icc_self hm)).2.2.symm) (by
      filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with s hs
      change (0 : KdVForcing L T) s=0 at hs
      rw [hs]; exact Lp.coeFn_zero ..) rY
  let u := F.data (testState ψ,0)
  have hu := (F.represents (testState ψ,0) 0 u).mp (by simp [u])
  change A (testState ψ)=forward L hL t (testState ψ)
  rw [←eval]
  exact Linear.forced_curves_unique hL hT (energyCurve_continuous u).continuousOn
    (R.homogeneous_continuous hL hT.le _) hu.2 hw ht

theorem homogeneous_smoothing {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : IntervalL2 L) :
    ∃ g : MixedL2 T L, ‖g‖ ≤ ‖(observationResponse hL hT).data‖*‖x‖ ∧
      ∀ᵐ t ∂intervalMeasure T, forward L hL t x = primitiveCLM hL.le (g t) := by
  let F := observationResponse hL hT
  let u := F.data (x,0)
  refine ⟨u.val.2,?_,?_⟩
  · calc
      ‖u.val.2‖ ≤ ‖u‖ := le_max_right _ _
      _ ≤ ‖F.data‖*‖(x, (0 : IntervalL2 T))‖ := F.data.le_opNorm _
      _ = _ := by simp [Prod.norm_def,F]
  · filter_upwards [(energyPair_iff hL.le hT.le u.val).mp u.property,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
    rw [←homogeneous_energy_solution hL hT x (Ioo_subset_Icc_self hm)]
    exact ((dirichletSlice_iff hL.le _ _).mp ht).1

/-- Every bounded set of initial data has a uniformly H¹-bounded
spatial slice, with the time of this slice allowed to depend on the datum. -/
theorem bounded_slice {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : IntervalL2 L, ‖x‖ ≤ 1 →
      ∃ t ∈ Icc 0 T, ∃ v : IntervalL2 L, ‖v‖ ≤ B ∧ forward L hL t x=primitiveCLM hL.le v := by
  let C := ‖(observationResponse hL hT).data‖
  let B := (C+1)/Real.sqrt T
  have hC : 0 ≤ C := norm_nonneg _
  have hS := Real.sqrt_pos.mpr hT
  have hB : 0<B := div_pos (by linarith) hS
  refine ⟨B,hB,?_⟩
  intro x hx
  obtain ⟨g,hg,he⟩ := homogeneous_smoothing hL hT x
  have hn : ‖g‖ ≤ C := hg.trans ((mul_le_mul_of_nonneg_left hx hC).trans_eq (mul_one C))
  by_contra h
  have lower : ∀ᵐ t ∂intervalMeasure T, B^2 ≤ ⟪g t,g t⟫ := by
    filter_upwards [he,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
    rw [real_inner_self_eq_norm_sq]
    apply (sq_le_sq₀ hB.le (norm_nonneg _)).mpr
    exact le_of_not_ge (fun he' => h ⟨t,Ioo_subset_Icc_self hm,g t,he',ht⟩)
  have le := MeasureTheory.integral_mono_ae (integrable_const (B^2)) (L2.integrable_inner (𝕜 := ℝ) g g) lower
  rw [←L2.inner_def,real_inner_self_eq_norm_sq,integral_intervalMeasure hT.le,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at le
  have hbs : T*B^2=(C+1)^2 := by
    dsimp only [B]
    rw [div_pow,Real.sq_sqrt hT.le]
    field_simp
  nlinarith [hbs,(sq_le_sq₀ (norm_nonneg _) hC).mpr hn]

end KdVFull.Spectrum
