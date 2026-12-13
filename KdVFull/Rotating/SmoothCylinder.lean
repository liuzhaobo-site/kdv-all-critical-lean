module
public import KdVFull.Linear.EllipticSlices
public import KdVFull.Linear.NonlinearClassical
public import KdVFull.Rotating.MotherTranslation
public import KdV.Paper.MotherClassical

@[expose] public section
noncomputable section
open Set MeasureTheory Filter KdVFull.Rotating
open scoped Topology
namespace KdV
theorem classical_of_secondEnergyJet_positive {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (U : SecondEnergyJet hL.le hT.le) (ψ : SmoothInput L) (g : SmoothInput T)
    (hi : energyCurve U.y 0 = testState ψ)
    (hw : WeakIdentity L T (testState ψ) (testState g) (energyCurve U.y) U.y.val.2) :
    ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x := by
  have hg := KdVFull.Linear.controlledGraph_of_weak hL hT U g.contDiff.continuous.continuousOn (smooth_memLp g).coeFn_toLp hw
  obtain ⟨Y,he,_,hb⟩ := KdVFull.Linear.classicalSource_exists hL hT U g g.contDiff.continuous.continuousOn hg
  refine ⟨Y,hb,?_⟩
  have h₀ := he 0 (left_mem_Icc.mpr hT.le)
  rw [hi] at h₀
  exact fun _ hx => interval_trace_unique hL (h₀.symm.trans (smooth_memLp ψ).coeFn_toLp)
    (Y.contY.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨left_mem_Icc.mpr hT.le,ht⟩))
    ψ.contDiff.continuous.continuousOn hx

/-- Final classical-data assembly for a smooth translated mother solution.
The first compatibility jet may be evaluated from any left prehistory with the
indicated derivative. Initial H¹₀ traces follow from compact support. -/
theorem classical_of_translated_family_positive {L T S a : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hS : 0 ≤ S) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (ψ η : SmoothInput L) (g : SmoothInput T) (F : ℝ → EnergyBanach hL.le hS)
    (hf : ContDiffAt ℝ 2 F 0)
    (he : ∀ t ∈ Icc 0 T, (fun h => energyCurve (F h) (a+t)) =ᶠ[𝓝 0]
      (fun h => energyCurve (F 0) (a+t+h)))
    (P : ℝ → IntervalL2 L) (hp : P a = testState ψ)
    (hP : HasDerivWithinAt P (testState η) (Iic a) a)
    (hist : energyCurve (F 0) =ᶠ[𝓝[Iic a] a] P)
    (hw : let y := translatedEnergy hT.le ha haT (F 0)
          WeakIdentity L T (testState ψ) (testState g) (energyCurve y) y.val.2) :
    ∃ Y : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = ψ x := by
  have e := he 0 (left_mem_Icc.mpr hT.le)
  simp only [add_zero] at e
  obtain ⟨hy,hv⟩ := translated_initial_velocity F hf a e P (testState η) hP hist
  have hy' := hy.trans hp
  let U := translatedSecondJet hT.le ha haT F hf he (testState (testDerivative ψ)) (testState (testDerivative η))
    (hy' ▸ smoothInput_dirichletSlice hL ψ) (hv ▸ smoothInput_dirichletSlice hL η)
  apply classical_of_secondEnergyJet_positive hL hT U ψ g _ hw
  exact (translatedEnergy_initial hT.le ha haT (F 0)).trans hy'

theorem prepared_mother_classical_positive {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hshort : T ≤ 1/4) (F : LinearNeumannResponse hL.le (by norm_num : 0 ≤ (1:ℝ)))
    (Fₜ : LinearNeumannResponse hL.le hT.le) (ψ : SmoothInput L) (g : SmoothInput T) (ρ : ℝ)
    (Q : ℝ → IntervalL2 L) (cQ : ContDiff ℝ 2 Q)
    (early : ∀ t ≤ 1/4, Q t = 0) (off : ∀ t ∈ Icc 0 T, Q (1/2+t) = 0)
    (small : ‖F.linearInputCLM (motherInput g Q cQ.continuous 0)‖ < F.solutionRadius/2)
    (agree : EqOn (energyCurve (F.forcedTrajectory (motherInput g Q cQ.continuous 0)))
      (fieldState hL.le (preparedField ψ ρ).val (preparedField ψ ρ).cont) (Icc 0 (1/2))) :
    ∃ Z : Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, Z.y t L = 0 ∧ Z.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Z.y 0 x = (ρ • ψ) x := by
  let z := motherInput g Q cQ.continuous
  let Y := fun s => F.forcedTrajectory (z s)
  let P := fieldState hL.le (preparedField ψ ρ).val (preparedField ψ ρ).cont
  have ha : (0:ℝ) ≤ 1/2 := by norm_num
  have hab : 1/2+T ≤ 1 := by linarith
  obtain ⟨hy,hs⟩ := F.motherTrajectory_family_positive hL hshort g Q cQ early small
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun s => energyCurve (Y s) (1/2+t)) =ᶠ[𝓝 0] fun s => energyCurve (Y 0) (1/2+t+s) :=
    hs.mono fun _ H => H _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hval,hvel⟩ := preparedState_at_join hL.le ψ ρ
  have hist : energyCurve (Y 0) =ᶠ[𝓝[Iic (1/2:ℝ)] (1/2)] P :=
    left_history_of_prefix (by norm_num) agree
  apply classical_of_translated_family_positive hL hT (by norm_num) ha hab (ρ • ψ)
    (initialJet (ρ • ψ) 1) g Y hy he P hval hvel.hasDerivWithinAt hist
  obtain ⟨_,hw⟩ := F.forcedTrajectory_weak (z := z 0) small.le
  have U : ⇑(z 0).1.2 =ᵐ[intervalMeasure 1] motherControl g := by
    simpa only [z,motherInput,shiftedInput,add_zero] using shiftedLp_ae (T := 1) (by norm_num) 2 (motherControl g) (motherControl_smooth g).continuous 0
  have B : ⇑(z 0).2 =ᵐ[intervalMeasure 1] Q := by
    simpa only [z,motherInput,shiftedInput,add_zero] using shiftedLp_ae (T := 1) (by norm_num) 1 Q cQ.continuous 0
  have eu : ⇑(testState g) =ᵐ[intervalMeasure T] fun t => (z 0).1.2 (1/2+t) := by
    filter_upwards [(smooth_memLp g).coeFn_toLp,interval_translate_ae ha hab U] with t et eu
    rw [et,eu,motherControl,add_sub_cancel_left]
  have eq : ∀ᵐ t ∂intervalMeasure T, (z 0).2 (1/2+t) = 0 := by
    filter_upwards [interval_translate_ae ha hab B,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t he hi
    exact he.trans (off t (Ioo_subset_Icc_self hi))
  have H := nonlinearWeak_restrict_translate_positive hL (by norm_num : 0 < (1:ℝ)) hT ha hab Fₜ
    (Y 0) hw (testState g) eu eq
  have ei : energyCurve (Y 0) (1/2) = testState (ρ • ψ) :=
    (agree (right_mem_Icc.mpr ha)).trans hval
  simpa only [ei] using H


end KdV
