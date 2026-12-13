module
public import KdVFull.Static.DualRate
public import KdVFull.Static.ClampedDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 12
open Set MeasureTheory KdV Filter
open scoped RealInnerProductSpace Topology
namespace KdVFull.Static

abbrev ClampedDual {L : ℝ} (hL : 0 ≤ L) := (clampedSecond hL) →L[ℝ] ℝ

def clampedState {L : ℝ} (hL : 0 ≤ L) (a : IntervalL2 L) : ClampedDual hL :=
  (innerSL ℝ a).comp (((primitiveCLM hL).comp (primitiveCLM hL)).comp (clampedSecond hL).subtypeL)

def clampedRate {L : ℝ} (hL : 0 ≤ L) (β : ℝ) (a p : IntervalL2 L) (G : SpatialL1 L) :
    ClampedDual hL := (potentialRate hL β a p G).comp (clampedSecond hL).subtypeL

private theorem smooth_time_pair {L T β : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u p : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (law : DistributionLaw L T β u G) (hu : ContinuousOn u (Icc 0 T))
    (hp : MemLp p 2 (intervalMeasure T)) (hG : ContinuousOn G (Icc 0 T))
    (slices : ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (u t) (p t))
    (v : SmoothInput L) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ⟪testState v,u t⟫ - ⟪testState v,u 0⟫ =
      ∫ s in (0:ℝ)..t, potentialRate hL.le β (u s) (p s) (G s)
        (testState (testDerivative (testDerivative v))) := by
  let w := testState (testDerivative (testDerivative v))
  let U := fun s => ⟪testState v,u s⟫
  let V := fun s => potentialRate hL.le β (u s) (p s) (G s) w
  have cu : ContinuousOn U (Icc 0 T) := continuousOn_const.inner hu
  have mp : MemLp V 2 (intervalMeasure T) :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp_memLp' (potentialRate_memLp hL.le β hu hp hG)
  apply weakDeriv_trace_fundamental hT cu mp _ t ht
  intro g
  have H := law.tensor_identity hL slices g v
  have he (s : ℝ) : U s = ∫ x, u s x*v x ∂intervalMeasure L :=
    intervalInner_eq (testState v) (u s) (smooth_memLp v).coeFn_toLp
  have hv (s : ℝ) : V s = dualSpatialRate β (u s) (p s) (G s) v :=
    potentialRate_test hL.le β _ _ _ v
  simp_rw [← he,← hv] at H
  have i₁ : Integrable (fun s => deriv g s * U s) (intervalMeasure T) :=
    (smooth_memLp (testDerivative g)).integrable_mul (continuousOn_interval_memLp cu)
  have i₂ : Integrable (fun s => g s * V s) (intervalMeasure T) :=
    (smooth_memLp g).integrable_mul mp
  rw [integral_add i₁ i₂] at H
  exact eq_neg_of_add_eq_zero_left H

private theorem twice_test_state {L : ℝ} (hL : 0 ≤ L) (v : SmoothInput L) :
    primitiveCLM hL (primitiveCLM hL (testState (testDerivative (testDerivative v)))) =
      testState v := by
  have prim (g : SmoothInput L) : primitiveCLM hL (testState (testDerivative g)) = testState g := by
    obtain ⟨d,hd,de⟩ := testInFormDomain hL g
    change primitiveCLM hL d.val = testState g at hd
    rwa [de] at hd
  rw [prim,prim]

/-- An exact integral identity in the dual of the clamped H² space.
All data are the distributional solution, its spatial gradient and its flux. -/
theorem clamped_time_integral {L T β : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u p : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (law : DistributionLaw L T β u G) (hu : ContinuousOn u (Icc 0 T))
    (hp : MemLp p 2 (intervalMeasure T)) (hG : ContinuousOn G (Icc 0 T))
    (slices : ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (u t) (p t)) :
    MemLp (fun s => clampedRate hL.le β (u s) (p s) (G s)) 2 (intervalMeasure T) ∧
    ∀ t ∈ Icc 0 T, clampedState hL.le (u t) - clampedState hL.le (u 0) =
      ∫ s in (0:ℝ)..t, clampedRate hL.le β (u s) (p s) (G s) := by
  let R := fun s => potentialRate hL.le β (u s) (p s) (G s)
  let i := (clampedSecond hL.le).subtypeL
  let pre : StrongDual ℝ (IntervalL2 L) →ₗ[ℝ] ClampedDual hL.le :=
    { toFun := fun f => f.comp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let restrictF := pre.mkContinuous ‖i‖ (fun f => by
    change ‖f.comp i‖ ≤ _
    simpa only [mul_comm] using f.opNorm_comp_le i)
  have mR : MemLp R 2 (intervalMeasure T) := potentialRate_memLp hL.le β hu hp hG
  refine ⟨restrictF.comp_memLp' mR,?_⟩
  have iR : IntervalIntegrable R volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact mR.integrable (by norm_num)
  intro t ht
  have it := iR.mono_set (show uIcc 0 t ⊆ uIcc 0 T by
    rw [uIcc_of_le ht.1,uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  let J := (primitiveCLM hL.le).comp (primitiveCLM hL.le)
  let F := (innerSL ℝ (u t)).comp J - (innerSL ℝ (u 0)).comp J
  let W := ∫ s in (0:ℝ)..t, R s
  have eq : EqOn F W (range (fun v : SmoothInput L => testState (testDerivative (testDerivative v)))) := by
    rintro _ ⟨v,rfl⟩
    let w := testState (testDerivative (testDerivative v))
    have j : J w = testState v := twice_test_state hL.le v
    have ev := (ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm it
    change ⟪u t,J w⟫ - ⟪u 0,J w⟫ = W w
    rw [j,real_inner_comm (testState v) (u t),real_inner_comm (testState v) (u 0)]
    exact (smooth_time_pair hL hT law hu hp hG slices v t ht).trans ev
  have extn := eq.closure F.continuous W.continuous
  rw [clampedSecond_density hL] at extn
  have comm := restrictF.intervalIntegral_comp_comm it
  ext z
  change F z.val = (∫ s in (0:ℝ)..t, restrictF (R s)) z
  rw [comm]
  exact extn z.property

/-- Strong a.e. time derivative in H⁻², including its L²-in-time bound. -/
theorem potential_time_derivative {L T β : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (energy : EnergyTrajectory L T u) (law : DistributionLaw L T β u G)
    (hG : ContinuousOn G (Icc 0 T)) :
    ∃ p : ℝ → IntervalL2 L, (∀ᵐ t ∂intervalMeasure T, DirichletSlice L (u t) (p t)) ∧
      MemLp (fun t => clampedRate hL.le β (u t) (p t) (G t)) 2 (intervalMeasure T) ∧
      ∀ᵐ t ∂intervalMeasure T, HasDerivAt (fun s => clampedState hL.le (u s))
        (clampedRate hL.le β (u t) (p t) (G t)) t := by
  obtain ⟨cu,p,mp,sp⟩ := energy
  obtain ⟨m,lawT⟩ := clamped_time_integral hL hT law cu mp hG sp
  refine ⟨p,sp,m,?_⟩
  let r := fun t => clampedRate hL.le β (u t) (p t) (G t)
  have i : IntervalIntegrable r volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact m.integrable (by norm_num)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [i.ae_hasDerivAt_integral] with t hd ht
  have dt := hd (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self ht) 0 left_mem_uIcc
  have h := dt.add_const (clampedState hL.le (u 0))
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact (sub_eq_iff_eq_add.mp (lawT s hs))
end KdVFull.Static
