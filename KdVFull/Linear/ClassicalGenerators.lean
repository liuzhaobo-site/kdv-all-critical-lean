module
public import KdVFull.Linear.ForcedOrbit
public import KdVFull.Linear.PositiveRegularity
public import KdV.Control.ConcreteGenerators
public import KdV.Paper.UniformGenerators

@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory KdV
namespace KdVFull.Linear
private theorem zero_body {L T : ℝ} :
    ∀ᵐ t ∂intervalMeasure T, ⇑((0 : KdVForcing L T) t) =ᵐ[intervalMeasure L] fun _ => (0:ℝ) := by
  filter_upwards [Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t ht
  change (0 : KdVForcing L T) t = 0 at ht
  rw [ht]; exact Lp.coeFn_zero ..

private theorem zero_control {T : ℝ} {v : ℝ → ℝ}
    (H : ∀ t ∈ Icc 0 T, v t = 0) :
    ⇑(0 : IntervalL2 T) =ᵐ[intervalMeasure T] v := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure T),ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hi
  exact ht.trans (H t (Ioo_subset_Icc_self hi)).symm

theorem classical_generators {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ClassicalNeumannGenerators hL.le hT.le := by
  let R := positiveFamily hL
  have realize : PhysicalOrbitRealization L T := fun U D =>
    classicalField_exists hL hT R U D.field D.cont D.represents D.time D.contRate
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  constructor
  · intro ψ
    let U := R.initialOrbit hL hT.le ψ
    obtain ⟨Y,hx,hy,hb,hp⟩ := realize U (RegularSourceData.zero L T)
    apply classicalNeumannRep_of_field hL hT.le (initialInput T (testState ψ)) Y (fun _ _ => 0) continuous_const hx hp
      (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1⟩) _ (zero_control (fun t ht => (hb t ht).2.2)) zero_body
    have he := hy 0 hz
    change ⇑(R.homogeneous 0 (testState ψ)) =ᵐ[intervalMeasure L] Y.val 0 at he
    simpa only [R.homogeneous_zero hL] using he
  · intro g
    let U := R.boundaryCorrection hL hT.le g
    obtain ⟨Y,hx,hy,hb,hp⟩ := realize U (boundarySourceData g)
    obtain ⟨hd,he,htr,hi⟩ := addNeumannLift_recovers hL g Y hx hp hb
    apply classicalNeumannRep_of_field hL hT.le (controlInput L (testState g)) (addNeumannLift g Y) (fun _ _ => 0) continuous_const hd he
      (fun t ht => ⟨(htr t ht).1,(htr t ht).2.1⟩) _ _ zero_body
    · rw [hi]
      have h := hy 0 hz
      change ⇑((R.boundaryCorrection hL hT.le g).val 0) =ᵐ[intervalMeasure L] Y.val 0 at h
      simpa only [R.boundaryCorrection_initial] using h
    · filter_upwards [(smooth_memLp g).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hm
      exact ht.trans (htr t (Ioo_subset_Icc_self hm)).2.2.symm
  · intro a v
    let U := R.forcingOrbit hL hT.le a (testState v)
    let D := RegularSourceData.tensor a (testState v) v v.contDiff.continuous (smooth_memLp v).coeFn_toLp
    obtain ⟨Y,hx,hy,hb,hp⟩ := realize U D
    apply classicalNeumannRep_of_field hL hT.le (sourceInput (sourceTensor (testState a) (testState v))) Y D.field D.cont hx hp
      (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1⟩) _ (zero_control (fun t ht => (hb t ht).2.2)) (testTensor_ae a v)
    have h := hy 0 hz
    change ⇑(R.forcedOrbit hT.le a (testState v) 0) =ᵐ[intervalMeasure L] Y.val 0 at h
    simpa only [R.forcedOrbit_initial] using h


end KdVFull.Linear
