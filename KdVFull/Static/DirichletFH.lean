module
public import KdVFull.Static.DirichletTimeVariation
public import KdVFull.Static.PotentialTimeDerivative

@[expose] public section
noncomputable section
open KdV Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 12
namespace KdVFull.Static

def orderedClampedProduct {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L) : clampedSecond hL.le :=
  ⟨orderedProductSecond hL j a b,by
    obtain ⟨P,_⟩ := (orderedState_spec hL a j).2.2
    obtain ⟨Q,_⟩ := (orderedState_spec hL b j).2.2
    exact (orderedProduct_primitives hL j a b P Q).2.2.2⟩

theorem orderedClampedProduct_continuous {L : ℝ} (hL : 0<L) (j : ℕ) :
    Continuous (fun x : IntervalL2 L × IntervalL2 L => orderedClampedProduct hL j x.1 x.2) :=
  (orderedProductSecond_continuous hL j).subtype_mk _

theorem green_clampedState {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L) :
    (orderedValue hL a j-orderedValue hL b j)*⟪orderedState hL a j,orderedState hL b j⟫ =
      -((clampedState hL.le a-clampedState hL.le b) (orderedClampedProduct hL j a b)) := by
  obtain ⟨P,_⟩ := (orderedState_spec hL a j).2.2
  obtain ⟨Q,_⟩ := (orderedState_spec hL b j).2.2
  let q := orderedProductSecond hL j a b
  let v := primitiveCLM hL.le (primitiveCLM hL.le q)
  have h := eigenvalueTwoPotentialIdentity hL (orderedState_spec hL a j).1 (orderedState_spec hL b j).1
  rw [h]
  congr 1
  change _ = ⟪a,v⟫-⟪b,v⟫
  rw [←inner_sub_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(orderedProduct_primitives hL j a b P Q).2.2.1,P.represents,Q.represents,
    Lp.coeFn_sub a b] with x hv hp hq hh
  rw [Real.inner_apply,hh,Pi.sub_apply,show v x = _ from hv,hp,hq]
  ring

/-- No differentiability in time of the eigenfunction is needed. -/
theorem orderedFH_at {L T : ℝ} (hL : 0<L) (j : ℕ) {a : ℝ → IntervalL2 L}
    (ca : ContinuousOn a (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {rate : ClampedDual hL.le} (hd : HasDerivAt (fun s => clampedState hL.le (a s)) rate t) :
    HasDerivAt (fun s => orderedValue hL (a s) j) (-(rate (orderedClampedProduct hL j (a t) (a t)))) t := by
  have cat := (ca t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have cu := (orderedJetContinuous hL j).fst.continuousAt.comp cat
  have hn : ⟪orderedState hL (a t) j,orderedState hL (a t) j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,(orderedState_spec hL (a t) j).2.1,one_pow]
  have hu : Tendsto (fun s => ⟪orderedState hL (a s) j,orderedState hL (a t) j⟫) (𝓝[≠] t) (𝓝 1) := by
    rw [←hn]
    exact (cu.inner continuousAt_const).continuousWithinAt
  apply derivativeOfTwoTimeIdentity hd hu
    (((orderedClampedProduct_continuous hL j).continuousAt.comp (cat.prodMk continuousAt_const)).continuousWithinAt)
  exact .of_forall (fun s => green_clampedState hL j (a s) (a t))

set_option maxHeartbeats 800000 in
/-- For every forced distributional trajectory the ordered spectral curve is
absolutely continuous, and its time derivative is the negative dual rate on
the actual squared eigenfunction, almost everywhere. -/
theorem orderedFH_trajectory {L T : ℝ} (hL : 0<L) (hT : 0<T) (j : ℕ)
    {a : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L}
    (en : EnergyTrajectory L T a) (law : DistributionLaw L T 3 a G) (hG : ContinuousOn G (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (fun t => orderedValue hL (a t) j) 0 T ∧
    ∃ p : ℝ → IntervalL2 L, (∀ᵐ t ∂intervalMeasure T, DirichletSlice L (a t) (p t)) ∧
      ∀ᵐ t ∂intervalMeasure T, HasDerivAt (fun s => orderedValue hL (a s) j)
        (-(clampedRate hL.le 3 (a t) (p t) (G t) (orderedClampedProduct hL j (a t) (a t)))) t := by
  obtain ⟨ca,p,mp,sp⟩ := en
  obtain ⟨m,it⟩ := clamped_time_integral hL hT law ca mp hG sp
  let R := fun t => clampedRate hL.le 3 (a t) (p t) (G t)
  have i : IntervalIntegrable R volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact m.integrable (by norm_num)
  have aC : AbsolutelyContinuousOnInterval (fun t => clampedState hL.le (a t)) 0 T := by
    have hac := intervalPrimitiveAC hT.le i
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => clampedState hL.le (a 0)) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    have h := hac.add hc
    apply h.congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    exact (sub_eq_iff_eq_add.mp (it t ht)).symm
  refine ⟨spectralACOfTwoTimes hL hT.le j ca aC _ (orderedClampedProduct_continuous hL j)
    (fun s t => green_clampedState hL j (a s) (a t)),?_⟩
  obtain ⟨v,hv,_,hd⟩ := potential_time_derivative hL hT ⟨ca,p,mp,sp⟩ law hG
  refine ⟨v,hv,?_⟩
  filter_upwards [hd,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hi
  exact orderedFH_at hL j ca hi ht

end KdVFull.Static
