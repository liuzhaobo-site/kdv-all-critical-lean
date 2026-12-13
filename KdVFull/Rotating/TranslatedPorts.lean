module
public import KdVFull.Rotating.PortTests
public import KdV.Control.NonlinearRestriction

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter KdV KdVFull.Linear KdVFull.Rotating
open scoped ContDiff RealInnerProductSpace Topology
namespace KdVFull.Rotating

private theorem delayed_integral {L S h : ℝ} (hL : 0 < L) (hS : 0 < S) (hh : 0 ≤ h)
    (χ : SmoothInput L) (W : PositiveAdjoint χ) (a : SmoothInput S) {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 S)) {u : IntervalL2 S} {q : KdVForcing L S} (hw : ForcedWeak L S (0,u) q y) :
    (∫ t,portLoad W (a t) (deriv a t) (rightShiftLp hh u t,rightShift h y t,rightShiftLp hh q t) ∂intervalMeasure S) = 0 := by
  let D := fun t => (u t,y t,q t)
  let K := fun t => portLoad W (a t) (deriv a t)
  let b := fun t => a (t+h)
  have hb : ContDiff ℝ ∞ b := a.contDiff.comp (contDiff_id.add contDiff_const)
  have db (t : ℝ) : deriv b t = deriv a (t+h) := by
    simpa [b,Function.comp_def] using ((a.contDiff.differentiable (by simp) (t+h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)).deriv
  have end0 {t : ℝ} (ht : S ≤ t+h) : a (t+h) = 0 ∧ deriv a (t+h) = 0 := by
    have h' : t+h ∉ tsupport a := fun hmem => (not_lt_of_ge ht) (a.tsupport_subset hmem).2
    exact ⟨image_eq_zero_of_notMem_tsupport h',deriv_of_notMem_tsupport h'⟩
  have E := port_identity W hL hS hb (end0 (le_add_of_nonneg_right hh)).1 hy (Or.inl rfl) hw
  calc
    _ = ∫ t,K t (rightShift h D t) ∂intervalMeasure S := by
      apply integral_congr_ae
      filter_upwards [rightShiftLp_ae hh u,rightShiftLp_ae hh q] with t hu hq
      rw [hu,hq]
      by_cases ht : h<t <;> simp [K,D,rightShift,ht,portLoad]
    _ = ∫ t,K (t+h) (D t) ∂intervalMeasure (S-h) := rightShift_integral hh D K (by simp [K,portLoad])
    _ = ∫ t,K (t+h) (D t) ∂intervalMeasure S := integral_prefix_of_tail_zero (sub_le_self S hh) _ (by
      intro t _ ht; obtain ⟨ha,hd⟩ := end0 (by linarith : S ≤ t+h); simp [K,portLoad,ha,hd])
    _ = 0 := by simpa only [db,b,K,D] using E

/-- Delay covariance of the real weak KdV equation on a fixed time interval.
The kernel tests establish equality with the actual linear response, hence
the delayed field satisfies every C³ terminal-vanishing spacetime test. -/
theorem forcedWeak_rightShift_positive {L S h : ℝ} (hL : 0 < L) (hS : 0 < S)
    (F : LinearNeumannResponse hL.le hS.le) (hh : 0 ≤ h) {y : ℝ → IntervalL2 L}
    (hy : ContinuousOn y (Icc 0 S)) (h0 : y 0 = 0) {u : IntervalL2 S} {q : KdVForcing L S}
    (hw : ForcedWeak L S (0,u) q y) :
    ForcedWeak L S (0,rightShiftLp hh u) (rightShiftLp hh q) (rightShift h y) := by
  let U := rightShiftLp hh u
  let Q := rightShiftLp hh q
  let Y := F.data (0,U)+F.source Q
  let z := flattenProfile hS.le Y.val.1
  let v := rightShift h y
  have H := (F.represents (0,U) Q Y).mp rfl
  have cz : ContinuousOn z (Icc 0 S) := (Y.val.1.continuous.comp continuous_projIcc).continuousOn
  have cv := rightShift_continuousOn hS.le hh hy h0
  have Z : zeroTests L S (fun t => z t - v t) := by
    intro χ W a
    have j1 := port_identity W hL hS a.contDiff (test_iterate_boundary a 0).2.1 cz (Or.inl rfl) H.2
    have j2 := delayed_integral hL hS hh χ W a hy hw
    have i1 := port_integrable W a.contDiff cz U Q
    have i2 := port_integrable W a.contDiff cv U Q
    calc
      _ = ∫ t,portLoad W (a t) (deriv a t) (U t,z t,Q t)-
          portLoad W (a t) (deriv a t) (U t,v t,Q t) ∂intervalMeasure S := by
        apply integral_congr_ae
        apply ae_of_all
        intro t
        dsimp only
        simp only [portLoad,inner_sub_right]; ring
      _ = 0 := by rw [integral_sub i1 i2,j1,j2,sub_self]
  have Z0 : (fun t => z t-v t) 0 = 0 := by
    have hZ : z 0 = 0 := H.1
    simp [v,rightShift,not_lt_of_ge hh,hZ]
  have eq := zero_of_tests hL hS (cz.sub cv) Z Z0
  apply H.2.congr_state
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact sub_eq_zero.mp (eq (Ioo_subset_Icc_self ht))

/-- Right shift with a zero past commutes with the equation forced by the
actual quadratic term and with its boundary control and arbitrary body source. -/
theorem nonlinear_forcedWeak_rightShift_positive {L S h : ℝ} (hL : 0 < L) (hS : 0 < S)
    (F : LinearNeumannResponse hL.le hS.le) (hh : 0 ≤ h) (Y : EnergyBanach hL.le hS.le)
    (hin : flattenProfile hS.le Y.val.1 0 = 0) {u : IntervalL2 S} {q : KdVForcing L S}
    (hw : ForcedWeak L S (0,u) (q-energyProductCLM hL.le hS.le Y Y) (flattenProfile hS.le Y.val.1)) :
    let Z := rightShiftEnergy hh Y hin
    flattenProfile hS.le Z.val.1 0 = 0 ∧
      ForcedWeak L S (0,rightShiftLp hh u) (rightShiftLp hh q-energyProductCLM hL.le hS.le Z Z)
        (flattenProfile hS.le Z.val.1) := by
  let Z := rightShiftEnergy hh Y hin
  have he {t : ℝ} (ht : t ∈ Icc 0 S) :
      flattenProfile hS.le Z.val.1 t = rightShift h (flattenProfile hS.le Y.val.1) t :=
    flatten_delayedProfile hh Y hin ht
  refine ⟨?_,?_⟩
  · rw [he (left_mem_Icc.mpr hS.le)]; simp [rightShift,not_lt_of_ge hh]
  · have H := forcedWeak_rightShift_positive hL hS F hh
      (Y.val.1.continuous.comp continuous_projIcc).continuousOn hin hw
    rw [rightShiftLp_sub,← rightShift_energyProduct hh Y hin] at H
    apply H.congr_state
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact (he (Ioo_subset_Icc_self ht)).symm

private theorem localized_kernel_integral {L S T a : ℝ} (hL : 0 < L) (hS : 0 < S)
    (ha : 0 ≤ a) (haT : a+T ≤ S) {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S))
    {x₀ : IntervalL2 L} {u : IntervalL2 S} {q : KdVForcing L S}
    (H : ForcedWeak L S (x₀,u) q y) (U : IntervalL2 T) (Q : KdVForcing L T)
    (eu : ⇑U =ᵐ[intervalMeasure T] (fun t => u (a+t)))
    (eq : ⇑Q =ᵐ[intervalMeasure T] (fun t => q (a+t)))
    {χ : SmoothInput L} (W : PositiveAdjoint χ) (φ : SmoothInput T) :
    (∫ t, portLoad W (φ t) (deriv φ t) (U t,y (a+t),Q t) ∂intervalMeasure T) = 0 := by
  let b := fun s : ℝ => φ (s-a)
  have cb : ContDiff ℝ ∞ b := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have db (s : ℝ) : deriv b s = deriv φ (s-a) := by
    simpa only [b,sub_eq_add_neg] using deriv_comp_add_const (⇑φ) (-a) s
  have outside (s : ℝ) (hs : s ∉ Ioo a (a+T)) : b s = 0 ∧ deriv b s = 0 := by
    have hn : s-a ∉ tsupport φ := fun h => hs (by
      obtain ⟨p,q'⟩ := φ.tsupport_subset h; exact ⟨by linarith,by linarith⟩)
    exact ⟨(show φ (s-a) = 0 from image_eq_zero_of_notMem_tsupport hn),
      (db s).trans (deriv_of_notMem_tsupport hn)⟩
  let K := fun s => portLoad W (b s) (deriv b s) (u s,y s,q s)
  have hK := port_identity W hL hS cb (outside S (fun h => (not_lt_of_ge haT) h.2)).1 cy
    (Or.inr (outside 0 (fun h => (not_lt_of_ge ha) h.1)).1) H
  have hμ : (intervalMeasure S).restrict (Ioo a (a+T)) = volume.restrict (Ioo a (a+T)) := by
    rw [intervalMeasure,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo ha haT)]
  calc
    _ = ∫ t, K (a+t) ∂intervalMeasure T := by
      apply integral_congr_ae
      filter_upwards [eu,eq] with t ut qt
      simp only [K,db,b,add_sub_cancel_left,ut,qt]
    _ = ∫ s, K s ∂volume.restrict (Ioo a (a+T)) :=
      (interval_translate_measure a T).integral_comp (measurableEmbedding_addLeft a) K
    _ = ∫ s, K s ∂intervalMeasure S := by
      rw [← hμ,← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      apply ae_of_all
      intro s
      by_cases h : s ∈ Ioo a (a+T)
      · exact indicator_of_mem h _
      · obtain ⟨h1,h2⟩ := outside s h
        simp [indicator_of_notMem h,K,portLoad,h1,h2]
    _ = 0 := hK

/-- Arbitrary interior time cuts preserve the full weak equation. The initial
datum of the cut is the actual value of the parent trajectory at the cut time. -/
theorem forcedWeak_restrict_translate_positive {L S T a : ℝ} (hL : 0 < L)
    (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (F : LinearNeumannResponse hL.le hT.le) {x₀ : IntervalL2 L} {u : IntervalL2 S}
    {q : KdVForcing L S} {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 S))
    (H : ForcedWeak L S (x₀,u) q y) (U : IntervalL2 T) (Q : KdVForcing L T)
    (eu : ⇑U =ᵐ[intervalMeasure T] (fun t => u (a+t)))
    (eq : ⇑Q =ᵐ[intervalMeasure T] (fun t => q (a+t))) :
    ForcedWeak L T (y a,U) Q (fun t => y (a+t)) := by
  let Y := F.data (y a,U)+F.source Q
  let z := energyCurve Y
  let v := fun t => y (a+t)
  have H' := (F.represents (y a,U) Q Y).mp rfl
  have cz : ContinuousOn z (Icc 0 T) := (energyCurve_continuous _).continuousOn
  have cv : ContinuousOn v (Icc 0 T) :=
    cy.comp (continuousOn_const.add continuousOn_id) (fun _ ht => ⟨add_nonneg ha ht.1,(add_le_add_right ht.2 _).trans haT⟩)
  have Z : zeroTests L T (fun t => z t-v t) := by
    intro χ W φ
    have j1 := port_identity W hL hT φ.contDiff (test_iterate_boundary φ 0).2.1 cz
      (Or.inr (test_iterate_boundary φ 0).1) H'.2
    have j2 := localized_kernel_integral hL hS ha haT cy H U Q eu eq W φ
    have i1 := port_integrable W φ.contDiff cz U Q
    have i2 := port_integrable W φ.contDiff cv U Q
    calc
      _ = ∫ t,portLoad W (φ t) (deriv φ t) (U t,z t,Q t) -
          portLoad W (φ t) (deriv φ t) (U t,v t,Q t) ∂intervalMeasure T := by
        apply integral_congr_ae
        apply ae_of_all
        intro t
        dsimp only
        simp only [portLoad,inner_sub_right]
        ring
      _ = 0 := by rw [integral_sub i1 i2,j1,j2,sub_self]
  have Z0 : (fun t => z t-v t) 0 = 0 := by
    change z 0-y (a+0)=0
    rw [add_zero,show z 0 = y a from H'.1,sub_self]
  have e := zero_of_tests hL hT (cz.sub cv) Z Z0
  apply H'.2.congr_state
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact sub_eq_zero.mp (e (Ioo_subset_Icc_self ht))

/-- Recover the actual nonlinear weak equation on a subinterval on which
the mother body source is zero. The imposed Neumann trace may be nonzero. -/
theorem nonlinearWeak_restrict_translate_positive {L S T a : ℝ} (hL : 0 < L)
    (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ a) (haT : a+T ≤ S)
    (F : LinearNeumannResponse hL.le hT.le) (Y : EnergyBanach hL.le hS.le)
    {x₀ : IntervalL2 L} {u : IntervalL2 S} {q : KdVForcing L S}
    (hw : ForcedWeak L S (x₀,u) (q-energyProductCLM hL.le hS.le Y Y) (energyCurve Y))
    (U : IntervalL2 T) (eu : ⇑U =ᵐ[intervalMeasure T] fun t => u (a+t))
    (eq : ∀ᵐ t ∂intervalMeasure T, q (a+t) = 0) :
    let Z := translatedEnergy hT.le ha haT Y
    WeakIdentity L T (energyCurve Y a) U (energyCurve Z) Z.val.2 := by
  let Z := translatedEnergy hT.le ha haT Y
  let old := energyProductCLM hL.le hS.le Y Y
  let new := energyProductCLM hL.le hT.le Z Z
  have er : ⇑(-new) =ᵐ[intervalMeasure T] fun t => (q-old) (a+t) := by
    filter_upwards [Lp.coeFn_neg new,interval_translate_ae ha haT (Lp.coeFn_sub q old),
      eq,translated_energy_product hT.le ha haT Y Y] with t en es ef ep
    change (-new) t = -(new t) at en
    change (q-old) (a+t) = q (a+t) - old (a+t) at es
    change new t = old (a+t) at ep
    rw [en,es,ef,ep,zero_sub]
  apply (forcedWeak_neg_product hL.le hT.le (energyCurve Y a,U) Z).mp
  have H := forcedWeak_restrict_translate_positive hL hS hT ha haT F (energyCurve_continuous Y).continuousOn hw U (-new) eu er
  apply H.congr_state
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact (translatedEnergy_curve hT.le ha haT Y t (Ioo_subset_Icc_self ht)).symm


end KdVFull.Rotating
