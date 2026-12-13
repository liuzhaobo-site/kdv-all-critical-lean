module
public import KdVFull.Rotating.TranslatedPorts
public import KdV.Control.MotherTrajectory

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter KdV KdVFull.Linear KdVFull.Rotating
open scoped ContDiff RealInnerProductSpace Topology
namespace KdV

set_option maxHeartbeats 1400000 in
theorem LinearNeumannResponse.forcedTrajectory_delay_positive {L S h : ℝ} 
    (hL : 0 < L) (hS : 0 < S) (F : LinearNeumannResponse hL.le hS.le) (hh : 0 ≤ h)
    {d e : LinearInput L S} (hd : ‖F.linearInputCLM d‖ ≤ F.solutionRadius/2)
    (he : ‖F.linearInputCLM e‖ ≤ F.solutionRadius/2) (hd0 : d.1.1=0) (he0 : e.1.1=0)
    (hu : rightShiftLp hh d.1.2=e.1.2) (hq : rightShiftLp hh d.2=e.2) :
    let Y := F.forcedTrajectory d
    let hin := (F.forcedTrajectory_weak hd).1.trans hd0
    rightShiftEnergy hh Y hin = F.forcedTrajectory e := by
  let Y := F.forcedTrajectory d
  obtain ⟨h0,hw⟩ := F.forcedTrajectory_weak hd
  have hin : flattenProfile hS.le Y.val.1 0 = 0 := h0.trans hd0
  have d1 : d.1 = (0,d.1.2) := Prod.ext hd0 rfl
  rw [d1] at hw
  have H := nonlinear_forcedWeak_rightShift_positive hL hS F hh Y hin hw
  apply F.forcedTrajectory_unique he ((rightShiftEnergy_norm_le hh Y hin).trans (F.forcedTrajectory_spec hd).1)
  refine ⟨H.1.trans he0.symm,?_⟩
  have e1 : e.1 = (0,rightShiftLp hh d.1.2) := Prod.ext he0 hu.symm
  rw [e1,← hq]; exact H.2

/-- A signed translation of the smooth data is a signed local translation of
the actual small solution. A single parameter neighborhood works on the entire
closed interior time segment [a,b]. -/
theorem LinearNeumannResponse.forcedTrajectory_local_translation_positive {L S a b ε : ℝ}
    (hL : 0 < L) (hS : 0 < S) (F : LinearNeumannResponse hL.le hS.le)
    (ha : 0<a) (hb : b<S) (hε : 0<ε) (z : ℝ → LinearInput L S)
    (g : ℝ → ℝ) (Q : ℝ → IntervalL2 L) (g0 : ∀ t ≤ ε, g t=0) (Q0 : ∀ t ≤ ε, Q t=0)
    (hd : ∀ᶠ s in 𝓝 0, ‖F.linearInputCLM (z s)‖ ≤ F.solutionRadius/2)
    (hz : ∀ᶠ s in 𝓝 0, (z s).1.1=0)
    (hg : ∀ᶠ s in 𝓝 0, ⇑(z s).1.2 =ᵐ[intervalMeasure S] fun t => g (t+s))
    (hq : ∀ᶠ s in 𝓝 0, ⇑(z s).2 =ᵐ[intervalMeasure S] fun t => Q (t+s)) :
    ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc a b,
      flattenProfile hS.le (F.forcedTrajectory (z s)).val.1 τ =
        flattenProfile hS.le (F.forcedTrajectory (z 0)).val.1 (τ+s) := by
  have H0 := hd.self_of_nhds
  have Z0 := hz.self_of_nhds
  have G0 := hg.self_of_nhds
  have P0 := hq.self_of_nhds
  filter_upwards [hd,hz,hg,hq,Ioi_mem_nhds (show -a < (0:ℝ) by linarith),
    Iio_mem_nhds (show (0:ℝ) < S-b by linarith),Iio_mem_nhds hε] with s H Z G P hlo hhi he τ hτ
  change -a<s at hlo
  change s<S-b at hhi
  change s<ε at he
  have hτ0 : 0<τ := ha.trans_le hτ.1
  have hτS : τ∈Icc 0 S := ⟨hτ0.le,hτ.2.trans hb.le⟩
  have Hτs : τ+s ∈ Icc 0 S := ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
  rcases le_total 0 s with hs|hs
  · have ueq : rightShiftLp hs (z s).1.2=(z 0).1.2 :=
      rightShiftLp_of_translated hs g0 (by simpa using he.le : 0+s ≤ ε) (by simpa using G) G0
    have qeq : rightShiftLp hs (z s).2=(z 0).2 :=
      rightShiftLp_of_translated hs Q0 (by simpa using he.le : 0+s ≤ ε) (by simpa using P) P0
    have eq := F.forcedTrajectory_delay_positive hL hS hs H H0 Z Z0 ueq qeq
    have point := congrArg (fun Y : EnergyBanach hL.le hS.le => flattenProfile hS.le Y.val.1 (τ+s)) eq
    rw [← point,rightShiftEnergy_state hs _ _ Hτs]
    simp [rightShift,show s<τ+s by linarith]
  · have hh := neg_nonneg.mpr hs
    have ueq : rightShiftLp hh (z 0).1.2=(z s).1.2 :=
      rightShiftLp_of_translated hh g0 (by linarith : s+-s ≤ ε) (by simpa using G0) G
    have qeq : rightShiftLp hh (z 0).2=(z s).2 :=
      rightShiftLp_of_translated hh Q0 (by linarith : s+-s ≤ ε) (by simpa using P0) P
    have eq := F.forcedTrajectory_delay_positive hL hS hh H0 H Z0 Z ueq qeq
    have point := congrArg (fun Y : EnergyBanach hL.le hS.le => flattenProfile hS.le Y.val.1 τ) eq
    rw [← point,rightShiftEnergy_state hh _ _ hτS]
    simp [rightShift,show -s<τ by linarith [hτ.1]]

theorem LinearNeumannResponse.shiftedTrajectory_translation_positive {L S a b ε : ℝ}
    (hL : 0 < L) (hS : 0 < S) (F : LinearNeumannResponse hL.le hS.le)
    (ha : 0<a) (hb : b<S) (hε : 0<ε) (n : ℕ) {u : ℝ → ℝ} {q : ℝ → IntervalL2 L}
    (hu : ContDiff ℝ n u) (hq : ContDiff ℝ n q) (u0 : ∀ t ≤ ε, u t=0) (q0 : ∀ t ≤ ε, q t=0)
    (small : ‖F.linearInputCLM (shiftedInput hS.le u q hu.continuous hq.continuous 0)‖ < F.solutionRadius/2) :
    let Y := fun s => F.forcedTrajectory (shiftedInput hS.le u q hu.continuous hq.continuous s)
    ContDiffAt ℝ n Y 0 ∧ ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc a b,
      energyCurve (Y s) τ = energyCurve (Y 0) (τ+s) := by
  let z := shiftedInput hS.le u q hu.continuous hq.continuous
  have cz : Continuous z := (shiftedInput_contDiff hS.le n hu hq).continuous
  have bound : ∀ᶠ s in 𝓝 0, ‖F.linearInputCLM (z s)‖ ≤ F.solutionRadius/2 :=
    ((F.linearInputCLM.continuous.comp cz).norm.continuousAt.eventually_lt_const small).mono (fun _ h => h.le)
  refine ⟨F.shiftedTrajectory_contDiffAt n hu hq small,?_⟩
  exact F.forcedTrajectory_local_translation_positive hL hS ha hb hε z u q u0 q0 bound
    (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun s => shiftedLp_ae hS.le 2 u hu.continuous s))
    (Eventually.of_forall (fun s => shiftedLp_ae hS.le 1 q hq.continuous s))

theorem LinearNeumannResponse.motherTrajectory_family_positive {L T : ℝ} 
    (hL : 0 < L) (F : LinearNeumannResponse hL.le (show (0:ℝ) ≤ 1 by norm_num))
    (hT : T ≤ 1/4) (g : SmoothInput T) (Q : ℝ → IntervalL2 L) (cQ : ContDiff ℝ 2 Q)
    (q0 : ∀ t ≤ 1/4, Q t = 0)
    (small : ‖F.linearInputCLM (motherInput g Q cQ.continuous 0)‖ < F.solutionRadius/2) :
    let Y := fun s => F.forcedTrajectory (motherInput g Q cQ.continuous s)
    ContDiffAt ℝ 2 Y 0 ∧ ∀ᶠ s in 𝓝 0, ∀ τ ∈ Icc (1/2) (1/2+T),
      energyCurve (Y s) τ = energyCurve (Y 0) (τ+s) := by
  have cg : ContDiff ℝ (2:ℕ) (motherControl g) := (motherControl_smooth g).of_le (by simp)
  exact F.shiftedTrajectory_translation_positive hL (by norm_num) (by norm_num) (by linarith)
    (show (0:ℝ)<1/4 by norm_num) 2 cg cQ (fun t ht => motherControl_before g (by linarith)) q0 small


end KdV
