module
public import KdVFull.Literature.LargeTimeLoopMoment
public import KdV.Estimates.Monotone

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV KdV.Spectrum KdVFull.Rotating KdV.Estimates
namespace KdVFull.Literature.LargeTime.AiryProfile
variable {L T : ℝ} {k l : ℕ} (C : AiryProfile L T) (G : FrequencyData L k l)

theorem work_cont (d A : ℝ) : Continuous (C.work G d A) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((wave_cont G d A 1).mul ((continuous_const.mul C.vx_cont).pow 2)).div_const _

theorem density_cont (hL : 0≤L) : Continuous C.density := by
  have eq : C.density = fun t => (∫ x in 0..L, (C.h.val t x)^2)/4 := by
    funext s
    exact congrArg (·/4) (spatialL2_sq hL _)
  rw [eq]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (C.h.cont.pow 2) _ _).div_const _

theorem moment_at_zero_profile {t : ℝ} (zero : ∀ x ∈ uIcc 0 L, C.h.val t x=0 ∧ C.v.val t x=0)
    (d A S : ℝ) : C.moment G d A S t=0 := by
  have p (x : ℝ) (hx : x∈uIcc 0 L) : rightPrimitive L C.h.val t x=0 := by
    unfold rightPrimitive
    calc
      _ = ∫ _ in L..x, (0:ℝ) := intervalIntegral.integral_congr
          (fun z hz => (zero z (uIcc_subset_uIcc right_mem_uIcc hx hz)).1)
      _ = _ := by simp
  have z (f : ℝ → ℝ) (hf : ∀ x ∈ uIcc 0 L, f x=0) : (∫ x in 0..L, f x)=0 :=
    (intervalIntegral.integral_congr (g := fun _ => 0) hf).trans (by simp)
  unfold moment
  rw [z _ (fun x hx => by simp [(zero x hx).2]),z _ (fun x hx => by simp [(zero x hx).1]),
    z _ (fun x hx => by simp [p x hx])]
  ring

/-- Every nonzero smooth Airy loop with α=3hₓₓ produces nonzero quadratic
work in the specified rotating plane. This statement holds at unit phase as well. -/
theorem loop_work_positive (hL : 0<L) (hT : 0<T) (hp : 0<G.p) {S θ : ℝ} {m : ℕ}
    (TS : T≤S) (phase : G.a*L=2*θ-m*(2*π)) (hθ : 0≤θ) (hθ' : θ≤2*π/3)
    (cap : 2*G.p*S≤π/6) (timeSmall : linearMomentCost L*(2*S)≤1/4)
    (closed : ∀ s, s=0 ∨ s=T → ∀ x∈uIcc 0 L, C.h.val s x=0 ∧ C.v.val s x=0)
    (nz : ∃ s ∈ Icc 0 T, ∃ x ∈ Icc 0 L, C.h.val s x≠0) :
    let d := π/2-(G.p*S+θ)
    let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
    0 < ∫ s in 0..T, C.work G d A s := by
  let d := π/2-(G.p*S+θ)
  let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
  let J := C.moment G d A S
  let W := C.work G d A
  let H := C.density
  have cw : Continuous W := C.work_cont G d A
  have ch : Continuous H := C.density_cont hL.le
  have e₀ : J 0=0 := C.moment_at_zero_profile G (closed 0 (Or.inl rfl)) d A S
  have eT : J T=0 := C.moment_at_zero_profile G (closed T (Or.inr rfl)) d A S
  have hD (s : ℝ) (hs : s∈Icc 0 T) : ∃ D, HasDerivAt J D s ∧ H s≤D+W s :=
    C.local_rate G hL hp hs ⟨hs.1,hs.2.trans TS⟩ phase hθ hθ' cap timeSmall
  let F := fun s => J s + ∫ u in 0..s, W u-H u
  have rate (s : ℝ) (hs : s∈Icc 0 T) : ∃ D, 0≤D ∧ HasDerivAt F D s := by
    obtain ⟨D,dD,le⟩ := hD s hs
    have c := cw.sub ch
    have dI := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=s) (c.intervalIntegrable ..)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    exact ⟨D+(W s-H s),by linarith only [le],dD.add dI⟩
  have mono := moment_endpoint hT.le (J:=F) (D := deriv F)
    (fun s hs => (rate s hs).choose_spec.2.continuousAt.continuousWithinAt)
    (fun s hs => (rate s (Ioo_subset_Icc_self hs)).choose_spec.2.differentiableAt.hasDerivAt)
    (fun s hs => (rate s (Ioo_subset_Icc_self hs)).choose_spec.2.deriv ▸
      (rate s (Ioo_subset_Icc_self hs)).choose_spec.1)
  simp only [F,e₀,eT,zero_add,intervalIntegral.integral_same] at mono
  rw [intervalIntegral.integral_sub (cw.intervalIntegrable 0 T) (ch.intervalIntegrable 0 T)] at mono
  refine lt_of_lt_of_le (b := ∫ s in 0..T, H s) ?_ (sub_nonneg.mp mono)
  obtain ⟨s,hs,x,hx,ne⟩ := nz
  have cx := C.h.cont.comp (f := fun x : ℝ => (s,x)) (continuous_const.prodMk continuous_id)
  have ix := intervalIntegral.integral_pos hL (cx.pow 2).continuousOn (fun z _ => sq_nonneg _)
    ⟨x,hx,sq_pos_of_ne_zero ne⟩
  apply intervalIntegral.integral_pos hT ch.continuousOn (fun s _ => by dsimp [H,density]; positivity)
  refine ⟨s,hs,?_⟩
  change 0 < (spatialL2 L (C.h.val s))^2/4
  rw [spatialL2_sq hL.le]
  exact div_pos ix (by norm_num)

end KdVFull.Literature.LargeTime.AiryProfile
