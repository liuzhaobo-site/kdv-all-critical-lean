module
public import KdVFull.Spectrum.ObservationTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory intervalIntegral KdV
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

theorem observed_energy {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : IntervalL2 L) :
    ‖forward L hL T x‖^2+‖boundaryObservation hL hT (reflectState L x)‖^2=‖x‖^2 := by
  let S := (Linear.positiveFamily hL).solutionOperator hL hT.le
  let B := (boundaryObservation hL hT).comp (reflectState L).toContinuousLinearMap
  change ‖S x‖^2+‖B x‖^2=‖x‖^2
  apply closure_minimal (s := (smoothSubspace L : Set (IntervalL2 L))) _
    (isClosed_eq ((S.continuous.norm.pow 2).add (B.continuous.norm.pow 2)) (continuous_norm.pow 2))
    ((smoothControls_dense L) x)
  rintro y ⟨ψ,hy⟩
  have ey : y=testState ψ := Lp.ext (hy.trans (smooth_memLp ψ).coeFn_toLp.symm)
  subst y
  obtain ⟨Y,cY,rY,bY,pY⟩ := forward_test_field hL hT ψ
  have h₀ := rY 0 ⟨le_rfl,hT.le⟩
  change ⇑((Linear.positiveFamily hL).homogeneous 0 (testState ψ)) =ᵐ[intervalMeasure L] Y.val 0 at h₀
  rw [(Linear.positiveFamily hL).homogeneous_zero hL] at h₀
  have h₁ := rY T ⟨hT.le,le_rfl⟩
  have h₂ := observed_reflected_field hL hT Y cY (testState ψ) h₀ bY pY
  have der (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => ∫ r in (0:ℝ)..L, (Y.val s r)^2) (-(Y.dx t 0)^2) t := by
    have hm : t ∈ Icc 0 T := uIcc_of_le hT.le ▸ ht
    obtain ⟨b₀,bL,bₓ⟩ := bY t hm
    simpa [bₓ] using linear_multiplier Y 1 0 (fun _ => 0) continuous_const (pY t hm) b₀ bL
  have cr : Continuous (fun t => -(Y.dx t 0)^2) :=
    ((cY.comp (f := fun t => (t,0)) (continuous_id.prodMk continuous_const)).pow 2).neg
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt der (cr.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_neg] at H
  have Hrev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := T) (fun t => (Y.dx t 0)^2) T
  simp only [sub_self,sub_zero] at Hrev
  change ‖forward L hL T (testState ψ)‖^2+‖boundaryObservation hL hT (reflectState L (testState ψ))‖^2=‖testState ψ‖^2
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    physical_inner hL h₁ h₁,physical_inner hT h₂ h₂,physical_inner hL h₀ h₀]
  simp only [←sq,neg_sq,Hrev]
  linarith

end KdVFull.Spectrum
