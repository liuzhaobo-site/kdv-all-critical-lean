module
public import KdVFull.Literature.LargeTimeExactCriterion

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1400000
open Set KdV
namespace KdVFull.Literature.LargeTime

private theorem zero_reaches_zero {L T : ℝ} (hL : 0<L) (hT : 0<T) :
    Endpoints.nguyenReach L T 0 0 0 := by
  let F := Spectrum.observationResponse hL hT
  have dz : F.data (0,0)=0 := F.data.map_zero
  have bz : F.duhamel 0 0=0 := (F.duhamel 0).map_zero
  have mild : 0=F.data (0,0)+F.duhamel 0 0 := by rw [dz,bz,zero_add]
  exact ⟨energyCurve 0,(F.energy_of_mild mild).nguyen hL,rfl⟩

/-- The square-root control estimate stated in the proof of Corollary
1.3(iii), including the zero endpoint pair. -/
theorem square_root_control_of_frame {L T : ℝ} (hL : 0<L) (hT : 0<T)
    (frame : SecondOrderControlFrame hL hT) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ x z : IntervalL2 L, ‖x‖+‖z‖<δ →
      ∃ u : IntervalL2 T, ‖u‖≤C*Real.sqrt (‖x‖+‖z‖) ∧ Endpoints.nguyenReach L T x u z := by
  obtain ⟨K,hK,κ,hκ,r₀,h₀,ball⟩ := quadratic_control_ball hL hT frame
  let c := Real.sqrt (2/κ)
  have cp : 0<c := Real.sqrt_pos.mpr (by positivity)
  have cs : c^2=2/κ := Real.sq_sqrt (by positivity)
  refine ⟨K*c,mul_pos hK cp,r₀^2/(2/κ),by positivity,?_⟩
  intro x z small
  let d := ‖x‖+‖z‖
  have dh : 0≤d := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases dh.eq_or_lt with e|hp
  · have hx : x=0 := norm_eq_zero.mp (by dsimp [d] at e; linarith only [e,norm_nonneg x,norm_nonneg z])
    have hz : z=0 := norm_eq_zero.mp (by dsimp [d] at e; linarith only [e,norm_nonneg x,norm_nonneg z])
    subst x z
    exact ⟨0,by simp,zero_reaches_zero hL hT⟩
  let r := c*Real.sqrt d
  have hr := mul_pos cp (Real.sqrt_pos.mpr hp)
  have sq : r^2=(2/κ)*d := by dsimp only [r]; rw [mul_pow,cs,Real.sq_sqrt dh]
  have lt : r<r₀ := by
    apply (sq_lt_sq₀ hr.le h₀.le).mp
    rw [sq,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp small
  have cap : d<κ*r^2 := by
    rw [sq,←mul_assoc,show κ*(2/κ)=2 by field_simp]
    linarith
  obtain ⟨u,hu,y⟩ := ball r hr lt x z cap
  exact ⟨u,by simpa only [r,mul_assoc] using hu,y⟩

end KdVFull.Literature.LargeTime
