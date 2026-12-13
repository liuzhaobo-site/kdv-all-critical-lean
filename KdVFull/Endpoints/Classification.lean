module
public import KdVFull.Endpoints.AllTimeClassification
public import KdVFull.Literature.LargeTimeControl
public import KdVFull.Literature.LargeTimeControlRate

@[expose] public section
noncomputable section
open KdV KdV.Spectrum
namespace KdVFull.Paper

/-- All three parts of Corollary 1.3, including the nonstatic critical
large-time direction for genuine energy solutions and every control radius. -/
theorem classification : Classification :=
  classification_of_large_time Literature.LargeTime.nonstatic_large_time_exact

/-- Quantitative control cost in the positive large-time branch of
Corollary 1.3 for the real Neumann boundary input of the original PDE. -/
theorem large_time_sqrt_estimate {L : ℝ} (hc : IsCritical L) (ns : ¬IsStaticLength L) :
    ∃ U > (0:ℝ), ∀ T, U<T → ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ x z : IntervalL2 L,
      ‖x‖+‖z‖<δ → ∃ u : IntervalL2 T, ‖u‖≤C*Real.sqrt (‖x‖+‖z‖) ∧ Endpoints.nguyenReach L T x u z := by
  obtain ⟨k,l,hk,_,rfl⟩ := hc
  obtain ⟨U,hU,frames⟩ := Literature.LargeTime.large_time_frames hk ns
  refine ⟨U,hU,?_⟩
  intro T uT
  obtain ⟨hT,⟨F⟩⟩ := frames T uT
  exact Literature.LargeTime.square_root_control_of_frame (length_pos hk) hT F

end KdVFull.Paper
