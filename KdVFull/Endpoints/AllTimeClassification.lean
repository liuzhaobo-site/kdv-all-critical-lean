module
public import KdVFull.Endpoints.ObstructionTheorems
public import KdVFull.Spectrum.ObservationNonlinearControl

@[expose] public section
namespace KdVFull.Paper
open KdV

theorem noncritical_control {L T : ℝ} (hL : 0<L) (hT : 0<T) (hn : ¬ IsCritical L) :
    Endpoints.exactSumBall (Endpoints.nguyenReach L T) :=
  Spectrum.noncritical_nonlinear_exact hL hT (fun k l hk hl e => hn ⟨k,l,hk,hl,e⟩)

/-- Corollary 1.3(i), with no restriction on the length or positive time. -/
theorem all_time_classification {L : ℝ} (hL : 0<L) :
    ((∀ T > (0:ℝ), LocallyNull (Endpoints.nguyenReach L T)) ↔ ¬ IsCritical L) ∧
    ((∀ T > (0:ℝ), Endpoints.exactSumBall (Endpoints.nguyenReach L T)) ↔ ¬ IsCritical L) := by
  have toNull {T : ℝ} (E : Endpoints.exactSumBall (Endpoints.nguyenReach L T)) :=
    null_of_exact ((Endpoints.exactSumBall_iff _).mp E)
  have neg (hc : IsCritical L) : ¬ ∀ T > (0:ℝ), LocallyNull (Endpoints.nguyenReach L T) := by
    obtain ⟨S,hS,fail⟩ := (critical_ray hc).short_time_failures
    intro all
    exact (fail S hS le_rfl).1 (all S hS)
  exact ⟨⟨fun H hc => neg hc H,fun hn _ hT => toNull (noncritical_control hL hT hn)⟩,
    ⟨fun H hc => neg hc (fun T hT => toNull (H T hT)),fun hn _ hT => noncritical_control hL hT hn⟩⟩

theorem classification_of_large_time
    (large : ∀ L > (0:ℝ), IsCritical L → ¬ IsStaticLength L → ∃ U > (0:ℝ),
      ∀ T, U < T → Endpoints.exactSumBall (Endpoints.nguyenReach L T)) : Classification :=
  classification_of_control_results
    (fun _ hL hn _ hT => noncritical_control hL hT hn)
    (fun _ hL st _ hT => static_unrestricted_failure hL hT st)
    (fun _ _ hc hn => by
      obtain ⟨S,hS,h⟩ := nonstatic_short_time_failure hc hn
      exact ⟨S,hS,fun T hT hshort => (h T hT hshort).1⟩) large

end KdVFull.Paper
