module
public import KdVFull.Endpoints.StaticControl
public import KdVFull.Static.DirichletBalance

@[expose] public section
noncomputable section
namespace KdVFull.Paper
open KdV

/-- Theorem 1.2 with the actual uncontrollable subspace at each positive
observation time. The static balance covers diagonal representations. -/
theorem rotating_obstruction : RotatingObstruction :=
  rotating_of_static_bounds (fun _ => static_rotating_bound static_obstruction)

theorem critical_ray {L : ℝ} (hc : IsCritical L) : RotatingBoundAt L := by
  rcases critical_alternatives hc with st | ⟨k,l,hl,hs,rfl⟩
  · exact static_rotating_bound static_obstruction st
  · exact strict_rotating_bound hl hs

/-- Corollary 1.3(ii) in both directions with all L² controls, without a
radius or time restriction. -/
theorem static_unrestricted_failure {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (st : IsStaticLength L) :
    ¬ Endpoints.unrestrictedNull (Endpoints.nguyenReach L T) ∧
    ¬ Endpoints.unrestrictedFromZero (Endpoints.nguyenReach L T) :=
  static_control_failures static_obstruction hL hT st

end KdVFull.Paper
