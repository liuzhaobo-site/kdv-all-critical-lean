module
public import KdVFull.Endpoints.Nonunit
public import KdVFull.Endpoints.ControlQuantifiers

@[expose] public section
namespace KdVFull.Endpoints
open KdV KdV.Spectrum

/-- A terminal state is reachable when at least one Nguyen energy solution
for the specified initial state and control has that terminal value. -/
def nguyenReach (L T : ℝ) (x : IntervalL2 L) (u : IntervalL2 T) (z : IntervalL2 L) : Prop :=
  ∃ y, NguyenSolution (x,u) y ∧ y T = z

/-- The small-time failure assertions of Corollary 1.3 in the nonunit
branch, using the manuscript's sum-ball definition of exact control. -/
theorem nonunit_short_time_failure {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hq : form k l % 3 ≠ 0) :
    ∃ T₀ > (0:ℝ), ∀ T, 0 < T → T ≤ T₀ →
      ¬ LocallyNull (nguyenReach (length k l) T) ∧
      ¬ exactSumBall (nguyenReach (length k l) T) := by
  obtain ⟨T₀,η,r,c,hT₀,hη,hr,hc,ψ,_,bound⟩ := nonunit_terminal hk hl hq
  refine ⟨T₀,hT₀,?_⟩
  intro T hT hshort
  have failure : ¬ LocallyNull (nguyenReach (length k l) T) := by
    apply not_locallyNull_of_ray hη hr hc (testState ψ)
    intro ρ hρ hsmall u hu z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact (bound T hT hshort ρ hρ hsmall u hu).2 y hy
  exact ⟨failure,fun he => failure (null_of_exact ((exactSumBall_iff _).mp he))⟩

end KdVFull.Endpoints
