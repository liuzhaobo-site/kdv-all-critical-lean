module
public import KdVFull.Endpoints.PaperStatements
public import KdVFull.Rotating.WeakGap

@[expose] public section
noncomputable section
open KdV KdV.Spectrum
namespace KdVFull.Paper

theorem critical_alternatives {L : ℝ} (hc : IsCritical L) :
    IsStaticLength L ∨ ∃ k l : ℕ, 0 < l ∧ l < k ∧ L=length k l := by
  obtain ⟨k,l,hk,hl,rfl⟩ := hc
  rcases lt_trichotomy k l with h | rfl | h
  · right
    refine ⟨l,k,hk,h,?_⟩
    have q : form k l = form l k := by unfold form; ring
    simp only [length,q]
  · exact Or.inl ⟨k,hk,Arithmetic.diagonal_length k⟩
  · exact Or.inr ⟨k,l,hl,h,rfl⟩

theorem strict_rotating_bound {k l : ℕ} (hl : 0 < l) (hs : l < k) :
    RotatingBoundAt (length k l) := Rotating.strict_weak_gap hl hs

theorem nonstatic_rotating_bound {L : ℝ} (hc : IsCritical L) (hn : ¬ IsStaticLength L) :
    RotatingBoundAt L := by
  obtain ⟨k,l,hl,hs,rfl⟩ := (critical_alternatives hc).resolve_left hn
  exact strict_rotating_bound hl hs

theorem RotatingBoundAt.short_time_failures {L : ℝ} (h : RotatingBoundAt L) :
    ∃ S > (0:ℝ), ∀ T > (0:ℝ), T ≤ S →
      ¬ LocallyNull (Endpoints.nguyenReach L T) ∧ ¬ Endpoints.exactSumBall (Endpoints.nguyenReach L T) := by
  obtain ⟨S,η,r,c,hS,hη,hr,hc,ψ,_,bound⟩ := h
  refine ⟨S,hS,?_⟩
  intro T hT hshort
  have failure : ¬ LocallyNull (Endpoints.nguyenReach L T) := by
    apply not_locallyNull_of_ray hη hr hc (testState ψ)
    intro ρ hρ hsmall u hu z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact (bound T hT hshort ρ hρ hsmall u hu).2 y hy
  exact ⟨failure,fun he => failure (null_of_exact ((Endpoints.exactSumBall_iff _).mp he))⟩

/-- The short-time negative part of Corollary 1.3(iii), on the actual
weak energy reachable relation, for every nonstatic critical length. -/
theorem nonstatic_short_time_failure {L : ℝ} (hc : IsCritical L) (hn : ¬ IsStaticLength L) :
    ∃ S > (0:ℝ), ∀ T > (0:ℝ), T ≤ S →
      ¬ LocallyNull (Endpoints.nguyenReach L T) ∧ ¬ Endpoints.exactSumBall (Endpoints.nguyenReach L T) :=
  (nonstatic_rotating_bound hc hn).short_time_failures

/-- Static quantitative control alone suffices to cover any remaining
represented length in Theorem 1.2, independent of the spectrum converse. -/
theorem rotating_of_static_bounds (h : ∀ L, IsStaticLength L → RotatingBoundAt L) :
    RotatingObstruction := by
  intro L _ hc _ _ _
  rcases critical_alternatives hc with hs | ⟨k,l,hl,hkl,rfl⟩
  · exact h L hs
  · exact strict_rotating_bound hl hkl
end KdVFull.Paper
