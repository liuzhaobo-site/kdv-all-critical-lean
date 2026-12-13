module
public import KdV.Control.EndpointLogic

@[expose] public section
namespace KdVFull.Endpoints
open KdV
variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U]

def exactSumBall (R : X → U → X → Prop) : Prop :=
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ x z, ‖x‖ + ‖z‖ < δ → ∃ u, ‖u‖ < η ∧ R x u z

omit [NormedSpace ℝ X] in
theorem exactSumBall_iff (R : X → U → X → Prop) : exactSumBall R ↔ LocallyExact R := by
  constructor
  · intro h η hη
    obtain ⟨δ,hδ,reach⟩ := h η hη
    exact ⟨δ/2,by positivity,fun x z hx hz => reach x z (by linarith)⟩
  · intro h η hη
    obtain ⟨δ,hδ,reach⟩ := h η hη
    exact ⟨δ,hδ,fun x z hsum => reach x z (by linarith [norm_nonneg z]) (by linarith [norm_nonneg x])⟩

def unrestrictedNull (R : X → U → X → Prop) : Prop :=
  ∃ δ > (0:ℝ), ∀ x, ‖x‖ < δ → ∃ u, R x u 0

def unrestrictedFromZero (R : X → U → X → Prop) : Prop :=
  ∃ δ > (0:ℝ), ∀ z, ‖z‖ < δ → ∃ u, R 0 u z

omit [NormedAddCommGroup U] in
/-- Turn an all-amplitudes two-way obstruction along a ray into the two
unrestricted failures. No radius for u occurs in these definitions. -/
theorem unrestricted_failures {R : X → U → X → Prop} {ψ : X}
    (hray : ∀ ρ > (0:ℝ), ∀ u, ¬ R (ρ • ψ) u 0 ∧ ¬ R 0 u (ρ • ψ)) :
    ¬ unrestrictedNull R ∧ ¬ unrestrictedFromZero R := by
  have small (δ : ℝ) (hδ : 0 < δ) : ∃ ρ > (0:ℝ), ‖ρ • ψ‖ < δ := by
    let ρ := δ / (‖ψ‖+1)
    have hd : 0 < ‖ψ‖+1 := by positivity
    have hp : 0 < ρ := div_pos hδ hd
    refine ⟨ρ,hp,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    have h : ρ*(‖ψ‖+1) = δ := (div_mul_cancel₀ _ hd.ne')
    linarith
  constructor
  · rintro ⟨δ,hδ,reach⟩
    obtain ⟨ρ,hρ,hsmall⟩ := small δ hδ
    obtain ⟨u,hu⟩ := reach _ hsmall
    exact (hray ρ hρ u).1 hu
  · rintro ⟨δ,hδ,reach⟩
    obtain ⟨ρ,hρ,hsmall⟩ := small δ hδ
    obtain ⟨u,hu⟩ := reach _ hsmall
    exact (hray ρ hρ u).2 hu

end KdVFull.Endpoints
