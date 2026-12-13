module
public import KdVFull.Rotating.SmoothCylinder
public import KdVFull.Rotating.PreparedPrefix
public import KdVFull.Rotating.WeakTransfer
public import KdV.Control.PreparedForcing

@[expose] public section
noncomputable section
open Set KdV KdV.Spectrum KdVFull.Linear
namespace KdVFull.Rotating

/-- Fixed-ray persistence for smooth compatible data at an arbitrary positive length. -/
theorem smooth_ray_cylinders {L : ℝ} (hL : 0 < L) : SmoothRayCylinders L := by
  intro ψ hψ
  let A := uniform_neumann hL
  let F := A.response 1 (by constructor <;> norm_num)
  let Q := preparedPastForce hL.le ψ
  have cQ (ρ : ℝ) : ContDiff ℝ 2 (Q ρ) := preparedPastForce_C2 hL.le ψ ρ
  obtain ⟨R,hR,small⟩ := prepared_mother_radius hL F ψ hψ Q (fun ρ => (cQ ρ).continuous)
    (preparedForces_tendsto_zero hL.le (S := 1) (by norm_num) ψ).2
  refine ⟨R,hR,?_⟩
  intro T ht ρ hρ g hsize
  obtain ⟨hW,hdata⟩ := small T ht ρ hρ g hsize
  have ht1 : T ∈ Ioc 0 1 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  apply prepared_mother_classical_positive hL ht.1 ht.2 F (A.response T ht1) ψ g ρ (Q ρ) (cQ ρ)
    (fun _ h => preparedPastForce_early hL.le ψ ρ h)
    (fun _ h => preparedPastForce_late hL.le ψ ρ (le_add_of_nonneg_right h.1)) hdata
  exact prepared_mother_prefix_positive hL F ψ ρ g (Q ρ) (cQ ρ).continuous
    (preparedFullForcing hL.le (by norm_num) ψ ρ) (preparedFullForcing_ae hL.le (by norm_num) ψ ρ)
    (fun _ h => preparedPastForce_ae_of_le hL.le ψ ρ h.2.le) hW hdata.le


/-- The energy-space quantitative obstruction for every strict positive representation,
including static and unit-phase lengths, for all Nguyen weak solutions. -/
theorem strict_weak_gap {k l : ℕ} (hl : 0 < l) (hkl : l < k) :
    let L := length k l
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧ ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧
      ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
      (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
      ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖ := by
  have hL : 0 < length k l := length_pos (hl.trans hkl)
  exact strict_weak_gap_of_smooth hl hkl (uniform_neumann hL).toSmallEnergyFlow
    (smooth_ray_cylinders hL) (fun _ ht _ _ => (nguyen_energy_iff hL ht).mp)

end KdVFull.Rotating
