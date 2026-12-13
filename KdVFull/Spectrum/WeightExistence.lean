module
public import KdVFull.Spectrum.NormalizedMode
public import KdVFull.Rotating.Phase

@[expose] public section
noncomputable section
namespace KdVFull.Spectrum
open KdV.Spectrum Real Set
open scoped ContDiff

/-- The weight and test direction can be selected again after decreasing the
time scale. This keeps the offset in the endpoint curvature estimates equal
to the time scale used for absorption. -/
theorem weight_and_direction_at_scale {k l : ℕ} (hl : 0 < l) (hkl : l < k) :
    let L := length k l
    ∃ p : ℝ, 0 < p ∧ ∀ T : ℝ, 0 < T → 2*p*T ≤ π/6 →
      ∃ (Θ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 L ∧ ψ ≠ 0 ∧
      (∫ x in 0..L, ψ x * Θ 0 x) = 1 ∧
      ∀ t ∈ Icc 0 T,
        iteratedDeriv 2 (Θ t) L ≤ Rotating.kappa p T t ∧
        Rotating.kappa p T t ≤ iteratedDeriv 2 (Θ t) 0 ∧
        0 ≤ ∫ x in 0..L, Θ t x := by
  obtain ⟨F,hp⟩ := strictFrequencies hl hkl
  obtain ⟨θ,m,hθ,he⟩ := half_phase (2*k+l)
  have phaseEq := F.phaseA.trans he
  refine ⟨F.p,hp,?_⟩
  intro T hT cap
  let Θ := fun t => phaseWeight F θ (F.p*(t+T))
  have shift_pos : 0 < F.p*T := mul_pos hp hT
  have θbounds : 0 ≤ θ ∧ θ ≤ 2*π/3 := by rcases hθ with rfl | rfl | rfl <;> constructor <;> linarith [pi_pos]
  have cv : ContDiff ℝ 2 (Θ 0) := by
    change ContDiff ℝ 2 (fun x => (F.p * vandermonde F)⁻¹ * modeJet 0 F.a F.b F.c F.p _ 0 x)
    simp only [modeJet,mix,jet]
    fun_prop
  have curv : 0 < iteratedDeriv 2 (Θ 0) 0 := by
    rw [(normalized_traces F θ (F.p*(0+T)) m phaseEq).1]
    simp only [zero_add]
    apply div_pos (sin_pos_of_pos_of_lt_pi (by linarith [θbounds.1])
      (by nlinarith [θbounds.2,pi_pos])) hp
  obtain ⟨ψ,cs,hs,ss,I,hn⟩ := normalized_direction_of_curvature (length_pos (hl.trans hkl)) cv curv.ne'
  refine ⟨Θ,ψ,cs,hs,ss,hn,I,?_⟩
  intro t ht
  obtain ⟨h₀,hL,hm⟩ := normalized_traces F θ (F.p*(t+T)) m phaseEq
  obtain ⟨lo,hi,hmean,_⟩ := Rotating.weight_bounds hp ht cap θbounds.1 θbounds.2
  refine ⟨hL.trans_le lo,hi.trans_eq h₀.symm,?_⟩
  change 0 ≤ ∫ x in 0.._, phaseWeight F θ (F.p*(t+T)) x
  rw [hm]
  dsimp [Rotating.kappa] at hmean
  convert hmean using 1
  ring

/-- Existence of one common time, spatial weight and smooth direction. -/
theorem weight_and_direction {k l : ℕ} (hl : 0 < l) (hkl : l < k) :
    let L := length k l
    ∃ (T p : ℝ) (Θ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ), 0 < T ∧ 0 < p ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 L ∧ ψ ≠ 0 ∧
      (∫ x in 0..L, ψ x * Θ 0 x) = 1 ∧
      ∀ t ∈ Icc 0 T,
        iteratedDeriv 2 (Θ t) L ≤ Rotating.kappa p T t ∧
        Rotating.kappa p T t ≤ iteratedDeriv 2 (Θ t) 0 ∧
        0 ≤ ∫ x in 0..L, Θ t x := by
  obtain ⟨p,hp,atScale⟩ := weight_and_direction_at_scale hl hkl
  let T := π / (12*p)
  have hT : 0 < T := div_pos pi_pos (by positivity)
  have hcap : 2*p*T ≤ π/6 := by dsimp [T]; apply le_of_eq; field_simp; ring
  obtain ⟨Θ,ψ,hs⟩ := atScale T hT hcap
  exact ⟨T,p,Θ,ψ,hT,hp,hs⟩

end KdVFull.Spectrum
