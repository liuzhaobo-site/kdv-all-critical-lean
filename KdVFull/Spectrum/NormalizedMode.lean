module
public import KdVFull.Spectrum.StrictModes
public import KdVFull.Spectrum.TestDirection

@[expose] public section
noncomputable section
namespace KdVFull.Spectrum
open KdV.Spectrum Real

/-- Choose the half-phase with the endpoint argument recorded modulo 2π. -/
theorem half_phase (n : ℕ) : ∃ θ : ℝ, ∃ m : ℕ,
    (θ = 0 ∨ θ = π/3 ∨ θ = 2*π/3) ∧ angle n = 2*θ - m*(2*π) := by
  have H := Nat.mod_add_div n 3
  have hl := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases e : n % 3
  · refine ⟨0,n/3,Or.inl rfl,?_⟩
    have h : (n:ℝ) = 3*(n/3:ℕ) := by exact_mod_cast (show n = 3*(n/3) by omega)
    unfold angle
    linear_combination -(2*π/3)*h
  · refine ⟨2*π/3,n/3+1,Or.inr (Or.inr rfl),?_⟩
    have h : (n:ℝ) = 3*(n/3:ℕ)+1 := by exact_mod_cast (show n = 3*(n/3)+1 by omega)
    unfold angle
    push_cast
    linear_combination -(2*π/3)*h
  · refine ⟨π/3,n/3+1,Or.inr (Or.inl rfl),?_⟩
    have h : (n:ℝ) = 3*(n/3:ℕ)+2 := by exact_mod_cast (show n = 3*(n/3)+2 by omega)
    unfold angle
    push_cast
    linear_combination -(2*π/3)*h

def vandermonde {L k l} (F : FrequencyData L k l) :=
  (F.b-F.a)*(F.c-F.b)*(F.c-F.a)

theorem vandermonde_pos {L k l} (F : FrequencyData L k l) : 0 < vandermonde F :=
  mul_pos (mul_pos (sub_pos.mpr F.hab) (sub_pos.mpr F.hbc)) (sub_pos.mpr (F.hab.trans F.hbc))

def phaseWeight {L k l} (F : FrequencyData L k l) (θ τ x : ℝ) :=
  (F.p * vandermonde F)⁻¹ * modeJet 0 F.a F.b F.c F.p (π/2-(τ+θ)) 0 x

/-- Exact endpoint curvatures and signed spatial mean of the real normalized
weight at phase τ, including the zero-mean case θ=0. -/
theorem normalized_traces {L k l} (F : FrequencyData L k l) (θ τ : ℝ) (m : ℕ)
    (hphase : F.a*L = 2*θ-m*(2*π)) :
    iteratedDeriv 2 (phaseWeight F θ τ) 0 = sin (τ+θ)/F.p ∧
    iteratedDeriv 2 (phaseWeight F θ τ) L = sin (τ-θ)/F.p ∧
    (∫ x in 0..L, phaseWeight F θ τ x) = 2*sin τ*sin θ/F.p^2 := by
  let d := π/2-(τ+θ)
  have hd : F.a*L+d = (π/2-(τ-θ))-m*(2*π) := by dsimp [d]; rw [hphase]; ring
  obtain ⟨h₀,hL⟩ := (boundary_jet F d 0).2.2.2.2
  have hmean := initial_mean F d
  change _ = vandermonde F * cos d at h₀
  change _ = vandermonde F * cos (F.a*L+d) at hL
  change _ = vandermonde F * (sin (F.a*L+d)-sin d) at hmean
  rw [hd, cos_sub_nat_mul_two_pi, cos_pi_div_two_sub] at hL
  rw [hd, sin_sub_nat_mul_two_pi, sin_pi_div_two_sub, show sin d = cos (τ+θ) from sin_pi_div_two_sub _,
    cos_sub,cos_add] at hmean
  rw [show cos d = sin (τ+θ) from cos_pi_div_two_sub _] at h₀
  change iteratedDeriv 2 (fun x => _ * modeJet 0 _ _ _ _ d 0 x) 0 = _ ∧
    iteratedDeriv 2 (fun x => _ * modeJet 0 _ _ _ _ d 0 x) L = _ ∧ _
  simp only [iteratedDeriv_const_mul_field, modeJet_iterated, h₀, hL]
  have hV := (vandermonde_pos F).ne'
  refine ⟨by field_simp [F.hp,hV],by field_simp [F.hp,hV],?_⟩
  unfold phaseWeight
  rw [intervalIntegral.integral_const_mul]
  change _ * (∫ x in 0..L, modeJet 0 F.a F.b F.c F.p d 0 x) = _
  field_simp [F.hp,hV]
  linear_combination hmean

end KdVFull.Spectrum
