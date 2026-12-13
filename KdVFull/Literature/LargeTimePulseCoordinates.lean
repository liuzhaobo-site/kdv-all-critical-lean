module
public import KdVFull.Literature.LargeTimePulsePhase
public import KdVFull.Spectrum.CoordinateRotation

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open KdV KdV.Spectrum KdVFull.Spectrum Real
namespace KdVFull.Literature.LargeTime

private theorem equal_complex_of_phases {y z : ℂ} (h : ∀ d : ℝ,
    (Complex.exp (-(d:ℂ)*Complex.I)*y).re=(Complex.exp (-(d:ℂ)*Complex.I)*z).re) : y=z := by
  apply Complex.ext
  · simpa using h 0
  · have e := h (π/2)
    simpa [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im] using e

namespace CompactAiryJet
variable {k l : ℕ} {T S : ℝ} (J : CompactAiryJet (length k l) S)

/-- Each translated nonlinear pulse has the full complex phase prescribed by
the physical KdV frequency, in the missing-space coordinate convention. -/
theorem pulse_coordinate (hk : 0<k) (hS : 0<S) (hT : 0<T) (i : StrictPair (form k l))
    {a : ℝ} (ha : 0≤a) (endT : a+S≤T) :
    missingCoordinates hk (J.pulseResponse (length_pos hk) hT a) i =
      Complex.exp (((strictData i).p*(a+S-T):ℝ)*Complex.I)*
      missingCoordinates hk (J.pulseResponse (length_pos hk) hS 0) i := by
  let p := (strictData i).p
  apply equal_complex_of_phases
  intro d
  have e := J.pulse_phase_translation (length_pos hk) hS hT (strictData i) (d+p*T) ha endT
  rw [missingCoordinates_rotating_phase hk,missingCoordinates_rotating_phase hk] at e
  change (Complex.exp (-((d+p*T-p*T:ℝ):ℂ)*Complex.I)*_).re =
    (Complex.exp (-((d+p*T-p*a-p*S:ℝ):ℂ)*Complex.I)*_).re at e
  rw [add_sub_cancel_right] at e
  rw [e]
  rw [← mul_assoc,←Complex.exp_add]
  congr 3
  push_cast
  ring

theorem pulse_coordinate_nonzero (hk : 0<k) (hS : 0<S) (i : StrictPair (form k l))
    (cap : 2*(strictData i).p*S≤π/6) (cost : linearMomentCost (length k l)*(2*S)≤1/4) :
    missingCoordinates hk (J.pulseResponse (length_pos hk) hS 0) i≠0 := by
  let G := strictData i
  obtain ⟨θ,m,hθ,eq⟩ := half_phase (2*i.val.val.1+i.val.val.2)
  have bounds : 0≤θ ∧ θ≤2*π/3 := by
    rcases hθ with rfl|rfl|rfl <;> constructor <;> linarith [pi_pos]
  obtain ⟨d,h⟩ := J.pulse_excites (length_pos hk) hS G (strictData_pos i) (G.phaseA.trans eq)
    bounds.1 bounds.2 cap cost
  rw [missingCoordinates_rotating_phase hk] at h
  intro z
  simp [z] at h

end CompactAiryJet
end KdVFull.Literature.LargeTime
