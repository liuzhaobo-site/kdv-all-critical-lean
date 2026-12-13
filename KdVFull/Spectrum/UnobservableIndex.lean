module
public import KdVFull.Spectrum.UnobservableEigenvalues
public import KdVFull.Spectrum.UnobservableSimple
public import KdVFull.Spectrum.SignedPackets

@[expose] public section
noncomputable section
open Set KdV Complex Module KdV.Spectrum KdVFull.Arithmetic
namespace KdVFull.Spectrum

/-- Spectral indices retain both the ordered arithmetic label and the
signed eigenfrequency of the physical Hermitian generator. -/
theorem spectral_indices {k l : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    let hL := length_pos (l := l) hk
    ∃ e : Fin (finrank ℂ (complexStates hL hT)) ≃ ↥(reps (form k l)),
      ∀ i, (hermitianGenerator_symmetric hL hT).eigenvalues rfl i =
        signedFrequency (length k l) (e i).val.1 (e i).val.2 := by
  let L := length k l
  have hL : 0 < L := length_pos hk
  let H := hermitianGenerator_symmetric hL hT
  let μ := H.eigenvalues rfl
  let A := {b : ℝ // Nonempty (OverdeterminedMode L (-(b:ℂ)*I))}
  let f := fun i : Fin (finrank ℂ (complexStates hL hT)) => (⟨μ i,frequency_has_mode hL hT (H.hasEigenvalue_eigenvalues rfl i)⟩ : A)
  have bij : Function.Bijective f := by
    refine ⟨fun i j eq => eigenfrequencies_injective hL hT (congrArg Subtype.val eq),?_⟩
    rintro ⟨b,⟨M⟩⟩
    obtain ⟨i,h⟩ := H.exists_eigenvalues_eq rfl (mode_is_eigenvalue hL hT b M)
    exact ⟨i,Subtype.ext (Complex.ofReal_injective h)⟩
  let ar := signedModeIndexEquiv (k := k) (l := l) hk
  refine ⟨(Equiv.ofBijective f bij).trans ar.symm,?_⟩
  intro i
  exact (congrArg Subtype.val (ar.apply_symm_apply (f i))).symm

end KdVFull.Spectrum