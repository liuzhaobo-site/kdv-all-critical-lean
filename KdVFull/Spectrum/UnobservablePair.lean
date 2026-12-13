module
public import KdVFull.Spectrum.UnobservableBoundary

@[expose] public section
noncomputable section
open Set KdV Module
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/-- A nonzero lossless subspace supplies a real rotating pair. The zero
frequency case allows the imaginary component to be zero. -/
theorem conservative_pair {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hn : conservativeStates hL hT ≠ ⊥) :
    ∃ b : ℝ, ∃ u v : conservativeStates hL hT, u≠0 ∧
      conservativeGenerator hL hT u=b • v ∧ conservativeGenerator hL hT v=(-b) • u := by
  let W := conservativeStates hL hT
  let D := conservativeGenerator hL hT
  let H := D.comp D
  let : FiniteDimensional ℝ W := conservativeStates_finite hL hT
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  have symm : H.IsSymmetric := by
    intro x y
    change ⟪D (D x),y⟫=⟪x,D (D y)⟫
    linarith only [conservative_skew hL hT (D x) y,conservative_skew hL hT x (D y)]
  let i : Fin (finrank ℝ W) := ⟨0,finrank_pos⟩
  let u := symm.eigenvectorBasis rfl i
  let c := symm.eigenvalues rfl i
  have nz : u≠0 := (symm.hasEigenvector_eigenvectorBasis rfl i).2
  have hD : D (D u)=c • u := symm.apply_eigenvectorBasis rfl i
  have h := conservative_skew hL hT (D u) u
  change ⟪D (D u),u⟫ = -⟪D u,D u⟫ at h
  rw [hD] at h
  have ih : ⟪c • u,u⟫=c*‖u‖^2 := by
    simp [inner_smul_left]
  rw [ih,real_inner_self_eq_norm_sq] at h
  have hu := sq_pos_of_pos (norm_pos_iff.mpr nz)
  have cnon : c ≤ 0 := by
    by_contra! hp
    linarith only [h,sq_nonneg ‖D u‖,mul_pos hp hu]
  rcases cnon.eq_or_lt with hz|hc
  · have dz : D u=0 := norm_eq_zero.mp (by rw [hz,zero_mul] at h; nlinarith)
    exact ⟨0,u,0,nz,by simpa using dz,by simp⟩
  · let b := Real.sqrt (-c)
    have hb : 0<b := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hsq : b^2= -c := Real.sq_sqrt (neg_nonneg.mpr cnon)
    refine ⟨b,u,b⁻¹ • D u,nz,?_,?_⟩
    · rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
    · change D (b⁻¹ • D u)=(-b) • u
      rw [map_smul,hD,smul_smul]
      congr 1
      field_simp
      nlinarith

end KdVFull.Spectrum
