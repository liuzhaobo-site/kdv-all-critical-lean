module
public import KdVFull.Spectrum.UnobservableIndex
public import KdVFull.Arithmetic.HirschhornFormula
public import KdVFull.Endpoints.PaperStatements

@[expose] public section
noncomputable section
open Set MeasureTheory KdV Complex Module KdV.Spectrum KdVFull.Arithmetic
namespace KdVFull.Spectrum

/-- The orthonormal basis in the physical complexification is indexed by
all ordered positive representations. At each index its representative is
a nonzero scalar multiple of every smooth packet of that signed frequency. -/
theorem arithmetic_mode_basis {k l : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    let hL := length_pos (l := l) hk
    ∃ B : OrthonormalBasis (↥(reps (form k l))) ℂ (complexStates hL hT),
      ∀ a, let b := signedFrequency (length k l) a.val.1 a.val.2
        hermitianGenerator hL hT (B a)=(b:ℂ) • B a ∧
        ∀ M : OverdeterminedMode (length k l) (-(b:ℂ)*I), ∃ c : ℂ, c≠0 ∧
          ⇑(B a).val =ᵐ[intervalMeasure (length k l)] fun s => c*M.f.val s := by
  let hL := length_pos (l := l) hk
  let H := hermitianGenerator_symmetric hL hT
  obtain ⟨e,he⟩ := spectral_indices (l := l) hk hT
  let B := (H.eigenvectorBasis rfl).reindex e
  refine ⟨B,?_⟩
  intro a
  let b := signedFrequency (length k l) a.val.1 a.val.2
  have freq : H.eigenvalues rfl (e.symm a)=b := by simpa [H,b] using he (e.symm a)
  have eigen : hermitianGenerator hL hT (B a)=(b:ℂ) • B a := by
    have r : B a=(H.eigenvectorBasis rfl) (e.symm a) := OrthonormalBasis.reindex_apply _ _ _
    rw [r,←freq]
    exact H.apply_eigenvectorBasis rfl (e.symm a)
  refine ⟨eigen,?_⟩
  intro M
  obtain ⟨w,hw,nw,rep⟩ := realize_mode hL hT b M
  obtain ⟨c,eq⟩ := eigenvectors_proportional hL hT eigen hw nw
  refine ⟨c,?_,?_⟩
  · intro z
    rw [z,zero_smul] at eq
    exact B.orthonormal.ne_zero a eq
  · rw [eq]
    exact (Lp.coeFn_smul c w.val).trans (rep.const_smul c)

theorem dimension_positive_representations {k l : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    finrank ℝ (unreachable (length_pos (l := l) hk).le hT.le)=(reps (form k l)).card := by
  obtain ⟨e,_⟩ := spectral_indices (l := l) hk hT
  rw [←complexStates_finrank (length_pos (l := l) hk) hT]
  simpa using Fintype.card_congr e

/-- The actual orthogonal complement is independent of the observation
horizon, as a subspace of the same real L² interval space. -/
theorem unreachable_time_independent {L S T : ℝ} (hL : 0<L) (hS : 0<S) (hT : 0<T) :
    unreachable hL.le hS.le=unreachable hL.le hT.le := by
  rw [unreachable_eq_observation_kernel hL hS,unreachable_eq_observation_kernel hL hT]
  have iff' (s : ℝ) (hs : 0<s) (x : IntervalL2 L) :
      x ∈ (boundaryObservation hL hs).ker ↔ reflectState L x ∈ conservativeStates hL hs := by
    change boundaryObservation hL hs x=0 ↔ boundaryObservation hL hs (reflectState L (reflectState L x))=0
    rw [reflectState_twice]
  ext x
  rw [iff' S hS,iff' T hT]
  exact ⟨fun hx => (conservativeStates_iff hL hT _).mpr (conservativeStates_permanent hL hS _ hx hT.le),
    fun hx => (conservativeStates_iff hL hS _).mpr (conservativeStates_permanent hL hT _ hx hS.le)⟩

end KdVFull.Spectrum

namespace KdVFull.Paper

/-- Proposition 2.1 for the orthogonal complement of genuine physical
terminal states, including the exceptional square correction. -/
theorem dimension_formula : DimensionFormula := by
  intro k l hk hl T hT
  have e := Spectrum.dimension_positive_representations (l := l) hk hT
  have hs : 0 < form k l := by unfold form; positivity
  exact ⟨Spectrum.unreachable_finiteDimensional (length_pos hk) hT,e,
    (congrArg (fun n : ℕ => (n:ℤ)) e).trans (Arithmetic.Hirschhorn.positive_sector_divisor_count hs)⟩

end KdVFull.Paper
