module
public import KdVFull.Spectrum.UnobservableEigenspace
public import KdVFull.Spectrum.UnobservableHermitian

@[expose] public section
noncomputable section
open Set KdV Complex Module
namespace KdVFull.Spectrum

theorem eigenJet_of_hermitian {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (z : complexStates hL hT)
    (b : ℝ) (hg : hermitianGenerator hL hT z=(b:ℂ) • z) : Nonempty (EigenJet z.val (-(b:ℂ)*I)) := by
  apply eigenJet_of_generator hL hT z b
  change I • complexGenerator hL hT z=(b:ℂ) • z at hg
  have h := congrArg (fun w : complexStates hL hT => (-I) • w) hg
  simpa only [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,mul_comm I (b:ℂ)] using h

theorem frequency_has_mode {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {b : ℝ}
    (he : Module.End.HasEigenvalue (hermitianGenerator hL hT) (b:ℂ)) : Nonempty (OverdeterminedMode L (-(b:ℂ)*I)) := by
  obtain ⟨z,hz,nz⟩ := he.exists_hasEigenvector
  obtain ⟨J⟩ := eigenJet_of_hermitian hL hT z b (Module.End.mem_eigenspace_iff.mp hz)
  exact J.mode hL (fun h => nz (Subtype.ext h))

theorem eigenvectors_proportional {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {b : ℝ} {y z : complexStates hL hT}
    (hy : hermitianGenerator hL hT y=(b:ℂ) • y) (hz : hermitianGenerator hL hT z=(b:ℂ) • z) (nz : z≠0) :
    ∃ c : ℂ, y=c • z := by
  obtain ⟨U⟩ := eigenJet_of_hermitian hL hT y b hy
  obtain ⟨V⟩ := eigenJet_of_hermitian hL hT z b hz
  have nv := V.curvature_ne_zero (fun h => nz (Subtype.ext h))
  exact ⟨U.q 0/V.q 0,Subtype.ext (U.eq_smul V _ (by field_simp))⟩

/-- Every spectral value has complex multiplicity one. -/
theorem eigenfrequencies_injective {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    Function.Injective ((hermitianGenerator_symmetric hL hT).eigenvalues rfl) := by
  let H := hermitianGenerator_symmetric hL hT
  let e := H.eigenvectorBasis rfl
  let μ := H.eigenvalues rfl
  intro i j he
  have hi := H.apply_eigenvectorBasis rfl i
  have hj := H.apply_eigenvectorBasis rfl j
  change μ i=μ j at he
  change hermitianGenerator hL hT (e i)=(μ i:ℂ) • e i at hi
  change hermitianGenerator hL hT (e j)=(μ j:ℂ) • e j at hj
  rw [he] at hi
  obtain ⟨c,hc⟩ := eigenvectors_proportional hL hT hi hj (H.hasEigenvector_eigenvectorBasis rfl j).2
  by_contra hn
  have h := congrArg (fun x => e.toBasis.repr x i) hc
  change e.toBasis.repr (e.toBasis i) i=e.toBasis.repr (c • e.toBasis j) i at h
  simp [hn] at h

end KdVFull.Spectrum
