module
public import KdVFull.Spectrum.UnobservableDimension

@[expose] public section
noncomputable section
open Set KdV Complex Module KdV.Spectrum KdVFull.Arithmetic
namespace KdVFull.Spectrum

/-- The actual real unreachable space is spanned by reflected real and
imaginary parts of every complete complex modal basis. -/
theorem real_modes_span {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι ℂ (complexStates hL hT)) :
    let r := fun i => reflectState L (rePart L (B i).val)
    let v := fun i => reflectState L (imPart L (B i).val)
    Submodule.span ℝ (range r ∪ range v) = unreachable hL.le hT.le := by
  let J := (reflectState L).toLinearMap
  let P := (J.comp (rePart L).toLinearMap).comp ((complexStates hL hT).subtype.restrictScalars ℝ)
  let Q := (J.comp (imPart L).toLinearMap).comp ((complexStates hL hT).subtype.restrictScalars ℝ)
  let s := range (fun i => P (B i)) ∪ range (fun i => Q (B i))
  change Submodule.span ℝ s=_
  rw [unreachable_eq_observation_kernel hL hT]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (B i).property.1
    · exact (B i).property.2
  intro x hx
  let z : complexStates hL hT := (partsEquiv hL hT).symm (⟨reflectState L x,by
    change boundaryObservation hL hT (reflectState L (reflectState L x))=0
    rwa [reflectState_twice]⟩,0)
  have r : P z=x := by
    change reflectState L (rePart L (embedReal L (reflectState L x)+I • embedReal L 0))=x
    simp [reflectState_twice]
  rw [←r,←B.sum_repr z,map_sum]
  apply Submodule.sum_mem
  intro i _
  let c := B.repr z i
  have terms : P (c • B i)=c.re • P (B i)-c.im • Q (B i) := by
    change J (rePart L (c • (B i).val))=_
    rw [re_complex_smul,map_sub,map_smul,map_smul]; rfl
  rw [terms]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (show P (B i) ∈ s from Or.inl ⟨i,rfl⟩))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (show Q (B i) ∈ s from Or.inr ⟨i,rfl⟩))

/-- A nonredundant real modal basis of the physical unreachable space.
The complex basis is labeled by all positive ordered representations, and
the real basis consists of reflected real or imaginary components. -/
theorem unreachable_basis {k l : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    let L := length k l
    let hL := length_pos (l := l) hk
    ∃ B : OrthonormalBasis (↥(reps (form k l))) ℂ (complexStates hL hT),
      (∀ a, hermitianGenerator hL hT (B a)=((signedFrequency L a.val.1 a.val.2:ℝ):ℂ) • B a) ∧
      ∃ A : Finset (IntervalL2 L), A.card=(reps (form k l)).card ∧
        LinearIndepOn ℝ id (A : Set (IntervalL2 L)) ∧
        Submodule.span ℝ (A : Set (IntervalL2 L))=unreachable hL.le hT.le ∧
        ∀ x ∈ A, ∃ a, x=reflectState L (rePart L (B a).val) ∨ x=reflectState L (imPart L (B a).val) := by
  classical
  let hL := length_pos (l := l) hk
  obtain ⟨B,hB⟩ := arithmetic_mode_basis (l := l) hk hT
  refine ⟨B,fun a => (hB a).1,?_⟩
  let r := fun i => reflectState (length k l) (rePart (length k l) (B i).val)
  let v := fun i => reflectState (length k l) (imPart (length k l) (B i).val)
  let s := range r ∪ range v
  have e : Submodule.span ℝ s=unreachable hL.le hT.le := real_modes_span hL hT B
  let : FiniteDimensional ℝ (Submodule.span ℝ s) := e ▸ unreachable_finiteDimensional hL hT
  obtain ⟨A,sub,size,span,ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ s
  refine ⟨A,size.trans (by rw [e]; exact dimension_positive_representations hk hT),ind,span.trans e,?_⟩
  intro x hx
  rcases sub hx with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨a,Or.inl rfl⟩
  · exact ⟨a,Or.inr rfl⟩

end KdVFull.Spectrum
