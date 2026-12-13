module
public import KdVFull.Spectrum.UnobservableNoncritical
public import KdV.Operator.ComplexGraph
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section
open Set MeasureTheory KdV Complex Module
open scoped InnerProduct
namespace KdVFull.Spectrum

/-- Complexification inside the physical complex L² Hilbert space. -/
def complexStates {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : Submodule ℂ (IntervalCL2 L) where
  carrier := {z | rePart L z ∈ conservativeStates hL hT ∧ imPart L z ∈ conservativeStates hL hT}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨zr,zi⟩ ⟨wr,wi⟩
    exact ⟨by rw [map_add]; exact Submodule.add_mem _ zr wr,by rw [map_add]; exact Submodule.add_mem _ zi wi⟩
  smul_mem' := by
    rintro c z ⟨zr,zi⟩
    exact ⟨by rw [re_complex_smul]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ zr) (Submodule.smul_mem _ _ zi),
      by rw [im_complex_smul]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ zi) (Submodule.smul_mem _ _ zr)⟩

def partsEquiv {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    complexStates hL hT ≃ₗ[ℝ] (conservativeStates hL hT × conservativeStates hL hT) where
  toFun z := (⟨rePart L z.val,z.property.1⟩,⟨imPart L z.val,z.property.2⟩)
  invFun v := ⟨embedReal L v.1.val+I • embedReal L v.2.val,by
    change rePart L _ ∈ _ ∧ imPart L _ ∈ _
    simp [re_complex_smul,im_complex_smul]⟩
  left_inv z := Subtype.ext (complex_ext (by simp [re_complex_smul]) (by simp [im_complex_smul]))
  right_inv v := Prod.ext (Subtype.ext (by simp [re_complex_smul])) (Subtype.ext (by simp [im_complex_smul]))
  map_add' z w := Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' c z := Prod.ext (Subtype.ext (map_smul _ c _)) (Subtype.ext (map_smul _ c _))

instance complexStatesFiniteReal {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    FiniteDimensional ℝ (complexStates hL hT) := by
  let : FiniteDimensional ℝ (conservativeStates hL hT) := conservativeStates_finite hL hT
  exact FiniteDimensional.of_injective (partsEquiv hL hT).toLinearMap (partsEquiv hL hT).injective

instance complexStatesFinite {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    FiniteDimensional ℂ (complexStates hL hT) := Module.Finite.of_restrictScalars_finite ℝ ℂ _

theorem complexStates_finrank {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    finrank ℂ (complexStates hL hT)=finrank ℝ (unreachable hL.le hT.le) := by
  let W := conservativeStates hL hT
  let M := (boundaryObservation hL hT).ker
  let : FiniteDimensional ℝ W := conservativeStates_finite hL hT
  let equiv : W ≃ₗ[ℝ] M := {
    toFun := fun x => ⟨reflectState L x.val,x.property⟩
    invFun := fun x => ⟨reflectState L x.val,by
      change boundaryObservation hL hT (reflectState L (reflectState L x.val))=0
      rw [reflectState_twice]; exact x.property⟩
    left_inv := fun x => Subtype.ext (reflectState_twice x.val)
    right_inv := fun x => Subtype.ext (reflectState_twice x.val)
    map_add' := fun x y => Subtype.ext (map_add _ _ _)
    map_smul' := fun c x => Subtype.ext (map_smul _ c _) }
  rw [unreachable_eq_observation_kernel hL hT,←equiv.finrank_eq]
  have p := (partsEquiv hL hT).finrank_eq
  rw [Module.finrank_prod,←Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex] at p
  change finrank ℂ (complexStates hL hT)=finrank ℝ (conservativeStates hL hT)
  omega

def complexGenerator {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    complexStates hL hT →ₗ[ℂ] complexStates hL hT := by
  let W := conservativeStates hL hT
  let : FiniteDimensional ℝ W := conservativeStates_finite hL hT
  let A := W.subtypeL.comp ((conservativeGenerator hL hT).toContinuousLinearMap.comp W.orthogonalProjectionOnto)
  let G := complexify A
  apply G.toLinearMap.restrict
  intro z hz
  obtain ⟨a,b⟩ := complexify_parts A z
  exact ⟨a ▸ (conservativeGenerator hL hT (W.orthogonalProjectionOnto _)).property,
    b ▸ (conservativeGenerator hL hT (W.orthogonalProjectionOnto _)).property⟩

theorem complexGenerator_parts {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (z : complexStates hL hT) :
    rePart L (complexGenerator hL hT z).val=(conservativeGenerator hL hT (partsEquiv hL hT z).1).val ∧
    imPart L (complexGenerator hL hT z).val=(conservativeGenerator hL hT (partsEquiv hL hT z).2).val := by
  let W := conservativeStates hL hT
  let : FiniteDimensional ℝ W := conservativeStates_finite hL hT
  let A := W.subtypeL.comp ((conservativeGenerator hL hT).toContinuousLinearMap.comp W.orthogonalProjectionOnto)
  obtain ⟨a,b⟩ := complexify_parts A z.val
  change rePart L (complexify A z.val)=_ ∧ imPart L (complexify A z.val)=_
  rw [a,b]
  constructor
  · exact congrArg (fun x : W => (conservativeGenerator hL hT x).val) (W.orthogonalProjectionOnto_mem_subspace_eq_self (partsEquiv hL hT z).1)
  · exact congrArg (fun x : W => (conservativeGenerator hL hT x).val) (W.orthogonalProjectionOnto_mem_subspace_eq_self (partsEquiv hL hT z).2)

end KdVFull.Spectrum
