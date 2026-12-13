module
public import KdVFull.Spectrum.ModeOrthogonality
public import KdVFull.Spectrum.UnobservableDimension
public import KdVFull.Spectrum.ObservationRange
public import KdVFull.Literature.LargeTimeClock

@[expose] public section
noncomputable section
open KdV KdV.Spectrum Real Set MeasureTheory KdVFull.Arithmetic
open KdVFull.Literature.LargeTime
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

private theorem pair_length {k l : ℕ} (j : StrictPair (form k l)) :
    length k l = length j.val.val.1 j.val.val.2 := by
  simp only [length,(mem_reps.mp j.val.property).2.2]

theorem strictData_exists {k l : ℕ} (j : StrictPair (form k l)) :
    ∃ F : FrequencyData (length k l) j.val.val.1 j.val.val.2, 0 < F.p := by
  rw [pair_length j]
  exact strictFrequencies (mem_reps.mp j.val.property).2.1 j.property

def strictData {k l : ℕ} (j : StrictPair (form k l)) :
    FrequencyData (length k l) j.val.val.1 j.val.val.2 := (strictData_exists j).choose

theorem strictData_pos {k l : ℕ} (j : StrictPair (form k l)) : 0 < (strictData j).p :=
  (strictData_exists j).choose_spec

theorem strictData_clock {k l : ℕ} (j : StrictPair (form k l)) :
    (strictData j).p * clockScale (form k l) = modeIndex j := by
  have hp {L : ℝ} {a b : ℕ} (e : L=length a b) (hs : b<a) (F : FrequencyData L a b) :
      F.p * clockScale (form a b) = frequencyNumerator a b := by
    subst L
    exact physical_frequency hs F
  simpa only [modeIndex,(mem_reps.mp j.val.property).2.2] using hp (pair_length j) j.property (strictData j)

private theorem strictData_distinct {k l : ℕ} {i j : StrictPair (form k l)} (h : i ≠ j) :
    (strictData i).p^2 ≠ (strictData j).p^2 := by
  intro e
  have he := (sq_eq_sq₀ (strictData_pos i).le (strictData_pos j).le).mp e
  apply h
  apply modeIndex_injective
  exact_mod_cast (strictData_clock i).symm.trans ((congrArg (· * clockScale (form k l)) he).trans (strictData_clock j))

/-- Physical cosine and negative-sine moments, in the phase convention exp(−irx). -/
def missingCoordinates {k l : ℕ} (hk : 0 < k) :
    IntervalL2 (length k l) →L[ℝ] (StrictPair (form k l) → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (innerSL ℝ (modeState (length_pos hk) (strictData i) 0)) +
    Complex.I • Complex.ofRealCLM.comp (innerSL ℝ (modeState (length_pos hk) (strictData i) (π/2)))

theorem missingCoordinates_apply {k l : ℕ} (hk : 0<k) (x : IntervalL2 (length k l))
    (i : StrictPair (form k l)) : missingCoordinates hk x i =
      Complex.mk ⟪modeState (length_pos hk) (strictData i) 0,x⟫
        ⟪modeState (length_pos hk) (strictData i) (π/2),x⟫ := by
  apply Complex.ext <;> simp [missingCoordinates,Complex.mul_re,Complex.mul_im]

theorem missingCoordinates_integrals {k l : ℕ} (hk : 0<k) (x : IntervalL2 (length k l))
    (i : StrictPair (form k l)) : let F := strictData i
    missingCoordinates hk x i = Complex.mk
      (∫ y, x y * modeJet 0 F.a F.b F.c F.p 0 0 y ∂intervalMeasure (length k l))
      (∫ y, x y * modeJet 0 F.a F.b F.c F.p (π/2) 0 y ∂intervalMeasure (length k l)) := by
  dsimp only
  rw [missingCoordinates_apply]
  exact congrArg₂ Complex.mk (intervalInner_eq _ _ (modeState_ae ..)) (intervalInner_eq _ _ (modeState_ae ..))

private def block {k l : ℕ} (hk : 0<k) (i : StrictPair (form k l)) (c : ℂ) : IntervalL2 (length k l) :=
  let u := modeState (length_pos hk) (strictData i) 0
  let v := modeState (length_pos hk) (strictData i) (π/2)
  (c.re/‖u‖^2) • u+(c.im/‖u‖^2) • v

private theorem block_moment {k l : ℕ} (hk : 0<k) (i j : StrictPair (form k l)) (c : ℂ) :
    missingCoordinates hk (block hk i c) j = if j=i then c else 0 := by
  rw [missingCoordinates_apply]
  dsimp only [block]
  simp only [inner_add_right,real_inner_smul_right]
  split_ifs with he
  · subst j
    obtain ⟨ortho,norms,nz⟩ := rotating_quadrature (length_pos hk) (strictData i)
    have rev : ⟪modeState (length_pos hk) (strictData i) (π/2),modeState (length_pos hk) (strictData i) 0⟫=0 :=
      (real_inner_comm ..).symm.trans ortho
    simp only [ortho,rev,real_inner_self_eq_norm_sq,←norms]
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)
    apply Complex.ext <;> simp [div_mul_cancel₀ _ hn]
  · have h := rotating_modes_orthogonal (length_pos hk) (strictData j) (strictData i) (strictData_distinct he)
    apply Complex.ext <;> simp [h]

private theorem block_mem {k l : ℕ} (hk : 0<k) (i : StrictPair (form k l)) (c : ℂ) {T : ℝ} (hT : 0<T) :
    block hk i c ∈ unreachable (length_pos (l:=l) hk).le hT.le :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (modeState_mem_unreachable _ _ hT _))
    (Submodule.smul_mem _ _ (modeState_mem_unreachable _ _ hT _))

theorem missingCoordinates_surjective_on {k l : ℕ} (hk : 0<k) {T : ℝ} (hT : 0<T)
    (c : StrictPair (form k l) → ℂ) : ∃ x ∈ unreachable (length_pos (l:=l) hk).le hT.le,
      missingCoordinates hk x=c := by
  classical
  refine ⟨∑ i, block hk i (c i),Submodule.sum_mem _ (fun i _ => block_mem hk _ _ hT),?_⟩
  ext1 j
  rw [map_sum,Finset.sum_apply]
  simp [block_moment]

theorem missingCoordinates_surjective {k l : ℕ} (hk : 0<k) :
    Function.Surjective (missingCoordinates (l:=l) hk) := by
  intro c
  obtain ⟨x,_,e⟩ := missingCoordinates_surjective_on hk zero_lt_one c
  exact ⟨x,e⟩


private theorem count_strict {k l : ℕ} (ns : ¬ Paper.IsStaticLength (length k l)) :
    (reps (form k l)).card=Fintype.card (StrictPair (form k l))+Fintype.card (StrictPair (form k l)) := by
  let Q := form k l
  let p := fun j : ↥(reps Q) => j.val.2 < j.val.1
  have nd (j : ↥(reps Q)) : j.val.1≠j.val.2 := by
    obtain ⟨⟨a,b⟩,h⟩ := j
    change a≠b
    rintro rfl
    obtain ⟨ha,_,e⟩ := mem_reps.mp h
    apply ns
    refine ⟨a,ha,?_⟩
    rw [←diagonal_length]
    simp only [length,e,Q]
  let s : ↥(reps Q) → ↥(reps Q) := fun j => ⟨j.val.swap,swap_mem j.property⟩
  let E : StrictPair Q ≃ {j : ↥(reps Q) // ¬ p j} := {
    toFun := fun j => ⟨s j.val,not_lt_of_ge j.property.le⟩
    invFun := fun j => ⟨s j.val,lt_of_le_of_ne (le_of_not_gt j.property) (nd j.val)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have e := Fintype.card_congr ((Equiv.sumCongr (Equiv.refl (StrictPair Q)) E).trans (Equiv.sumCompl p))
  simpa only [Fintype.card_sum,Fintype.card_coe] using e.symm

/-- At nonstatic critical lengths, precisely the physical linearly reachable states have
zero moments in every rotating plane. -/
theorem missingCoordinates_ker {k l : ℕ} (hk : 0<k) (ns : ¬ Paper.IsStaticLength (length k l))
    {T : ℝ} (hT : 0<T) :
    (missingCoordinates (l:=l) hk).ker = (terminalControl (length_pos (l:=l) hk) hT).range := by
  classical
  let M := unreachable (length_pos (l:=l) hk).le hT.le
  let W := missingCoordinates (l:=l) hk
  let : FiniteDimensional ℝ M := unreachable_finiteDimensional (length_pos hk) hT
  have dimension : Module.finrank ℝ M=Module.finrank ℝ (StrictPair (form k l) → ℂ) := by
    rw [show Module.finrank ℝ M=(reps (form k l)).card from dimension_positive_representations hk hT,
      count_strict ns,Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_two]
  let V := W.toLinearMap.comp M.subtype
  have onto : Function.Surjective V := by
    intro c
    obtain ⟨x,h,e⟩ := missingCoordinates_surjective_on hk hT c
    exact ⟨⟨x,h⟩,e⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mpr onto
  have zeroOn {y : IntervalL2 (length k l)} (hy : y∈Mᗮ) : W y=0 := by
    ext1 i
    rw [show W y i=_ from missingCoordinates_apply hk y i]
    have h := (M.mem_orthogonal y).mp hy
    apply Complex.ext
    · exact h _ (modeState_mem_unreachable _ _ hT _)
    · exact h _ (modeState_mem_unreachable _ _ hT _)
  rw [terminal_range_exact]
  ext x
  change W x=0 ↔ x∈Mᗮ
  refine ⟨?_,zeroOn⟩
  intro hx
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.exists_add_mem_mem_orthogonal (K:=M) x
  have y0 : y=0 := by
    have h : V ⟨y,hy⟩ = V 0 := by
      rw [map_zero]
      change W y=0
      simpa [e,map_add,zeroOn hz] using hx
    exact congrArg Subtype.val (inj h)
  simpa [e,y0] using hz

end KdVFull.Spectrum
