module
public import KdVFull.Spectrum.ObservationRange

@[expose] public section
noncomputable section
open Set KdV Module
namespace KdVFull.Spectrum

def conservativeStates {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : Submodule ℝ (IntervalL2 L) :=
  ((boundaryObservation hL hT).comp (reflectState L).toContinuousLinearMap).ker

theorem conservativeStates_finite {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    FiniteDimensional ℝ (conservativeStates hL hT) := by
  let V := (boundaryObservation hL hT).ker
  let : FiniteDimensional ℝ V := by
    change FiniteDimensional ℝ (boundaryObservation hL hT).ker
    rw [←unreachable_eq_observation_kernel hL hT]
    exact unreachable_finiteDimensional hL hT
  let F : conservativeStates hL hT →ₗ[ℝ] V := ((reflectState L).toLinearMap.comp
    (conservativeStates hL hT).subtype).codRestrict V (fun x => x.property)
  exact FiniteDimensional.of_injective F (fun x y h => Subtype.ext ((reflectState L).injective (congrArg Subtype.val h)))

theorem conservativeStates_iff {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : IntervalL2 L) :
    x ∈ conservativeStates hL hT ↔ ‖forward L hL T x‖=‖x‖ := by
  have h := observed_energy hL hT x
  change boundaryObservation hL hT (reflectState L x)=0 ↔ _
  constructor
  · intro hx; rw [hx] at h; simpa using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using h)
  · intro hx; rw [hx] at h
    apply norm_eq_zero.mp
    nlinarith

theorem forward_norm_antitone {L : ℝ} (hL : 0 < L) (x : IntervalL2 L) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : ‖forward L hL b x‖ ≤ ‖forward L hL a x‖ := by
  let R := Linear.positiveFamily hL
  have h := R.homogeneous_contraction hL (sub_nonneg.mpr hab) (forward L hL a x)
  change ‖R.homogeneous (b-a) (R.homogeneous a x)‖ ≤ _ at h
  rwa [←R.homogeneous_add_time hL (sub_nonneg.mpr hab) ha,sub_add_cancel] at h

theorem conservativeStates_antitone {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) : conservativeStates hL hb ≤ conservativeStates hL ha := by
  intro x hx
  apply (conservativeStates_iff hL ha x).mpr
  apply le_antisymm ((Linear.positiveFamily hL).homogeneous_contraction hL ha.le x)
  rw [←(conservativeStates_iff hL hb x).mp hx]
  exact forward_norm_antitone hL x ha.le hab

private theorem plateau {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ r : ℝ, ∃ hr : 0 < r, r<T ∧ ∃ δ : ℝ, ∃ hd : 0 < δ,
      conservativeStates hL (add_pos hr hd)=conservativeStates hL hr := by
  classical
  let p := fun n : ℕ => ∃ t : ℝ, ∃ ht : 0<t, t<T ∧ finrank ℝ (conservativeStates hL ht)=n
  have ex : ∃ n, p n := ⟨_,T/2,half_pos hT,half_lt_self hT,rfl⟩
  obtain ⟨r,hr,hrT,er⟩ := Nat.find_spec ex
  let δ := (T-r)/2
  have hd : 0<δ := half_pos (sub_pos.mpr hrT)
  have hs := add_pos hr hd
  have hsT : r+δ<T := by dsimp [δ]; linarith
  have em := Nat.find_min' ex (show p (finrank ℝ (conservativeStates hL hs)) from ⟨r+δ,hs,hsT,rfl⟩)
  let : FiniteDimensional ℝ (conservativeStates hL hr) := conservativeStates_finite hL hr
  exact ⟨r,hr,hrT,δ,hd,Submodule.eq_of_le_of_finrank_le (conservativeStates_antitone hL hr hs (by linarith)) (er ▸ em)⟩

/-- A finite-dimensional plateau in the decreasing family forces every
lossless finite-horizon trajectory to be lossless for all positive times. -/
theorem conservativeStates_permanent {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : IntervalL2 L)
    (hx : x ∈ conservativeStates hL hT) {t : ℝ} (ht : 0 ≤ t) :
    ‖forward L hL t x‖=‖x‖ := by
  let R := Linear.positiveFamily hL
  obtain ⟨r,hr,hrT,δ,hd,e⟩ := plateau hL hT
  have hxr := conservativeStates_antitone hL hr hT hrT.le hx
  have step {y : IntervalL2 L} (hy : y ∈ conservativeStates hL hr) {s : ℝ} (hs : 0 ≤ s) (hsd : s ≤ δ) :
      forward L hL s y ∈ conservativeStates hL hr ∧ ‖forward L hL s y‖=‖y‖ := by
    have hh : y ∈ conservativeStates hL (add_pos hr hd) := e.symm ▸ hy
    have bound := (conservativeStates_iff hL (add_pos hr hd) y).mp hh
    have mid := forward_norm_antitone hL y (add_nonneg hr.le hs) (show r+s ≤ r+δ by linarith)
    have sm := forward_norm_antitone hL y hs (show s ≤ r+s by linarith)
    have small := R.homogeneous_contraction hL hs y
    have e₁ : ‖forward L hL s y‖=‖y‖ := le_antisymm small (bound ▸ mid.trans sm)
    refine ⟨(conservativeStates_iff hL hr _).mpr ?_,e₁⟩
    change ‖R.homogeneous r (R.homogeneous s y)‖=_
    rw [←R.homogeneous_add_time hL hr.le hs,e₁]
    exact le_antisymm (R.homogeneous_contraction hL (add_nonneg hr.le hs) y) (bound ▸ mid)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg ht hd.le) hn
  let s := t/n
  have hs : 0 ≤ s := div_nonneg ht hn'.le
  have hsd : s ≤ δ := (div_le_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ hd).mp hn])
  have induction_step (k : ℕ) : forward L hL (k*s) x ∈ conservativeStates hL hr ∧ ‖forward L hL (k*s) x‖=‖x‖ := by
    induction k with
    | zero => simpa [forward,(Linear.positiveFamily hL).homogeneous_zero hL] using hxr
    | succ k ih =>
      obtain ⟨a,b⟩ := step ih.1 hs hsd
      have law : forward L hL ((k+1:ℕ)*s) x=forward L hL s (forward L hL (k*s) x) := by
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
        exact R.homogeneous_add_time hL hs (mul_nonneg (Nat.cast_nonneg _) hs) x
      exact ⟨law ▸ a,law ▸ b.trans ih.2⟩
  have en : (n:ℝ)*s=t := by dsimp [s]; field_simp
  exact en ▸ (induction_step n).2

theorem conservativeStates_invariant {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {x : IntervalL2 L}
    (hx : x ∈ conservativeStates hL hT) {t : ℝ} (ht : 0 ≤ t) :
    forward L hL t x ∈ conservativeStates hL hT := by
  apply (conservativeStates_iff hL hT _).mpr
  change ‖(Linear.positiveFamily hL).homogeneous T ((Linear.positiveFamily hL).homogeneous t x)‖=_
  rw [←(Linear.positiveFamily hL).homogeneous_add_time hL hT.le ht,
    conservativeStates_permanent hL hT x hx ht]
  exact conservativeStates_permanent hL hT x hx (add_nonneg hT.le ht)

end KdVFull.Spectrum
