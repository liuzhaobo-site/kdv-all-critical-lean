module
public import KdVFull.Rotating.ClassicalGap
public import KdV.Paper.ClassicalAgreement
public import KdV.Control.PreparationRadius
public import KdV.Control.NguyenSolution
public import KdV.Estimates.SmoothMoment

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV KdV.Spectrum KdV.Estimates
namespace KdVFull.Rotating

def SmoothRayCylinders (L : ℝ) : Prop :=
  ∀ ψ : SmoothInput L, testState ψ ≠ 0 → ∃ R > 0, ∀ T ∈ Ioc (0:ℝ) (1/4),
    ∀ ρ : ℝ, 0 < ρ → ∀ g : SmoothInput T, ‖testState (ρ • ψ)‖+‖testState g‖ < R →
    ∃ Y : KdV.Lift.CylinderSource L T, (∀ t ∈ Icc 0 T, Y.y t L = 0 ∧ Y.y₁ t L = g t) ∧
      ∀ x ∈ Icc 0 L, Y.y 0 x = (ρ • ψ) x

/-- Preservation of the quantitative classical endpoint under strong L²
approximation of the boundary data inside one open control ball. -/
theorem strict_weak_gap_of_smooth {k l : ℕ} (hl : 0 < l) (hkl : l < k)
    (F : SmallEnergyFlow (length k l)) (smooth : SmoothRayCylinders (length k l))
    (recover : ∀ T ∈ Ioc (0:ℝ) 1, ∀ (d : NeumannData (length k l) T) (y : ℝ → IntervalL2 (length k l)),
      NguyenSolution d y → EnergySolution (length k l) T d.1 d.2 y) :
    let L := length k l
    ∃ T₀ η r c : ℝ, 0 < T₀ ∧ 0 < η ∧ 0 < r ∧ 0 < c ∧ ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧
      ∀ T, 0 < T → T ≤ T₀ → ∀ ρ, 0 < ρ → ρ < r → ∀ u : IntervalL2 T, ‖u‖ < η →
      (∃ y, NguyenSolution (ρ • testState ψ,u) y) ∧
      ∀ y, NguyenSolution (ρ • testState ψ,u) y → c*ρ ≤ ‖y T‖ := by
  let L := length k l
  have hL : 0 < L := length_pos (hl.trans hkl)
  obtain ⟨S,δ,c,hS,hS',hδ,hc,ψ,nz,classicalGap⟩ := strict_classical_gap hl hkl
  obtain ⟨R,hR,mk⟩ := smooth ψ nz
  let B := min (min R F.radius) δ
  have hB : 0 < B := lt_min (lt_min hR F.radius_pos) hδ
  have bR : B ≤ R := (min_le_left ..).trans (min_le_left ..)
  have bF : B ≤ F.radius := (min_le_left ..).trans (min_le_right ..)
  have bδ : B ≤ δ := min_le_right ..
  have hn := norm_pos_iff.mpr nz
  refine ⟨min S (1/4),B/2,B/(2*‖testState ψ‖),c,lt_min hS (by norm_num),
    by positivity,by positivity,hc,ψ,nz,?_⟩
  intro T hT short ρ hρ small u hu
  have ht : T ∈ Ioc (0:ℝ) 1 := ⟨hT,(short.trans (min_le_left ..)).trans hS'⟩
  let x := ρ • testState ψ
  have xm : ‖x‖ < B/2 := by
    have h := (lt_div_iff₀ (show 0 < 2*‖testState ψ‖ by positivity)).mp small
    dsimp only [x]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    linarith only [h]
  have smallData (v : IntervalL2 T) (hv : ‖v‖ < B/2) : ‖x‖+‖v‖ < B := by linarith only [xm,hv]
  have fu := (smallData u hu).trans_le bF
  refine ⟨⟨F.solve T x u,(F.solves T ht x u fu).nguyen hL⟩,?_⟩
  intro y hy
  rw [F.unique T ht x u fu y (recover T ht _ _ hy) ⟨hT.le,le_rfl⟩]
  apply lowerBound_of_smooth ((F.continuous_terminal T ht x).mono (fun v hv => (smallData v hv).trans_le bF)) _ hu
  rintro v ⟨g,hg⟩ hv
  have vg : testState g = v := Lp.ext ((smooth_memLp g).coeFn_toLp.trans hg.symm)
  have xi : testState (ρ • ψ) = x := testState_smul ρ ψ
  have data : ‖testState (ρ • ψ)‖+‖testState g‖ < B := by rw [xi,vg]; exact smallData v hv
  obtain ⟨Y,bd,ini⟩ := mk T ⟨hT,short.trans (min_le_right ..)⟩ ρ hρ g (data.trans_le bR)
  let Z := Y.extend hL hT
  have ey {s z : ℝ} (hs : s ∈ Icc 0 T) (hz : z ∈ Icc 0 L) : Z.y s z = Y.y s z :=
    KdV.Lift.rectExtend_eq hL hT Y.y hs hz
  have ez : ∀ s ∈ Icc 0 T, Z.y s L = 0 ∧ Z.y₁ s L = g s := by
    intro s hs
    have hz : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
    exact ⟨(ey hs hz).trans (bd s hs).1,(KdV.Lift.rectExtend_eq hL hT Y.y₁ hs hz).trans (bd s hs).2⟩
  have zi : ∀ z ∈ Icc 0 L, Z.y 0 z = (ρ • ψ) z := fun z hz => (ey ⟨le_rfl,hT.le⟩ hz).trans (ini z hz)
  obtain ⟨W,wb,wi,wr⟩ := smooth_agreement_of_field hL ht F (ρ • ψ) g (data.trans_le bF) Z ez zi
  have i₀ : W.y 0 =ᵐ[intervalMeasure L] ⇑(testState (ρ • ψ)) := by
    filter_upwards [(smooth_memLp (ρ • ψ)).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with z he hz
    exact (wi z (Ioo_subset_Icc_self hz)).trans he.symm
  have i₁ : (fun s => W.y₁ s L) =ᵐ[intervalMeasure T] ⇑(testState g) := by
    filter_upwards [(smooth_memLp g).coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with s he hs
    exact (wb s (Ioo_subset_Icc_self hs)).2.trans he.symm
  have ε : spatialL2 L (W.y 0)+spatialL2 T (fun s => W.y₁ s L) ≤ δ := by
    rw [spatialL2_eq_norm hL.le _ i₀,spatialL2_eq_norm hT.le _ i₁]
    exact data.le.trans bδ
  have bound := classicalGap hT (short.trans (min_le_left ..)) hρ.le W.restrict (fun s hs => (wb s hs).1) wi ε
  change c*ρ ≤ spatialL2 L (W.y T) at bound
  rw [spatialL2_eq_norm hL.le _ (wr T ⟨hT.le,le_rfl⟩),xi,vg] at bound
  exact bound

end KdVFull.Rotating
