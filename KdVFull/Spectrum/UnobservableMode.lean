module
public import KdVFull.Spectrum.UnobservableBoundary
public import KdVFull.Spectrum.SpectralQuantization

@[expose] public section
noncomputable section
open Set MeasureTheory intervalIntegral KdV KdVFull.Static.CubicProfiles
open scoped ContDiff
namespace KdVFull.Spectrum

private abbrev Jet := ℂ × ℂ × ℂ
private def modeSystem (lam : ℂ) : Jet →L[ℝ] Jet :=
  let X := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let V := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let Q := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  (V.prod (Q.prod (lam • X - V))).restrictScalars ℝ

/-- Continue the physical C¹ spatial jet by its constant-coefficient
system, producing the globally smooth profile used by the quantization proof. -/
theorem mode_of_interval_jet {L : ℝ} (hL : 0 < L) (lam : ℂ) (w p q : ℝ → ℂ)
    (dw : ∀ s ∈ Icc 0 L, HasDerivWithinAt w (p s) (Icc 0 L) s)
    (dp : ∀ s ∈ Icc 0 L, HasDerivWithinAt p (q s) (Icc 0 L) s)
    (dq : ∀ s ∈ Icc 0 L, HasDerivWithinAt q (lam*w s-p s) (Icc 0 L) s)
    (w0 : w 0=0) (p0 : p 0=0) (wL : w L=0) (pL : p L=0)
    (nz : ∃ s ∈ Icc 0 L, w s≠0) : Nonempty (OverdeterminedMode L lam) := by
  let B := modeSystem lam
  let u := fun s => (w s,p s,q s)
  let z := fun s : ℝ => NormedSpace.exp (s • B) (u 0)
  have e0 : z 0=u 0 := by
    change NormedSpace.exp ((0:ℝ) • B) (u 0)=u 0
    rw [zero_smul ℝ B,NormedSpace.exp_zero]
    rfl
  have du (s : ℝ) (hs : s ∈ Icc 0 L) : HasDerivWithinAt u (B (u s)) (Icc 0 L) s :=
    (dw s hs).prodMk ((dp s hs).prodMk (dq s hs))
  have dz (s : ℝ) : HasDerivAt z (B (z s)) s := by
    simpa [z] using (hasDerivAt_exp_smul_const' B s).clm_apply (hasDerivAt_const s (u 0))
  have ez : EqOn z u (Icc 0 L) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => B) (s := fun _ => univ)
      (fun _ _ => B.lipschitzWith.lipschitzOnWith) (fun s _ => (dz s).continuousAt.continuousWithinAt)
      (fun s _ => (dz s).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun s hs => (du s hs).continuousWithinAt) _ (fun _ _ => mem_univ _) e0
    intro s hs
    exact (du s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have ce : ContDiff ℝ ∞ (NormedSpace.exp : (Jet →L[ℝ] Jet) → _) := by
    exact contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have cz : ContDiff ℝ ∞ z := (ce.comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const
  let f : S := ⟨fun s => (z s).1,cz.fst⟩
  have f₁ (s : ℝ) : (D f).val s=(z s).2.1 :=
    ((ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt s (dz s)).deriv
  have f₂ (s : ℝ) : (D (D f)).val s=(z s).2.2 := by
    change deriv (D f).val s=_
    rw [funext f₁]
    exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt s (dz s))).deriv
  have f₃ (s : ℝ) : (D (D (D f))).val s=lam*(z s).1-(z s).2.1 := by
    change deriv (D (D f)).val s=_
    rw [funext f₂]
    exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt s (dz s))).deriv
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · obtain ⟨s,hs,ne⟩ := nz
    exact ⟨s,hs,by change (z s).1≠0; rw [ez hs]; exact ne⟩
  · intro s _
    change (D f).val s+(D (D (D f))).val s=lam*(z s).1
    rw [f₁,f₃]; ring
  · change (z 0).1=0 ∧ (D f).val 0=0
    rw [f₁,e0]; exact ⟨w0,p0⟩
  · change (z L).1=0 ∧ (D f).val L=0
    rw [f₁,ez ⟨hL.le,le_rfl⟩]; exact ⟨wL,pL⟩

private theorem jet_derivative {L : ℝ} (hL : 0 < L) {v p d : ℝ → ℝ} (cp : ContinuousOn p (Icc 0 L))
    (hd : d =ᵐ[intervalMeasure L] p) (eq : ∀ t ∈ Icc 0 L, v t-v 0=∫ s in (0:ℝ)..t, d s)
    (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivWithinAt v (p t) (Icc 0 L) t := by
  let P := fun s => p (projIcc 0 L hL.le s)
  have cont : Continuous P := (continuousOn_iff_continuous_domRestrict.mp cp).comp continuous_projIcc
  have same {s : ℝ} (hs : s ∈ Icc 0 L) : P s=p s := by simp [P,projIcc_of_mem hL.le hs]
  have D := (integral_hasDerivAt_right (a := (0:ℝ)) (b := t) (cont.intervalIntegrable 0 t)
    cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt).const_add (v 0)
  rw [same ht] at D
  apply D.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  have ev := eq s hs
  rw [interval_integral_congr_from_ae hs hd] at ev
  have i : (∫ r in (0:ℝ)..s, P r)=∫ r in (0:ℝ)..s, p r :=
    intervalIntegral.integral_congr (fun r hr => same ((Icc_subset_Icc_right hs.2) (uIcc_of_le hs.1 ▸ hr)))
  change v s=v 0+_
  linarith only [ev,i]

theorem InvisibleJet.derivatives {L : ℝ} (hL : 0 < L) {x f : IntervalL2 L}
    (J : InvisibleJet x f) {g : ℝ → ℝ} (cg : ContinuousOn g (Icc 0 L)) (rg : ⇑f =ᵐ[intervalMeasure L] g)
    (t : ℝ) (ht : t ∈ Icc 0 L) :
    HasDerivWithinAt J.v (J.p t) (Icc 0 L) t ∧ HasDerivWithinAt J.p (J.q t) (Icc 0 L) t ∧
      HasDerivWithinAt J.q (g t-J.p t) (Icc 0 L) t := by
  refine ⟨jet_derivative hL J.cp (ae_eq_refl _) J.primitives t ht,jet_derivative hL J.cq (ae_eq_refl _) J.first t ht,
    jet_derivative hL (cg.sub J.cp) ?_ J.second t ht⟩
  filter_upwards [rg,J.fd] with s hs he
  change J.d s=g s-J.p s
  linarith

end KdVFull.Spectrum
