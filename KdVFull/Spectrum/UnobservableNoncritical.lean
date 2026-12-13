module
public import KdVFull.Spectrum.UnobservablePair
public import KdVFull.Spectrum.UnobservableMode

@[expose] public section
noncomputable section
open Set MeasureTheory KdV Complex
namespace KdVFull.Spectrum

private def asComplex (f g : ℝ → ℝ) (s : ℝ) : ℂ := (f s:ℂ)+(g s:ℂ)*I

private theorem asComplex_deriv {L s : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivWithinAt f u (Icc 0 L) s) (hg : HasDerivWithinAt g v (Icc 0 L) s) :
    HasDerivWithinAt (asComplex f g) ((u:ℂ)+(v:ℂ)*I) (Icc 0 L) s :=
  hf.ofReal_comp.add (hg.ofReal_comp.mul_const I)

/-- An actual nonzero unreachable state forces a smooth complex
overdetermined eigenmode of the spatial KdV differential operator. -/
theorem unreachable_implies_mode {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hn : unreachable hL.le hT.le≠⊥) : ∃ lam : ℂ, Nonempty (OverdeterminedMode L lam) := by
  have hc : conservativeStates hL hT≠⊥ := by
    intro e
    apply hn
    rw [unreachable_eq_observation_kernel hL hT]
    apply eq_bot_iff.mpr
    intro x hx
    have mem : reflectState L x ∈ conservativeStates hL hT := by
      change boundaryObservation hL hT (reflectState L (reflectState L x))=0
      rwa [reflectState_twice]
    rw [e] at mem
    have z : reflectState L x=0 := mem
    exact (reflectState L).injective (z.trans (map_zero _).symm)
  obtain ⟨b,u,v,hu,du,dv⟩ := conservative_pair hL hT hc
  obtain ⟨U⟩ := invisibleJet_exists hL hT u
  obtain ⟨V⟩ := invisibleJet_exists hL hT v
  have eu : ⇑(conservativeGenerator hL hT u).val =ᵐ[intervalMeasure L] fun t => b*V.v t := by
    rw [du]
    exact (Lp.coeFn_smul b v.val).trans (V.xv.const_smul b)
  have ev : ⇑(conservativeGenerator hL hT v).val =ᵐ[intervalMeasure L] fun t => -b*U.v t := by
    rw [dv]
    exact (Lp.coeFn_smul (-b) u.val).trans (U.xv.const_smul (-b))
  have U' := U.derivatives hL (continuousOn_const.mul V.cv) eu
  have V' := V.derivatives hL (continuousOn_const.mul U.cv) ev
  let lam := -(b:ℂ)*I
  refine ⟨lam,mode_of_interval_jet hL lam (asComplex U.v V.v) (asComplex U.p V.p) (asComplex U.q V.q)
    (fun s hs => asComplex_deriv (U' s hs).1 (V' s hs).1)
    (fun s hs => asComplex_deriv (U' s hs).2.1 (V' s hs).2.1) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro s hs
    convert asComplex_deriv (U' s hs).2.2 (V' s hs).2.2 using 1
    dsimp [asComplex,lam]
    push_cast
    linear_combination -((b:ℂ)*(V.v s:ℂ))*(I_sq)
  · simp [asComplex,U.left.1,V.left.1]
  · simp [asComplex,U.left.2,V.left.2]
  · simp [asComplex,U.right.1,V.right.1]
  · simp [asComplex,U.right.2,V.right.2]
  · by_contra! hzero
    apply hu
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [U.xv,Lp.coeFn_zero ℝ 2 (intervalMeasure L),ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs hz hm
    have re := congrArg Complex.re (hzero s (Ioo_subset_Icc_self hm))
    simp [asComplex] at re
    exact hs.trans (re.trans hz.symm)

/-- Exact L² boundary controllability for the linear KdV at every
noncritical length and every positive time, in the physical weak formulation. -/
theorem noncritical_exact_controllability {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hn : ∀ k l : ℕ, 0<k → 0<l → L≠KdV.Spectrum.length k l) :
    Function.Surjective (terminalControl hL hT) := by
  apply (exact_controllability_iff hL hT).mpr
  by_contra he
  obtain ⟨lam,⟨M⟩⟩ := unreachable_implies_mode hL hT he
  obtain ⟨k,l,hk,hl,e,_⟩ := M.critical_length hL
  exact hn k l hk hl e

theorem noncritical_reachable_all {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hn : ∀ k l : ℕ, 0<k → 0<l → L≠KdV.Spectrum.length k l) :
    linearReachable hL.le hT.le=univ := by
  rw [reachable_range hL hT]
  exact Set.eq_univ_of_forall (noncritical_exact_controllability hL hT hn)

end KdVFull.Spectrum
