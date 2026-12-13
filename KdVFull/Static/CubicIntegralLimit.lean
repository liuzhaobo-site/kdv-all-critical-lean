module
public import KdVFull.Static.CubicCascade

@[expose] public section
noncomputable section
open KdV Set MeasureTheory Filter
open scoped Topology
namespace KdVFull.Static

private def familyProfile {T : ℝ} (f : ℝ → ℝ → ℝ)
    (cf : Continuous (fun p : ℝ × Icc (0:ℝ) T => f p.1 p.2)) (s : ℝ) : OnSegment T ℝ :=
  ⟨fun t => f s t,cf.comp (continuous_const.prodMk continuous_id)⟩

private theorem familyProfile_continuous {T : ℝ} (f : ℝ → ℝ → ℝ)
    (cf : Continuous (fun p : ℝ × Icc (0:ℝ) T => f p.1 p.2)) : Continuous (familyProfile f cf) :=
  ContinuousMap.continuous_of_continuous_uncurry _ cf

private theorem primitive_eval {T : ℝ} (hT : 0≤T) {f : ℝ → ℝ} (v : OnSegment T ℝ)
    (vf : ∀ t : Icc (0:ℝ) T, v t = f t) (t : Icc (0:ℝ) T) :
    primitiveProfileCLM hT (profileToLp hT v) t = ∫ x in (0:ℝ)..t.val,f x := by
  change integralAt t (profileToLp hT v) = _
  rw [integralAt_eq]
  apply interval_integral_congr_from_ae t.property
  filter_upwards [profileToLp_ae hT v,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  rw [hx]
  change v (projIcc 0 T hT x) = _
  rw [projIcc_of_mem hT (Ioo_subset_Icc_self hi)]
  exact vf _

/-- Take the small-parameter limit under both time integrals. Joint
continuity on the compact time segment gives continuity in the uniform norm. -/
theorem cubicIntegratingFactorLimit {T : ℝ} (hT : 0≤T) (B S : ℝ → ℝ → ℝ)
    (cb : Continuous (fun p : ℝ × Icc (0:ℝ) T => B p.1 p.2))
    (cs : Continuous (fun p : ℝ × Icc (0:ℝ) T => S p.1 p.2))
    (zero : ∀ t ∈ Icc 0 T, B 0 t = 0)
    (loops : ∀ s : ℝ, s≠0 → (∫ t in 0..T, Real.exp (-(4*∫ x in 0..t,B s x))*S s t) = 0) :
    (∫ t in 0..T,S 0 t) = 0 := by
  let b := familyProfile B cb
  let D := fun s => primitiveProfileCLM hT (profileToLp hT (b s))
  have cd : Continuous D := (primitiveProfileCLM hT).continuous.comp
    ((profileToLp hT).continuous.comp (familyProfile_continuous B cb))
  have cval : Continuous (fun p : ℝ × Icc (0:ℝ) T => D p.1 p.2) :=
    continuous_eval.comp ((cd.comp continuous_fst).prodMk continuous_snd)
  let W := fun s t => Real.exp (-(4*∫ x in (0:ℝ)..t,B s x))*S s t
  have cw : Continuous (fun p : ℝ × Icc (0:ℝ) T => W p.1 p.2) := by
    apply (((continuous_const.mul cval).neg.rexp).mul cs).congr
    rintro ⟨s,t⟩
    change Real.exp (-(4*D s t))*S s t = _
    rw [show D s t = _ from primitive_eval hT (b s) (fun _ => rfl) t]
  let w := familyProfile W cw
  let J := fun s => rightTraceCLM hT (profileToLp hT (w s))
  have cj : Continuous J := (rightTraceCLM hT).continuous.comp
    ((profileToLp hT).continuous.comp (familyProfile_continuous W cw))
  have idJ (s : ℝ) : J s = ∫ t in 0..T,W s t :=
    primitive_eval hT (w s) (fun _ => rfl) ⟨T,hT,le_rfl⟩
  have hole : J =ᶠ[𝓝[≠] (0:ℝ)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ)] with s hs
    exact (idJ s).trans (loops s hs)
  have got : J 0 = 0 := tendsto_nhds_unique (cj.continuousWithinAt (x := 0) (s := {0}ᶜ))
    (tendsto_const_nhds.congr' hole.symm)
  rw [idJ] at got
  convert got using 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  have iz : (∫ x in (0:ℝ)..t,B 0 x) = 0 := by
    apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    exact zero x (uIcc_subset_Icc ⟨le_rfl,hT⟩ ht hx)
  simp [W,iz]

end KdVFull.Static
