module

public import KdVFull.Static.DirichletContinuity
public import KdVFull.Static.TrialMass

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace KdVFull.Static

def freeFrequency (L : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)*Real.pi/L

private def wave (k x : ℝ) : ℝ := Real.sin (k*x)
private def waveSlope (k x : ℝ) : ℝ := k*Real.cos (k*x)

private theorem waveSmooth (k : ℝ) : ContDiff ℝ ∞ (wave k) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
private theorem slopeSmooth (k : ℝ) : ContDiff ℝ ∞ (waveSlope k) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
private theorem dWave (k x : ℝ) : HasDerivAt (wave k) (waveSlope k x) x := by
  convert (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1
  · rfl
  · simp [waveSlope,mul_comm]
private theorem dSlope (k x : ℝ) : HasDerivAt (waveSlope k) (-(k^2)*wave k x) x := by
  convert ((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul k using 1
  · rfl
  · dsimp [wave]
    ring

private theorem weakOfDeriv {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x, HasDerivAt f (g x) x) : HasIntervalWeakDeriv L f g := by
  apply (weakDeriv_iff_primitive hL (continuousOn_interval_memLp cf.continuousOn)
    (continuousOn_interval_memLp cg.continuousOn)).mpr
  refine ⟨f 0,.of_forall (fun x => ?_)⟩
  change f x = f 0+∫ t in 0..x,g t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (cg.intervalIntegrable 0 x)]
  ring

theorem freeWaveEigenvalue {L : ℝ} (hL : 0 < L) (j : ℕ) :
    (freeFrequency L j)^2 ∈ dirichletEigenvalues hL 0 := by
  let k := freeFrequency L j
  have hk : 0 < k := div_pos (mul_pos (by positivity) Real.pi_pos) hL
  have hh : k*L = ((j+1 : ℕ):ℝ)*Real.pi := by
    dsimp [k,freeFrequency]
    rw [div_mul_cancel₀ _ hL.ne']
    push_cast
    rfl
  have h0 : wave k 0 = 0 := by simp [wave]
  have hr : wave k L = 0 := by rw [wave,hh,Real.sin_nat_mul_pi]
  let f := wave k
  let p := waveSlope k
  let q := fun x => -(k^2)*f x
  have cf := (waveSmooth k).continuous
  have cp := (slopeSmooth k).continuous
  have cq : Continuous q := continuous_const.mul cf
  let mf := continuousOn_interval_memLp (L := L) cf.continuousOn
  let mp := continuousOn_interval_memLp (L := L) cp.continuousOn
  let mq := continuousOn_interval_memLp (L := L) cq.continuousOn
  let u := mf.toLp
  let v := mp.toLp
  let Q := mq.toLp
  have H (x : ℝ) (hx : x ∈ Icc 0 L) : (∫ t in 0..x,v t) = f x := by
    have he : (∫ t in 0..x,v t) = ∫ t in 0..x,p t := by
      simp only [intervalIntegral.integral_of_le hx.1,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) mp.coeFn_toLp)
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dWave k t) (cp.intervalIntegrable 0 x)]
    simp [h0,f]
  have hd : DirichletSlice L u v := by
    refine ⟨?_,(H L ⟨hL.le,le_rfl⟩).trans hr⟩
    filter_upwards [mf.coeFn_toLp,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
    exact hx.trans (H x (Ioo_subset_Icc_self hi)).symm
  obtain ⟨d,hd1,hd2⟩ := formState_surjectiveOnSlices hL.le hd
  have hq := weakOfDeriv hL cp cq (dSlope k)
  have hu : u ≠ 0 := by
    intro hz
    have hae : f =ᵐ[intervalMeasure L] (0:ℝ → ℝ) := by
      have ht : ⇑u =ᵐ[intervalMeasure L] f := mf.coeFn_toLp
      rw [hz] at ht
      exact ht.symm.trans (Lp.coeFn_zero ..)
    have he := interval_trace_unique hL hae cf.continuousOn continuousOn_const
    have hx : 0 ∈ Icc (0:ℝ) L := left_mem_Icc.mpr hL.le
    have hD := derivWithin_congr he (he hx)
    rw [(dWave k 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL 0 hx)] at hD
    change waveSlope k 0 = derivWithin (fun _ : ℝ => (0:ℝ)) _ 0 at hD
    simp [waveSlope,hk.ne'] at hD
  refine ⟨u,hu,d,Q,hd1,?_,?_⟩
  · rw [hd2]
    exact hq.congr_ae mp.coeFn_toLp.symm mq.coeFn_toLp.symm
  · have hp0 : potentialTimesState hL.le 0 d = 0 := (spatialProductCLM hL.le d.val).map_zero
    rw [hp0,sub_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (k^2) u,Lp.coeFn_neg Q,mf.coeFn_toLp,mq.coeFn_toLp] with x hs hn hf hq'
    change (k^2 • u : IntervalL2 L) x = (-Q) x
    rw [hs,Pi.smul_apply,smul_eq_mul,hn,Pi.neg_apply]
    change k^2 * u x = -(Q x)
    change u x = f x at hf
    change Q x = -(k^2)*f x at hq'
    rw [hf,hq']
    ring

theorem freeEigenProfileSine {L : ℝ} (hL : 0 < L) {u : IntervalL2 L} {ell : ℝ} (hu : u ≠ 0)
    (hg : dirichletOperatorGraph hL.le 0 u (ell • u)) (P : DirichletEigenProfile 0 u ell) :
    0 < ell ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Icc (0:ℝ) L, P.value x = c*Real.sin (Real.sqrt ell*x) := by
  obtain ⟨d,hd,H⟩ := differentialEigenpair_weak hL hg
  have h0 : potentialTimesState hL.le 0 d = 0 := (spatialProductCLM hL.le d.val).map_zero
  have h := H d
  rw [hd,h0,inner_zero_left,sub_zero,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have hd0 : d ≠ 0 := by intro hz; rw [hz,map_zero] at hd; exact hu hd.symm
  have hpos : 0 < ell := pos_of_mul_pos_left (h ▸ sq_pos_of_pos (norm_pos_iff.mpr hd0)) (sq_nonneg _)
  let k := Real.sqrt ell
  have hk : 0 < k := Real.sqrt_pos.mpr hpos
  let c := P.slope 0/k
  have hc := div_ne_zero (P.slope_ne_zero hL hu) hk.ne'
  let U := fun x => P.value x-c*wave k x
  let V := fun x => P.slope x-c*waveSlope k x
  have ua := P.valueAC.sub (((waveSmooth k).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval.const_mul c)
  have va := P.slopeAC.sub (((slopeSmooth k).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval.const_mul c)
  have U0 : U 0 = 0 := by simp [U,P.left,wave]
  have V0 : V 0 = 0 := by simp [V,waveSlope,c,div_mul_cancel₀ _ hk.ne']
  have h1 (x : ℝ) : HasDerivAt U (V x) x := (P.derivative x).sub ((dWave k x).const_mul c)
  have h2 : ∀ᵐ x ∂intervalMeasure L, HasDerivAt V (-((0 : IntervalL2 L) x+ell)*U x) x := by
    filter_upwards [P.equation,Lp.coeFn_zero (E := ℝ) 2 (intervalMeasure L)] with x hp hz
    convert hp.sub ((dSlope k x).const_mul c) using 1
    simp only [hz,Pi.zero_apply,zero_add,U]
    dsimp only [k]
    rw [Real.sq_sqrt hpos.le]
    ring
  have H0 := dirichletInitialValueUnique hL 0 ell ua va U0 V0 (.of_forall h1) h2
  exact ⟨hpos,c,hc,fun x hx => sub_eq_zero.mp (H0 x hx).1⟩

private theorem freeSpectralRange {L : ℝ} (hL : 0 < L) {ell : ℝ} (he : ell ∈ dirichletEigenvalues hL 0) :
    ∃ j : ℕ, (freeFrequency L j)^2 = ell := by
  obtain ⟨u,hu,hg⟩ := he
  obtain ⟨P⟩ := existsDirichletEigenProfile hL 0 u ell hg
  obtain ⟨hpos,c,hc,hP⟩ := freeEigenProfileSine hL hu hg P
  have hh := hP L ⟨hL.le,le_rfl⟩
  rw [P.right] at hh
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hh.symm).resolve_left hc)
  have hmp : 0 < (m:ℝ) := pos_of_mul_pos_left (hm.symm ▸ mul_pos (Real.sqrt_pos.mpr hpos) hL) Real.pi_pos.le
  have hm' : 0 < m := by exact_mod_cast hmp
  have hmNat : (m.toNat : ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm'.le
  have hpNat : 0 < m.toNat := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpNat.ne'
  refine ⟨j,?_⟩
  have hk : freeFrequency L j = Real.sqrt ell := by
    apply (div_eq_iff hL.ne').mpr
    rw [← hm,← hmNat,hj]
    push_cast
    rfl
  rw [hk,Real.sq_sqrt hpos.le]

/-- Exact free Dirichlet spectrum in the same order used by the perturbed
min–max theorem; j=0 denotes the first eigenvalue. -/
theorem orderedValue_free {L : ℝ} (hL : 0 < L) (j : ℕ) :
    orderedValue hL 0 j = (freeFrequency L j)^2 := by
  let F : ℕ → dirichletEigenvalues hL 0 := fun i => ⟨_,freeWaveEigenvalue hL i⟩
  have hmono : StrictMono F := by
    intro i m him
    change (freeFrequency L i)^2 < (freeFrequency L m)^2
    have hi : 0 < freeFrequency L i := div_pos (mul_pos (by positivity) Real.pi_pos) hL
    have hfreq : freeFrequency L i < freeFrequency L m := by
      unfold freeFrequency
      gcongr
    nlinarith [mul_pos hi (sub_pos.mpr hfreq),sq_nonneg (freeFrequency L m-freeFrequency L i)]
  have hsur : Function.Surjective F := fun e =>
    (freeSpectralRange hL e.property).imp (fun i hi => Subtype.ext hi)
  let iso := hmono.orderIsoOfSurjective F hsur
  let perm := (dirichletEigenvalueOrder hL 0).trans iso.symm
  have le1 := perm.strictMono.id_le j
  have le2 := perm.symm.strictMono.id_le (perm j)
  rw [perm.symm_apply_apply] at le2
  have hj : perm j = j := le_antisymm le2 le1
  have he := congrArg iso hj
  change iso (iso.symm (dirichletEigenvalueOrder hL 0 j)) = iso j at he
  rw [iso.apply_symm_apply] at he
  exact congrArg Subtype.val he

end KdVFull.Static
