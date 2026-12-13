module
public import KdVFull.Linear.Wellposedness
public import KdV.Control.ClassicalLinearBound

@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory intervalIntegral KdV KdV.Estimates
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

/- The multiplier calculation retains the factor T in the weighted energy
bound so that the reachable map is defined for every positive duration. -/
private theorem norm_slice_cont {L : ℝ} {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => spatialL2 L (f t)) := by
  apply Real.continuous_sqrt.comp
  have h' : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := hf
  exact continuous_parametric_intervalIntegral_of_continuous' (f := fun t x => (f t x)^2)
    (by change Continuous (fun p : ℝ × ℝ => (f p.1 p.2)^2); fun_prop) _ _

private theorem weighted_pair_upper {L W : ℝ} (hL : 0 ≤ L) {w y f : ℝ → ℝ}
    (hw : Continuous w) (hy : Continuous y) (hf : Continuous f)
    (hW : ∀ x ∈ Icc 0 L, |w x| ≤ W) :
    (∫ x in 0..L, 2*w x*y x*f x) ≤ 2*W*spatialL2 L y*spatialL2 L f := by
  have hW' : 0 ≤ W := (abs_nonneg _).trans (hW 0 ⟨le_rfl,hL⟩)
  calc
    _ ≤ ∫ x in 0..L, (2*W)*(|y x| * |f x|) := by
      apply integral_mono_on hL (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      have h := le_abs_self (2*w x*y x*f x)
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      nlinarith only [h,mul_le_mul_of_nonneg_right (hW x hx) (mul_nonneg (abs_nonneg (y x)) (abs_nonneg (f x)))]
    _ = (2*W)*(∫ x in 0..L, |y x| * |f x|) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc (2*W)]; exact mul_le_mul_of_nonneg_left
        (integral_abs_product_bound hL hy.continuousOn hf.continuousOn) (by positivity)

/-- Integration of a derivative inequality up to any closed time endpoint. -/
private theorem integrate_rate_le {F r m : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt F (r s) s)
    (hm : Continuous m) (hle : ∀ s ∈ Icc 0 t, r s ≤ m s) :
    F t-F 0 ≤ ∫ s in 0..t, m s := by
  let H := fun b => (∫ s in 0..b, m s)-F b
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt H (m s-r s) s :=
    (integral_hasDerivAt_right (hm.intervalIntegrable _ _) hm.stronglyMeasurable.stronglyMeasurableAtFilter
      hm.continuousAt).sub (hd s hs)
  have he := moment_endpoint ht (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s ⟨hs.1.le,hs.2.le⟩) (fun s hs => sub_nonneg.mpr (hle s ⟨hs.1.le,hs.2.le⟩))
  simp only [H,intervalIntegral.integral_same] at he
  linarith

private theorem interval_energy_estimate {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (Y : Moment.ClassicalField L) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x+Y.dx t x+Y.dxxx t x = f t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0) :
    ∀ t ∈ Icc 0 T, spatialL2 L (Y.val t) + spatialL2 T (fun s => spatialH1 L (Y.val s) (Y.dx s)) ≤
      (2+Real.sqrt ((16*T+6*L)/3))*(spatialL2 L (Y.val 0)+spatialL2 T (fun s => Y.dx s L)+
        ∫ s in 0..T, spatialL2 L (f s)) := by
  let a := fun t => spatialL2 L (Y.val t)
  let b := fun t => spatialL2 L (f t)
  let g := fun t => spatialL2 L (Y.dx t)
  let u := fun t => Y.dx t L
  let U := spatialL2 T u
  let B := ∫ t in 0..T, b t
  let N := a 0 + U + B
  let G := ∫ t in 0..T, (g t)^2
  let Q := fun t => ∫ x in 0..L, x*(Y.val t x)^2
  have ha : Continuous a := norm_slice_cont Y.cont
  have hb : Continuous b := norm_slice_cont hf
  have hg : Continuous g := norm_slice_cont hx
  have hu : Continuous u := hx.comp (f := fun t : ℝ => (t,L)) (continuous_id.prodMk continuous_const)
  have ha0 : 0 ≤ a 0 := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hB : 0 ≤ B := integral_nonneg_of_forall hT (fun _ => Real.sqrt_nonneg _)
  have hN : 0 ≤ N := add_nonneg (add_nonneg ha0 hU) hB
  have hsup (s : ℝ) (hs : s ∈ Icc 0 T) : a s ≤ 2*N :=
    linear_energy_sup hL hT Y f hf hx eqn bc hs
  have hsup₂ (s : ℝ) (hs : s ∈ Icc 0 T) : (a s)^2 ≤ (2*N)^2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr (hsup s hs)
  have hQT : 0 ≤ Q T := integral_nonneg hL (fun x hx => mul_nonneg hx.1 (sq_nonneg _))
  have hQ₀ : Q 0 ≤ L*(a 0)^2 := by
    rw [spatialL2_sq hL,←intervalIntegral.integral_const_mul]
    apply integral_mono_on hL
    · apply Continuous.intervalIntegrable
      exact continuous_id.mul ((Y.cont.comp (f := fun x : ℝ => ((0:ℝ),x))
        (continuous_const.prodMk continuous_id)).pow 2)
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul ((Y.cont.comp (f := fun x : ℝ => ((0:ℝ),x))
        (continuous_const.prodMk continuous_id)).pow 2)
    · intro x hx; exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  let P := fun t => ∫ x in 0..L, 2*x*Y.val t x*f t x
  let rate := fun t => (a t)^2-3*(g t)^2+L*(u t)^2+P t
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Q (rate t) t := by
    have hy := Y.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)
    have hg' := Y.contX t
    have hq := linear_multiplier Y 0 1 (f t)
      (hf.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (eqn t ht) (bc t ht).1 (bc t ht).2
    simp only [zero_add,one_mul,zero_mul,sub_zero] at hq
    have hi : IntervalIntegrable (fun x => 3*(Y.dx t x)^2) volume 0 L :=
      (continuous_const.mul (hg'.pow 2)).intervalIntegrable _ _
    rw [integral_sub (f := fun x => (Y.val t x)^2) ((hy.pow 2).intervalIntegrable _ _) hi,intervalIntegral.integral_const_mul] at hq
    dsimp only [rate,a,g,u,P,Q]
    rw [spatialL2_sq hL,spatialL2_sq hL]
    exact hq
  have herr (t : ℝ) (ht : t ∈ Icc 0 T) : P t ≤ 4*L*N*b t := by
    have he := weighted_pair_upper hL (w := id) continuous_id
      (Y.cont.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id))
      (hf.comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id)) (W := L)
      (fun x hx => by simpa only [id_eq,abs_of_nonneg hx.1] using hx.2)
    change P t ≤ 2*L*a t*b t at he
    nlinarith only [he,mul_le_mul_of_nonneg_right (hsup t ht)
      (mul_nonneg hL (show 0 ≤ b t from Real.sqrt_nonneg _))]
  let m := fun t => ((2*N)^2+L*(u t)^2)+(4*L*N)*b t - 3*(g t)^2
  have hm : Continuous m :=
    ((continuous_const.add (continuous_const.mul (hu.pow 2))).add
      (continuous_const.mul hb)).sub (continuous_const.mul (hg.pow 2))
  have hft := integrate_rate_le hT hder hm (by
    intro t ht; dsimp only [rate,m]; linarith only [hsup₂ t ht,herr t ht])
  have hInt : (∫ t in 0..T, m t) = T*(2*N)^2 + L*U^2 + (4*L*N)*B - 3*G := by
    let c := (2*N)^2
    have hi₁ : IntervalIntegrable (fun _ : ℝ => c) volume 0 T := intervalIntegrable_const
    have hi₂ : IntervalIntegrable (fun t => L*(u t)^2) volume 0 T :=
      (continuous_const.mul (hu.pow 2)).intervalIntegrable _ _
    have hi₃ : IntervalIntegrable (fun t => (4*L*N)*b t) volume 0 T :=
      (continuous_const.mul hb).intervalIntegrable _ _
    have hi₄ : IntervalIntegrable (fun t => 3*(g t)^2) volume 0 T :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
    dsimp only [m,U,G,B]
    rw [integral_sub ((hi₁.add hi₂).add hi₃) hi₄,integral_add (hi₁.add hi₂) hi₃,
      integral_add hi₁ hi₂,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,spatialL2_sq hT]
    simp only [sub_zero,smul_eq_mul,c]

  have hUs : U^2 ≤ N^2 := (sq_le_sq₀ hU hN).mpr (by dsimp [N]; linarith)
  have hU0 : (a 0)^2 ≤ N^2 := (sq_le_sq₀ ha0 hN).mpr (by dsimp [N]; linarith)
  have hBN : B ≤ N := by dsimp [N]; linarith
  have hG : 3*G ≤ (4*T+6*L)*N^2 := by
    nlinarith only [hft,hInt,hQ₀,hQT,mul_le_mul_of_nonneg_left hUs hL,
      mul_le_mul_of_nonneg_left hU0 hL,mul_le_mul_of_nonneg_left hBN (mul_nonneg hL hN)]
  have hA : (∫ t in 0..T, (a t)^2) ≤ 4*T*N^2 := by
    have h₁ := integral_mono_on (μ := volume) (f := fun t => (a t)^2) (g := fun _ => (2*N)^2)
      hT ((ha.pow 2).intervalIntegrable 0 T) intervalIntegrable_const hsup₂
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₁
    nlinarith only [h₁]
  have hH : (spatialL2 T (fun s => spatialH1 L (Y.val s) (Y.dx s)))^2 =
      (∫ t in 0..T, (a t)^2)+G := by
    rw [spatialL2_sq hT]
    calc
      _ = ∫ t in 0..T, (a t)^2+(g t)^2 :=
        integral_congr (fun t _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = _ := integral_add ((ha.pow 2).intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _)
  have hH₁ : spatialL2 T (fun s => spatialH1 L (Y.val s) (Y.dx s)) ≤
      Real.sqrt ((16*T+6*L)/3)*N := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hN)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [hH,hG,hA]
  intro t ht
  change a t + _ ≤ (2+Real.sqrt ((16*T+6*L)/3))*N
  linarith only [hsup t ht,hH₁]

private theorem solver_bound {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (d : LinearInput L T) (a : EnergyBanach hL hT) (Y : Moment.ClassicalField L)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (hx : Continuous (Function.uncurry Y.dx))
    (eqn : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, Y.dt t x + Y.dx t x + Y.dxxx t x = f t x)
    (bc : ∀ t ∈ Icc 0 T, Y.val t 0 = 0 ∧ Y.val t L = 0)
    (hi : ⇑d.1.1 =ᵐ[intervalMeasure L] Y.val 0)
    (hb : ⇑d.1.2 =ᵐ[intervalMeasure T] fun t => Y.dx t L)
    (hq : ∀ᵐ t ∂intervalMeasure T, ⇑(d.2 t) =ᵐ[intervalMeasure L] f t)
    (hv : ∀ t : Icc (0:ℝ) T, ⇑(a.val.1 t) =ᵐ[intervalMeasure L] Y.val t)
    (hg : ∀ᵐ t ∂intervalMeasure T, ⇑(a.val.2 t) =ᵐ[intervalMeasure L] Y.dx t) :
    ‖a‖ ≤ (3*(2+Real.sqrt ((16*T+6*L)/3)))*‖d‖ := by
  let H := fun t => spatialH1 L (Y.val t) (Y.dx t)
  let g := fun t => spatialL2 L (Y.dx t)
  let C := 2+Real.sqrt ((16*T+6*L)/3)
  have cC : 0 ≤ C := by dsimp [C]; positivity
  have contg : Continuous g := by
    have hfun : g = fun t => ‖fieldState hL _ hx t‖ := funext (fun t =>
      spatialL2_eq_norm hL _ (fieldState_ae hL _ hx t).symm)
    rw [hfun]; exact (fieldState_continuous hL _ hx).norm
  have contv : Continuous (fun t => spatialL2 L (Y.val t)) := by
    have hfun : (fun t => spatialL2 L (Y.val t)) = fun t => ‖fieldState hL _ Y.cont t‖ :=
      funext (fun t => spatialL2_eq_norm hL _ (fieldState_ae hL _ Y.cont t).symm)
    rw [hfun]; exact (fieldState_continuous hL _ Y.cont).norm
  have contH : Continuous H := Real.continuous_sqrt.comp ((contv.pow 2).add (contg.pow 2))
  have gradBound : ‖a.val.2‖ ≤ spatialL2 T H := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    change ‖a.val.2‖^2 ≤ (spatialL2 T H)^2
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,spatialL2_sq hT,← integral_intervalMeasure hT]
    have h₁ := L2.integrable_inner (𝕜 := ℝ) a.val.2 a.val.2
    have h₂ := (segment_memLp (T := T) 1 (contH.pow 2)).integrable (by norm_num : (1:ENNReal) ≤ 1)
    apply MeasureTheory.integral_mono_ae h₁ h₂
    filter_upwards [hg] with t hx'
    rw [real_inner_self_eq_norm_sq,← spatialL2_eq_norm hL _ hx'.symm]
    change g t ^ 2 ≤ (Real.sqrt ((spatialL2 L (Y.val t))^2 + (g t)^2))^2
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith [sq_nonneg (spatialL2 L (Y.val t))]
  have hfn : (∫ t in 0..T, spatialL2 L (f t)) = ‖d.2‖ := by
    rw [← integral_intervalMeasure hT,L1.norm_eq_integral_norm]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hq] with t hq'
    exact spatialL2_eq_norm hL _ hq'.symm
  have bound (t : Icc (0:ℝ) T) : ‖a.val.1 t‖ + spatialL2 T H ≤ (3*C)*‖d‖ := by
    have h := interval_energy_estimate hL hT Y f hf hx eqn bc t t.property
    rw [spatialL2_eq_norm hL _ hi.symm,spatialL2_eq_norm hT _ hb.symm,hfn,
      spatialL2_eq_norm hL _ (hv t).symm] at h
    have h₁ : ‖d.1.1‖ ≤ ‖d‖ := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ : ‖d.1.2‖ ≤ ‖d‖ := (le_max_right _ _).trans (le_max_left _ _)
    have h₃ : ‖d.2‖ ≤ ‖d‖ := le_max_right _ _
    exact h.trans (by calc
      C*(‖d.1.1‖+‖d.1.2‖+‖d.2‖) ≤ C*(3*‖d‖) := mul_le_mul_of_nonneg_left (by linarith) cC
      _ = _ := by ring)
  change max ‖a.val.1‖ ‖a.val.2‖ ≤ _
  refine max_le ((ContinuousMap.norm_le _ (by positivity : 0 ≤ 3*C*‖d‖)).mpr ?_) ?_
  · intro t; linarith [bound t,show 0 ≤ spatialL2 T H from Real.sqrt_nonneg _]
  · exact gradBound.trans (by linarith [bound ⟨0,le_rfl,hT⟩,norm_nonneg (a.val.1 ⟨0,le_rfl,hT⟩)])

private theorem energy_unique {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : ForcedEnergyUnique hL.le hT.le := by
  intro d Y Z _ hy _ hz
  apply energy_eq_of_profile_eq hL hT.le
  apply ContinuousMap.ext
  intro t
  have E := Linear.forced_curves_unique hL hT ((Y.val.1.continuous.comp continuous_projIcc).continuousOn)
    ((Z.val.1.continuous.comp continuous_projIcc).continuousOn) hy hz t.property
  change Y.val.1 (projIcc 0 T hT.le (t:ℝ))=Z.val.1 (projIcc 0 T hT.le (t:ℝ)) at E
  simpa only [projIcc_of_mem hT.le t.property] using E

/-- Bounded linear solution on a finite interval of arbitrary length in
time. The source is Bochner L¹ and the boundary control is real L². -/
theorem observationResponse_exists {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : Nonempty (LinearNeumannResponse hL.le hT.le) := by
  classical
  have G := Linear.classical_generators hL hT
  choose w hw using G.onCompatible
  let r := fun s => Classical.choice (hw s)
  have uniq {d : LinearInput L T} {a b : EnergyBanach hL.le hT.le}
      (u : ClassicalNeumannRep hL.le hT.le d a) (v : ClassicalNeumannRep hL.le hT.le d b) : a=b :=
    energy_unique hL hT d a b (u.weak (hL' := hL) (hT' := hT)).1 (u.weak (hL' := hL) (hT' := hT)).2
      (v.weak (hL' := hL) (hT' := hT)).1 (v.weak (hL' := hL) (hT' := hT)).2
  let A : compatibleData L T →ₗ[ℝ] EnergyBanach hL.le hT.le :=
    { toFun := w
      map_add' := fun s t => uniq (r (s+t)) ((r s).add (r t))
      map_smul' := fun c s => uniq (r (c • s)) ((r s).smul c) }
  have hb (s : compatibleData L T) : ‖A s‖ ≤ (3*(2+Real.sqrt ((16*T+6*L)/3)))*‖s.val‖ :=
    solver_bound hL.le hT.le _ _ (r s).Y (r s).f (r s).contF (r s).contX (r s).pde
      (r s).boundary (r s).initial (r s).control (r s).source (r s).value (r s).gradient
  let F := extendLinearNeumann hL hT (compatibleData L T) (compatibleInput_dense L T)
    A (by positivity) hb (fun s => (r s).weak (hL' := hL) (hT' := hT))
  exact ⟨responseOfEnergySolver hL.le hT.le F.choose F.choose_spec.2.2.1 (energy_unique hL hT)⟩

def observationResponse {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : LinearNeumannResponse hL.le hT.le :=
  Classical.choice (observationResponse_exists hL hT)

end KdVFull.Spectrum
