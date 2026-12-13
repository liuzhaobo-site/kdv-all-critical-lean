module
public import KdVFull.Static.DirichletBalance
public import KdV.Control.ClassicalProfiles

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Static

def productL1 {L : ℝ} (u v : IntervalL2 L) : SpatialL1 L :=
  mulForm.holderL (intervalMeasure L) 2 2 1 u v

theorem productL1_ae {L : ℝ} (u v : IntervalL2 L) :
    ⇑(productL1 u v) =ᵐ[intervalMeasure L] fun x => u x*v x := mulForm.coeFn_holder u v

theorem productL1_continuous (L : ℝ) : Continuous (fun p : IntervalL2 L × IntervalL2 L => productL1 p.1 p.2) :=
  (mulForm.holderL (intervalMeasure L) 2 2 1).continuous₂

def cascadePotential {L : ℝ} (σ : ℝ) (u v : IntervalL2 L) : IntervalL2 L :=
  (σ/6) • u + (σ^2/6) • v

def cascadeSource {L : ℝ} (σ : ℝ) (u v : IntervalL2 L) : SpatialL1 L :=
  (1/6:ℝ) • productL1 u v + (σ/12) • squareL1 v

theorem cascadeFlux_identity {L : ℝ} (σ : ℝ) (u v : IntervalL2 L) :
    (3:ℝ) • squareL1 (cascadePotential σ u v) - σ^3 • cascadeSource σ u v =
      (σ^2/6) • ((1/2:ℝ) • squareL1 u) := by
  let a := cascadePotential σ u v
  let f := cascadeSource σ u v
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((3:ℝ) • squareL1 a) (σ^3 • f),Lp.coeFn_smul (3:ℝ) (squareL1 a),
    squareL1_ae a,Lp.coeFn_smul (σ^3) f,Lp.coeFn_add ((σ/6) • u) ((σ^2/6) • v),
    Lp.coeFn_smul (σ/6) u,Lp.coeFn_smul (σ^2/6) v,Lp.coeFn_add ((1/6:ℝ) • productL1 u v) ((σ/12) • squareL1 v),
    Lp.coeFn_smul (1/6:ℝ) (productL1 u v),productL1_ae u v,Lp.coeFn_smul (σ/12) (squareL1 v),squareL1_ae v,
    Lp.coeFn_smul (σ^2/6) ((1/2:ℝ) • squareL1 u),Lp.coeFn_smul (1/2:ℝ) (squareL1 u),squareL1_ae u]
    with x hs h3 hq hf ha h1 h2 hg hg1 hprod hg2 hv hr hr2 hu
  change a x = _ at ha
  change f x = _ at hg
  change ((3:ℝ) • squareL1 a - σ^3 • f : SpatialL1 L) x = _
  simp only [hs,h3,hq,hf,ha,h1,h2,hg,hg1,hprod,hg2,hv,hr,hr2,hu,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

private theorem smoothDx {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun z => f (p.1,z)) p.2) := by
  let U := fun (p : ℝ × ℝ) (v : ℝ) => f (p.1,v)
  have cu : ContDiff ℝ ∞ (Function.uncurry U) := h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact cu.fderiv_apply (n := ∞) (g := Prod.snd) (k := fun _ => (1:ℝ)) contDiff_snd contDiff_const (by simp)

private theorem smoothAiry {L T : ℝ} {φ : SpaceTimeField} (h : InteriorTest L T φ) :
    Continuous (Function.uncurry (testAiry φ)) := by
  let U := fun (p : ℝ × ℝ) (v : ℝ) => φ (v,p.2)
  have cu : ContDiff ℝ ∞ (Function.uncurry U) := h.1.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have ct : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun z => φ (z,p.2)) p.1) :=
    cu.fderiv_apply (n := ∞) (g := Prod.fst) (k := fun _ => (1:ℝ)) contDiff_fst contDiff_const (by simp)
  have c := smoothDx h.1
  have d := smoothDx (smoothDx c)
  have e (t x : ℝ) : iteratedDeriv 3 (fun z => φ (t,z)) x =
      deriv (fun z => deriv (fun w => deriv (fun r => φ (t,r)) w) z) x := by
    simp [iteratedDeriv_succ]
  apply ((ct.continuous.add c.continuous).add d.continuous).congr
  intro p
  change _ = deriv (fun z => φ (z,p.2)) p.1+deriv (fun z => φ (p.1,z)) p.2+
    iteratedDeriv 3 (fun z => φ (p.1,z)) p.2
  rw [e]
  rfl

private def testPairing {L T : ℝ} (hL : 0≤L) {φ : SpaceTimeField} (h : InteriorTest L T φ) (t : ℝ)
    (u : IntervalL2 L) (F : SpatialL1 L) : ℝ :=
  ⟪fieldState hL (testAiry φ) (smoothAiry h) t,u⟫ +
    mulForm.lpPairing (intervalMeasure L) 1 ⊤ F
      (profileTop hL (fieldProfile L (fun t x => deriv (fun z => φ (t,z)) x) (smoothDx h.1).continuous t))

private theorem testPairing_eq {L T : ℝ} (hL : 0≤L) {φ : SpaceTimeField} (h : InteriorTest L T φ)
    (t : ℝ) (u : IntervalL2 L) (F : SpatialL1 L) :
    testPairing hL h t u F = ∫ x, u x*testAiry φ t x+F x*deriv (fun z => φ (t,z)) x ∂intervalMeasure L := by
  let k := fieldState hL (testAiry φ) (smoothAiry h) t
  let v := fieldProfile L (fun t x => deriv (fun z => φ (t,z)) x) (smoothDx h.1).continuous t
  have kv := fieldState_ae hL (testAiry φ) (smoothAiry h) t
  have hv : ⇑(profileTop hL v) =ᵐ[intervalMeasure L] (fun x => deriv (fun z => φ (t,z)) x) :=
    (profileTopMem hL v).coeFn_toLp.trans ((profileToLp_ae hL v).symm.trans (fieldState_ae hL _ _ t))
  have i₁ : Integrable (fun x => u x*testAiry φ t x) (intervalMeasure L) :=
    (Lp.memLp u).integrable_mul ((memLp_congr_ae kv).mp (Lp.memLp k))
  have i₂ : Integrable (fun x => F x*deriv (fun z => φ (t,z)) x) (intervalMeasure L) :=
    (Lp.memLp F).integrable_mul ((memLp_congr_ae hv).mp (Lp.memLp (profileTop hL v)))
  rw [integral_add i₁ i₂]
  change ⟪k,u⟫+mulForm.lpPairing _ 1 ⊤ F (profileTop hL v) = _
  rw [show ⟪k,u⟫ = _ from intervalInner_eq k u kv,ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  exact integral_congr_ae (hv.mono fun x hx => congrArg (F x * ·) hx)

private theorem testPairing_continuous {L T : ℝ} (hL : 0≤L) {φ : SpaceTimeField} (h : InteriorTest L T φ)
    {u : ℝ → IntervalL2 L} {F : ℝ → SpatialL1 L} (cu : ContinuousOn u (Icc 0 T)) (cF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t => testPairing hL h t (u t) (F t)) (Icc 0 T) := by
  let v := fieldProfile L (fun t x => deriv (fun z => φ (t,z)) x) (smoothDx h.1).continuous
  have cv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry _
    ((smoothDx h.1).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  exact (((fieldState_continuous hL _ (smoothAiry h)).continuousOn.inner cu).add
    (((mulForm.lpPairing (intervalMeasure L) 1 ⊤).continuous.comp_continuousOn cF).clm_apply
    (((profileTop hL).continuous.comp cv).continuousOn)))

private theorem lawPairing {L T k : ℝ} (hL : 0≤L) {u : ℝ → IntervalL2 L} {G : ℝ → SpatialL1 L} :
    DistributionLaw L T k u G ↔ ∀ φ (h : InteriorTest L T φ),
      (∫ t, testPairing hL h t (u t) (k • squareL1 (u t)-G t) ∂intervalMeasure T) = 0 := by
  have eq (φ) (h : InteriorTest L T φ) : (∫ t, testPairing hL h t (u t) (k • squareL1 (u t)-G t) ∂intervalMeasure T) =
      ∫ t, ∫ x, u t x*testAiry φ t x+(k*(u t x)^2-G t x)*deriv (fun z => φ (t,z)) x
        ∂intervalMeasure L ∂intervalMeasure T := by
    apply integral_congr_ae (.of_forall fun t => ?_)
    rw [testPairing_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (k • squareL1 (u t)) (G t),Lp.coeFn_smul k (squareL1 (u t)),squareL1_ae (u t)]
      with x hx hy hz
    simp only [hx,hy,hz,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨fun law φ h => (eq φ h).trans (law φ h),fun law φ h => (eq φ h).symm.trans (law φ h)⟩

theorem cascade_distribution {L T : ℝ} (hL : 0≤L) {u v : ℝ → IntervalL2 L}
    (cu : ContinuousOn u (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
    (lu : DistributionLaw L T 0 u 0) (lv : DistributionLaw L T 0 v (fun t => -(1/2:ℝ) • squareL1 (u t))) (σ : ℝ) :
    DistributionLaw L T 3 (fun t => cascadePotential σ (u t) (v t))
      (fun t => σ^3 • cascadeSource σ (u t) (v t)) := by
  apply (lawPairing hL).mpr
  intro φ h
  let F := fun t => (1/2:ℝ) • squareL1 (u t)
  have cF : ContinuousOn F (Icc 0 T) := ((squareL1_continuous L).comp_continuousOn cu).const_smul (1/2:ℝ)
  have I₁ := (lawPairing hL).mp lu φ h
  have I₂ := (lawPairing hL).mp lv φ h
  simp only [zero_smul,Pi.zero_apply,sub_zero] at I₁
  simp only [zero_smul,zero_sub,neg_smul,neg_neg] at I₂
  have mk {w : ℝ → ℝ} (cw : ContinuousOn w (Icc 0 T)) : Integrable w (intervalMeasure T) :=
    (continuousOn_interval_memLp cw).integrable (by norm_num : (1:ENNReal) ≤ 2)
  let W₁ := fun t => testPairing hL h t (u t) 0
  let W₂ := fun t => testPairing hL h t (v t) (F t)
  have ii := (mk (testPairing_continuous hL h cu (continuousOn_const (c := 0)))).const_mul (σ/6)
  have ij := (mk (testPairing_continuous hL h cv cF)).const_mul (σ^2/6)
  calc
    _ = ∫ t, (σ/6)*W₁ t+(σ^2/6)*W₂ t ∂intervalMeasure T := by
      apply integral_congr_ae (.of_forall fun t => ?_)
      rw [cascadeFlux_identity]
      simp only [cascadePotential,W₁,W₂,F,testPairing,inner_add_right,inner_smul_right,
        map_zero,map_smul,zero_apply,smul_apply,smul_eq_mul,add_zero]
      ring
    _ = 0 := by
      rw [integral_add ii ij,integral_const_mul,integral_const_mul]
      change (σ/6)*(∫ t, testPairing hL h t (u t) 0 ∂intervalMeasure T)+
        (σ^2/6)*(∫ t, testPairing hL h t (v t) ((1/2:ℝ) • squareL1 (u t)) ∂intervalMeasure T) = 0
      rw [I₁,I₂]; ring

theorem cascade_energy {L T : ℝ} (hL : 0≤L) (hT : 0≤T) {u v : ℝ → IntervalL2 L}
    (hu : EnergyTrajectory L T u) (hv : EnergyTrajectory L T v) (σ : ℝ) :
    EnergyTrajectory L T (fun t => cascadePotential σ (u t) (v t)) := by
  obtain ⟨U,hU⟩ := (energyTrajectory_iff hL hT u).mp hu
  obtain ⟨V,hV⟩ := (energyTrajectory_iff hL hT v).mp hv
  apply (energyTrajectory_iff hL hT _).mpr
  refine ⟨(σ/6) • U + (σ^2/6) • V,fun t ht => ?_⟩
  change cascadePotential σ (u t) (v t) = _
  rw [hU ht,hV ht]
  rfl

end KdVFull.Static
