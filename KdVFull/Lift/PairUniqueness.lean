module
public import KdVFull.Lift.ClassicalPair
public import KdVFull.Lift.BackwardGronwall
public import KdVFull.Lift.TimeVariation
public import KdVFull.Lift.VelocityBound

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral KdV

/-- Both differential equations on the closed physical cylinder. -/
def SolvesPair {L T : ℝ} (Y : KdV.Lift.CylinderSource L T) (F : Moment.ClassicalField L) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, F.dxx t x = -(Y.y t x/6)*F.val t x ∧
    F.dt t x = (Y.y₁ t x/6)*F.val t x-(1+2*(Y.y t x/6))*F.dx t x

/-- Two classical Lax lifts with the same terminal corner data have the same
value and spatial derivative everywhere on the closed cylinder. No energy
smallness, short-time bound, or bound on the control is used. -/
theorem classical_pair_unique {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : KdV.Lift.CylinderSource L T) {F H : Moment.ClassicalField L}
    (fPair : SolvesPair Y F) (hPair : SolvesPair Y H)
    (anchor : F.val T 0 = H.val T 0) (anchorX : F.dx T 0 = H.dx T 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      F.val t x = H.val t x ∧ F.dx t x = H.dx t x := by
  let YE := Y.extend hL hT
  let a := fun t x => YE.y t x/6
  let ax := fun t x => YE.y₁ t x/6
  let g := fun t x => F.val t x-H.val t x
  let v := fun t x => F.dx t x-H.dx t x
  let w := fun t x => F.dxx t x-H.dxx t x
  let u := fun t x => F.dt t x-H.dt t x
  let N := fun t => spatialL1 L (g t)
  have ca : Continuous (Function.uncurry a) := YE.contY.div_const 6
  have cx : Continuous (Function.uncurry ax) := YE.contX.div_const 6
  have cg : Continuous (Function.uncurry g) := F.cont.sub H.cont
  have cu : Continuous (Function.uncurry u) := F.contT.sub H.contT
  have cN : Continuous N := continuous_parametric_intervalIntegral_of_continuous' cg.abs 0 L
  have cU : Continuous (fun t => spatialL1 L (u t)) :=
    continuous_parametric_intervalIntegral_of_continuous' cu.abs 0 L
  have dg (t x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt (g t) (v t x) x :=
    ((F.space t x (uIcc_of_le hL.le ▸ hx)).1).sub ((H.space t x (uIcc_of_le hL.le ▸ hx)).1)
  have dv (t x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt (v t) (w t x) x :=
    ((F.space t x (uIcc_of_le hL.le ▸ hx)).2.1).sub ((H.space t x (uIcc_of_le hL.le ▸ hx)).2.1)
  have cw (t : ℝ) : ContinuousOn (w t) (Icc 0 L) := fun x hx =>
    (((F.space t x (uIcc_of_le hL.le ▸ hx)).2.2).sub
      ((H.space t x (uIcc_of_le hL.le ▸ hx)).2.2)).continuousAt.continuousWithinAt
  have pair (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      w t x = -a t x*g t x ∧ u t x = ax t x*g t x-(1+2*a t x)*v t x := by
    have ea : a t x = Y.y t x/6 := congrArg (fun z : ℝ => z/6) (KdV.Lift.rectExtend_eq hL hT Y.y ht hx)
    have ex : ax t x = Y.y₁ t x/6 := congrArg (fun z : ℝ => z/6) (KdV.Lift.rectExtend_eq hL hT Y.y₁ ht hx)
    rw [ea,ex]
    dsimp only [w,u,g,v]
    rw [(fPair t ht x hx).1,(hPair t ht x hx).1,(fPair t ht x hx).2,(hPair t ht x hx).2]
    constructor <;> ring
  have term := KdV.Lift.zero_cauchy_unique (a := 0) (b := L) (r := g T) (v := v T)
    (c := fun x => -a T x)
    (show Continuous (fun x => -a T x) from (ca.comp (continuous_const.prodMk continuous_id)).neg).continuousOn
    (dg T) (fun x hx => (pair T ⟨hT.le,le_rfl⟩ x hx).1 ▸ dv T x hx)
    (sub_eq_zero.mpr anchor) (sub_eq_zero.mpr anchorX)
  have tn : N T = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..L, (0:ℝ) :=
        integral_congr (fun x hx => by rw [term x (uIcc_of_le hL.le ▸ hx),abs_zero])
      _ = _ := by simp
  let box := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) L
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn ca.continuousOn
  obtain ⟨D,dbound⟩ := compact.exists_bound_of_continuousOn cx.continuousOn
  have hB (t x : ℝ) (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) : |a t x| ≤ B := bound (t,x) ⟨ht,hx⟩
  have hD (t x : ℝ) (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) : |ax t x| ≤ D := dbound (t,x) ⟨ht,hx⟩
  have bp := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl,hT.le⟩ ⟨le_rfl,hL.le⟩)
  have dp := (abs_nonneg _).trans (hD 0 0 ⟨le_rfl,hT.le⟩ ⟨le_rfl,hL.le⟩)
  let V := 16/L^2+2*B
  let P := 33/L+4*L*B
  let K := D+(1+2*B)*V*L
  have vp : 0 ≤ V := by dsimp [V]; positivity
  have kp : 0 ≤ K := by dsimp [K]; positivity
  have estimates (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      |v t x| ≤ V*N t ∧ |g t x| ≤ P*N t := by
    have cg' : Continuous (g t) := cg.comp (continuous_const.prodMk continuous_id)
    have hw := integral_mono_on (μ := volume) (f := fun s => |w t s|)
      (g := fun s => B*|g t s|) hL.le (uIcc_of_le hL.le ▸ (cw t).abs).intervalIntegrable
      ((continuous_const.mul cg'.abs).intervalIntegrable _ _) (fun s hs => by
        rw [(pair t ht s hs).1,abs_mul,abs_neg]
        exact mul_le_mul_of_nonneg_right (hB t s ht hs) (abs_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hw
    change spatialL1 L (w t) ≤ B*N t at hw
    have hv := gradient_interpolation hL (dg t) (dv t) (cw t) hx
    have hg := value_interpolation hL (dg t) (dv t) (cw t) hx
    change _ ≤ 16/L^2*N t+2*spatialL1 L (w t) at hv
    change _ ≤ 33/L*N t+4*L*spatialL1 L (w t) at hg
    dsimp only [V,P]
    constructor
    · linarith only [hw,hv]
    · nlinarith only [hg, mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*L by positivity)]
  have vel (t : ℝ) (ht : t ∈ Icc 0 T) : spatialL1 L (u t) ≤ K*N t := by
    have cgt : Continuous (g t) := cg.comp (continuous_const.prodMk continuous_id)
    have cut : Continuous (u t) := cu.comp (continuous_const.prodMk continuous_id)
    have im := integral_mono_on (μ := volume) (f := fun x => |u t x|)
      (g := fun x => D*|g t x| + (1+2*B)*(V*N t)) hL.le (cut.abs.intervalIntegrable _ _)
      (((continuous_const.mul cgt.abs).add continuous_const).intervalIntegrable _ _)
      (fun x hx => by
        rw [(pair t ht x hx).2]
        have ha : |1+2*a t x| ≤ 1+2*B := by
          have := abs_add_le (1:ℝ) (2*a t x)
          rw [abs_one,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at this
          linarith only [this,hB t x ht hx]
        calc
          |ax t x*g t x-(1+2*a t x)*v t x| ≤ |ax t x*g t x|+|(1+2*a t x)*v t x| := abs_sub _ _
          _ ≤ D*|g t x| + (1+2*B)*(V*N t) := by
            rw [abs_mul,abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right (hD t x ht hx) (abs_nonneg _))
              (mul_le_mul ha (estimates t ht x hx).1 (abs_nonneg _) (by positivity)))
    rw [integral_add (f := fun x => D*|g t x|) (g := fun _ => (1+2*B)*(V*N t))
      ((continuous_const.mul cgt.abs).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at im
    change spatialL1 L (u t) ≤ D*N t+L*((1+2*B)*(V*N t)) at im
    dsimp only [K]; linarith only [im]
  have ineq (t : ℝ) (ht : t ∈ Icc 0 T) : N t ≤ 0+∫ s in t..T, K*N s := by
    have z := time_variation hL.le ht.2 cg cu (fun s _ x hx =>
      (F.time s x (uIcc_of_le hL.le ▸ hx)).sub (H.time s x (uIcc_of_le hL.le ▸ hx)))
    change N t ≤ N T+∫ s in t..T, spatialL1 L (u s) at z
    rw [tn,zero_add] at z
    rw [zero_add]
    exact z.trans (integral_mono_on ht.2 (cU.intervalIntegrable _ _)
      ((continuous_const.mul cN).intervalIntegrable _ _) (fun s hs => vel s ⟨ht.1.trans hs.1,hs.2⟩))
  intro t ht x hx
  have n0 : N t = 0 := by
    have h := backward_gronwall (k := fun _ => K) (B := 0) continuous_const cN (fun _ _ => kp) ineq ht
    exact le_antisymm (by simpa using h) (integral_nonneg_of_forall hL.le (fun s => abs_nonneg (g t s)))
  obtain ⟨ev,eg⟩ := estimates t ht x hx
  rw [n0,mul_zero] at ev eg
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp eg),sub_eq_zero.mp (abs_nonpos_iff.mp ev)⟩

/-- Existence and uniqueness on the physical rectangle. The value and the
first spatial derivative are recorded together as the Cauchy profile. -/
theorem existsUnique_physical_profile {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (Y : KdV.Lift.CylinderSource L T) :
    ∃! p : Icc (0:ℝ) T → Icc (0:ℝ) L → ℝ × ℝ,
      ∃ F : Moment.ClassicalField L, SolvesPair Y F ∧ F.val T 0 = 1 ∧ F.dx T 0 = 0 ∧
        ∀ t x, p t x = (F.val t x,F.dx t x) := by
  obtain ⟨F,pair,v0,x0⟩ := classical_pair_exists hL hT Y
  refine ⟨fun t x => (F.val t x,F.dx t x),⟨F,pair,v0,x0,fun _ _ => rfl⟩,?_⟩
  rintro q ⟨H,hpair,hv,hx,spec⟩
  funext t x
  have equal := classical_pair_unique hL hT Y hpair pair (hv.trans v0.symm) (hx.trans x0.symm)
    t t.property x x.property
  rw [spec t x,equal.1,equal.2]

end KdVFull.Lift
