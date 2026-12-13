module
public import KdVFull.Lift.EnergyLift

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral KdV.Estimates KdV

private theorem norm_congr {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (eq : ∀ x ∈ Icc 0 L, f x = g x) : spatialL2 L f = spatialL2 L g := by
  apply congrArg Real.sqrt
  exact integral_congr (fun x hx => congrArg (fun y : ℝ => y^2) (eq x (uIcc_of_le hL.le ▸ hx)))

/-- Lemma 4.1 for classical fields on the physical closed cylinder in the
actual energy topology of the rescaled potential a=y/6. All constants are
chosen before the time, trajectory, or energy budget. -/
theorem backward_lift_on_energy_ball {L : ℝ} (hL : 0 < L) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {T e : ℝ}, 0 < T → T ≤ 1 → 0 ≤ e → e ≤ r →
    ∀ Y : KdV.Lift.CylinderSource L T,
      (∀ t ∈ Icc 0 T, spatialL2 L (fun x => Y.y t x/6) ≤ e) →
      spatialL2 T (fun t => spatialL2 L (fun x => Y.y₁ t x/6)) ≤ e →
      ∃ F : Moment.ClassicalField L,
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
          F.dxx t x = -(Y.y t x/6)*F.val t x ∧
          F.dt t x = (Y.y₁ t x/6)*F.val t x-(1+2*(Y.y t x/6))*F.dx t x) ∧
        F.val T 0 = 1 ∧ F.dx T 0 = 0 ∧
        (∀ t ∈ Icc 0 T, (∀ x ∈ Icc 0 L, 1/2 < F.val t x) ∧
          spatialH2 L (fun x => F.val t x-1) (F.dx t) (F.dxx t) ≤ C*e) ∧
        spatialH2 L (fun x => F.val T x-1) (F.dx T) (F.dxx T) ≤
          (2*L^2+2*L+2)*spatialL2 L (fun x => Y.y T x/6) := by
  obtain ⟨r,C,hr,hC,bb⟩ := energy_lift_bounds hL
  refine ⟨r,C,hr,hC,?_⟩
  intro T e hT short he hs Y ea ex
  let YE := Y.extend hL hT
  let a := fun t x => YE.y t x/6
  let ax := fun t x => YE.y₁ t x/6
  have ac : Continuous (Function.uncurry a) := YE.contY.div_const 6
  have xc : Continuous (Function.uncurry ax) := YE.contX.div_const 6
  have ea' (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      a t x = Y.y t x/6 := congrArg (fun q : ℝ => q/6) (KdV.Lift.rectExtend_eq hL hT Y.y ht hx)
  have ex' (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      ax t x = Y.y₁ t x/6 := congrArg (fun q : ℝ => q/6) (KdV.Lift.rectExtend_eq hL hT Y.y₁ ht hx)
  have xcn : Continuous (fun t => spatialL2 L (ax t)) :=
    Real.continuous_sqrt.comp (continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry (fun t x => (ax t x)^2)) from xc.pow 2) 0 L)
  have xn := norm_congr hT (f := fun t => spatialL2 L (ax t))
    (g := fun t => spatialL2 L (fun x => Y.y₁ t x/6)) (fun t ht => norm_congr hL (ex' t ht))
  have timeSize : (∫ t in 0..T, spatialL2 L (ax t)) ≤ e := by
    have h := integral_abs_bound hT.le xcn.continuousOn
    have eqAbs (s : ℝ) : |spatialL2 L (ax s)| = spatialL2 L (ax s) :=
      abs_of_nonneg (Real.sqrt_nonneg _)
    simp_rw [eqAbs] at h
    have hn : spatialL2 T (fun t => spatialL2 L (ax t)) ≤ e := xn.trans_le ex
    have sqrtShort : Real.sqrt T ≤ 1 := by simpa using Real.sqrt_le_sqrt short
    exact h.trans ((mul_le_mul sqrtShort hn (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))
  obtain ⟨F,pair,f₀,v₀⟩ := classical_pair_exists hL hT Y
  have both := bb hT short he hs a ax F ac xc
    (fun t ht => (norm_congr hL (ea' t ht)).trans_le (ea t ht)) timeSize
    (fun t ht x hx => by rw [ea' t ht x hx,ex' t ht x hx]; exact pair t ht x hx) f₀ v₀
  refine ⟨F,pair,f₀,v₀,both.1,?_⟩
  simpa only [norm_congr hL (ea' T ⟨hT.le,le_rfl⟩)] using both.2

end KdVFull.Lift
