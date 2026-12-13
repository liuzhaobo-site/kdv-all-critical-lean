module
public import KdV.Control.ClassicalEnergy
public import KdV.Lift.CylinderExtension
public import KdV.Estimates.Sobolev

/-! A direct multiplier estimate for the nonlinear classical KdV solution.
Only the physical right Neumann input enters the bound. -/
@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral KdV KdV.Estimates

private theorem weighted_rate {L T s : ℝ} (hL : 0 < L) (Y : KdV.Lift.ClassicalSource L T)
    (hs : s ∈ Icc 0 T) (right : Y.y s L = 0) :
    HasDerivAt (fun t => ∫ x in 0..L, x*(Y.y t x)^2)
      ((∫ x in 0..L, (Y.y s x)^2-3*(Y.y₁ s x)^2+2/3*(Y.y s x)^3) +
        L*(Y.y₁ s L)^2) s := by
  let rate := fun t x => 2*x*Y.y t x*Y.yt t x
  let flux := fun x => x*energyFlux (Y.y s) (Y.y₁ s) (Y.y₂ s) x+2*Y.y s x*Y.y₁ s x
  let bulk := fun x => (Y.y s x)^2-3*(Y.y₁ s x)^2+2/3*(Y.y s x)^3
  have cy (t : ℝ) : Continuous (Y.y t) := Y.contY.comp (continuous_const.prodMk continuous_id)
  have cv : Continuous (Y.y₁ s) := Y.contX.comp (continuous_const.prodMk continuous_id)
  have cr : Continuous (Function.uncurry rate) :=
    (((continuous_const.mul continuous_snd).mul Y.contY).mul Y.contT)
  have cb : Continuous bulk := ((cy s).pow 2 |>.sub (continuous_const.mul (cv.pow 2))).add
    (continuous_const.mul ((cy s).pow 3))
  have dr := Moment.integral_time_derivative 0 L s (fun t x => x*(Y.y t x)^2) rate
    (fun t => continuous_id.mul ((cy t).pow 2)) cr (fun x _ t => by
      convert ((Y.time t x).pow 2).const_mul x using 1
      dsimp only [rate]
      ring)
  have derivative (x : ℝ) (hx : x ∈ uIcc 0 L) :
      HasDerivAt flux (rate s x-bulk x) x := by
    have hm : x ∈ Icc 0 L := uIcc_of_le hL.le ▸ hx
    obtain ⟨hy,hv,hw⟩ := Y.space s x hm
    have df := energyFlux_derivative hy hv hw (Y.kdv s hs x hm)
    convert ((hasDerivAt_id' x).mul df).add ((hy.const_mul 2).mul hv) using 1
    dsimp [flux,bulk,rate,energyFlux]
    ring
  have c : Continuous (rate s) := cr.comp (continuous_const.prodMk continuous_id)
  have int := integral_eq_sub_of_hasDerivAt derivative ((c.sub cb).intervalIntegrable _ _)
  rw [integral_sub (f := rate s) (g := bulk) (c.intervalIntegrable _ _) (cb.intervalIntegrable _ _)] at int
  have id : (∫ x in 0..L, rate s x) = (∫ x in 0..L, bulk x)+L*(Y.y₁ s L)^2 := by
    simp [flux,energyFlux,right,Y.left s hs] at int
    linarith only [int]
  rwa [id] at dr

private theorem L2sup {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (Y : KdV.Lift.ClassicalSource L T)
    (right : ∀ s ∈ Icc 0 T, Y.y s L = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialL2 L (Y.y t) ≤ spatialL2 L (Y.y 0)+spatialL2 T (fun s => Y.y₁ s L) := by
  let u := fun s => Y.y₁ s L
  let l := fun s => Y.y₁ s 0
  have cU : Continuous u := Y.contX.comp (continuous_id.prodMk continuous_const)
  have cB : Continuous l := Y.contX.comp (continuous_id.prodMk continuous_const)
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => ∫ x in 0..L, (Y.y q x)^2) ((u s)^2-(l s)^2) s := by
    have sub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    exact classical_energy_rate Y.y Y.yt Y.y₁ Y.y₂ Y.y₃
      (fun r => Y.contY.comp (continuous_const.prodMk continuous_id))
      ((continuous_const.mul Y.contY).mul Y.contT)
      (fun x _ r => Y.time r x) (fun x hx => Y.space s x (uIcc_of_le hL.le ▸ hx))
      (fun x hx => Y.kdv s (sub hs) x (uIcc_of_le hL.le ▸ hx)) (Y.left s (sub hs)) (right s (sub hs))
  have h := integral_eq_sub_of_hasDerivAt d (((cU.pow 2).sub (cB.pow 2)).intervalIntegrable _ _)
  rw [integral_sub (f := fun s => (u s)^2) (g := fun s => (l s)^2)
    ((cU.pow 2).intervalIntegrable _ _) ((cB.pow 2).intervalIntegrable _ _)] at h
  have up := integral_mono_interval (μ := volume) (c := 0) le_rfl ht.1 ht.2 (ae_of_all _ (fun s => sq_nonneg (u s)))
    ((cU.pow 2).intervalIntegrable 0 T)
  have lo := integral_nonneg_of_forall (μ := volume) ht.1 (fun s => sq_nonneg (l s))
  change spatialL2 L (Y.y t) ≤ spatialL2 L (Y.y 0)+spatialL2 T u
  apply le_of_sq_le_sq (b := spatialL2 L (Y.y 0)+spatialL2 T u) _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [add_sq,spatialL2_sq hL.le,spatialL2_sq hL.le,spatialL2_sq hT.le]
  have prodpos : 0 ≤ spatialL2 L (Y.y 0)*spatialL2 T u :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith only [h,up,lo,prodpos]

private theorem bulk_bound {L e : ℝ} (hL : 0 < L) {y v : ℝ → ℝ}
    (d : ∀ x ∈ Icc 0 L, HasDerivAt y (v x) x) (cv : Continuous v) (y₀ : y 0 = 0)
    (cy : Continuous y) (small : spatialL2 L y ≤ e) (he : 0 ≤ e) (e1 : e ≤ 1) :
    (∫ x in 0..L, (y x)^2-3*(v x)^2+2/3*(y x)^3) + 2*(spatialL2 L v)^2 ≤ (1+L)*e^2 := by
  let V := spatialL2 L v
  let J := Real.sqrt L
  have vp : 0 ≤ V := Real.sqrt_nonneg _
  have jp : 0 ≤ J := Real.sqrt_nonneg _
  have point (x : ℝ) (hx : x ∈ Icc 0 L) : y x ≤ J*V := by
    have sub : uIcc 0 x ⊆ Icc 0 L := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
    have int := integral_eq_sub_of_hasDerivAt (fun s hs => d s (sub hs)) (cv.intervalIntegrable 0 x)
    rw [y₀,sub_zero] at int
    apply (le_abs_self _).trans
    rw [← int]
    exact (abs_integral_le_integral_abs hx.1).trans ((integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ (fun z => abs_nonneg (v z))) (cv.abs.intervalIntegrable 0 L)).trans
      (integral_abs_bound hL.le cv.continuousOn))
  have cube := integral_mono_on (μ := volume) (f := fun x => (y x)^3)
    (g := fun x => (J*V)*(y x)^2) hL.le ((cy.pow 3).intervalIntegrable _ _)
    ((continuous_const.mul (cy.pow 2)).intervalIntegrable _ _) (fun x hx => by
      nlinarith only [mul_le_mul_of_nonneg_right (point x hx) (sq_nonneg (y x))])
  rw [intervalIntegral.integral_const_mul,← spatialL2_sq hL.le] at cube
  rw [integral_add (f := fun x => (y x)^2-3*(v x)^2) (g := fun x => 2/3*(y x)^3)
    (((cy.pow 2).sub (continuous_const.mul (cv.pow 2))).intervalIntegrable _ _)
    ((continuous_const.mul (cy.pow 3)).intervalIntegrable _ _),
    integral_sub (f := fun x => (y x)^2) (g := fun x => 3*(v x)^2)
      ((cy.pow 2).intervalIntegrable _ _) ((continuous_const.mul (cv.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ← spatialL2_sq hL.le,← spatialL2_sq hL.le]
  have e2 := (sq_le_sq₀ (Real.sqrt_nonneg _ : 0 ≤ spatialL2 L y) he).mpr small
  change (spatialL2 L y)^2 ≤ e^2 at e2
  have e2' : (spatialL2 L y)^2 ≤ e := e2.trans (by nlinarith only [mul_le_mul_of_nonneg_right e1 he])
  have hs := mul_le_mul_of_nonneg_left e2' (mul_nonneg jp vp)
  have young := sq_nonneg (V-J*e)
  have je2 : (J*e)^2 = L*e^2 := by rw [mul_pow]; exact congrArg (fun q : ℝ => q*e^2) (Real.sq_sqrt hL.le)
  change _ - 3*V^2 + _ + 2*V^2 ≤ _
  nlinarith only [cube, e2, hs, young, je2,sq_nonneg V, mul_nonneg (mul_nonneg jp vp) he,
    mul_nonneg hL.le (sq_nonneg e)]

/-- The full nonlinear classical energy bounds from initial and boundary
L² data. The construction also applies at lengths with a static mode. -/
theorem nonlinear_classical_energy {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (short : T ≤ 1)
    (Y : KdV.Lift.ClassicalSource L T) (right : ∀ s ∈ Icc 0 T, Y.y s L = 0)
    {e : ℝ} (he : spatialL2 L (Y.y 0)+spatialL2 T (fun t => Y.y₁ t L) ≤ e) (e1 : e ≤ 1) :
    (∀ t ∈ Icc 0 T, spatialL2 L (Y.y t) ≤ e) ∧
    spatialL2 T (fun t => spatialL2 L (Y.y₁ t)) ≤ Real.sqrt (1+3*L)*e := by
  have sup (s : ℝ) (hs : s ∈ Icc 0 T) := (L2sup hL hT Y right hs).trans he
  refine ⟨sup,?_⟩
  let V := fun s => spatialL2 L (Y.y₁ s)
  let u := fun s => Y.y₁ s L
  let F := fun s => ∫ x in 0..L, x*(Y.y s x)^2
  let b := fun s x => (Y.y s x)^2-3*(Y.y₁ s x)^2+2/3*(Y.y s x)^3
  let B := fun s => ∫ x in 0..L, b s x
  have cV : Continuous V := Real.continuous_sqrt.comp
    (continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry (fun s x => (Y.y₁ s x)^2)) from Y.contX.pow 2) 0 L)
  have cu : Continuous u := Y.contX.comp (continuous_id.prodMk continuous_const)
  have cb : Continuous (Function.uncurry b) :=
    ((Y.contY.pow 2).sub (continuous_const.mul (Y.contX.pow 2))).add (continuous_const.mul (Y.contY.pow 3))
  have cB : Continuous B := continuous_parametric_intervalIntegral_of_continuous' cb 0 L
  have cp : Continuous (fun s => L*(u s)^2) := continuous_const.mul (cu.pow 2)
  have ep : 0 ≤ e := (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans he
  have pt (s : ℝ) (hs : s ∈ Icc 0 T) : B s+L*(u s)^2 ≤
      (1+L)*e^2+L*(u s)^2-2*(V s)^2 := by
    have h := bulk_bound hL (fun x hx => (Y.space s x hx).1)
      (Y.contX.comp (continuous_const.prodMk continuous_id)) (Y.left s hs)
      (Y.contY.comp (continuous_const.prodMk continuous_id)) (sup s hs) ep e1
    change B s+2*(V s)^2 ≤ _ at h
    linarith only [h]
  have htime := integral_eq_sub_of_hasDerivAt (f := F) (f' := fun s => B s+L*(u s)^2)
    (a := 0) (b := T) (fun s hs => weighted_rate hL Y (uIcc_of_le hT.le ▸ hs)
      (right s (uIcc_of_le hT.le ▸ hs))) ((cB.add cp).intervalIntegrable _ _)
  have m := integral_mono_on (μ := volume) (f := fun s => B s+L*(u s)^2)
    (g := fun s => (1+L)*e^2+L*(u s)^2-2*(V s)^2) hT.le ((cB.add cp).intervalIntegrable _ _)
    (((continuous_const.add cp).sub (continuous_const.mul (cV.pow 2))).intervalIntegrable _ _) pt
  rw [htime,integral_sub (f := fun s => (1+L)*e^2+L*(u s)^2) (g := fun s => 2*(V s)^2)
    ((continuous_const.add cp).intervalIntegrable _ _) ((continuous_const.mul (cV.pow 2)).intervalIntegrable _ _),
    integral_add (f := fun _ => (1+L)*e^2) (g := fun s => L*(u s)^2)
      intervalIntegrable_const (cp.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at m
  have y0p : 0 ≤ spatialL2 L (Y.y 0) := Real.sqrt_nonneg _
  have up : 0 ≤ spatialL2 T u := Real.sqrt_nonneg _
  change spatialL2 L (Y.y 0)+spatialL2 T u ≤ e at he
  have y0e : spatialL2 L (Y.y 0) ≤ e := by linarith only [he,up]
  have ue : spatialL2 T u ≤ e := by linarith only [he,y0p]
  have y0c : Continuous (Y.y 0) := Y.contY.comp (continuous_const.prodMk continuous_id)
  have w0 : F 0 ≤ L*(spatialL2 L (Y.y 0))^2 := by
    rw [spatialL2_sq hL.le,← intervalIntegral.integral_const_mul]
    exact integral_mono_on hL.le ((continuous_id.mul (y0c.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul (y0c.pow 2)).intervalIntegrable _ _)
      (fun x hx => mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _))
  have wp : 0 ≤ F T := integral_nonneg hL.le (fun x hx => mul_nonneg hx.1 (sq_nonneg _))
  have y2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ y0p ep).mpr y0e) hL.le
  have u2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ up ep).mpr ue) hL.le
  have te := mul_le_mul_of_nonneg_right short (show 0 ≤ (1+L)*e^2 by positivity)
  have un := spatialL2_sq hT.le u
  change spatialL2 T V ≤ Real.sqrt (1+3*L)*e
  apply le_of_sq_le_sq (b := Real.sqrt (1+3*L)*e) _ (mul_nonneg (Real.sqrt_nonneg _) ep)
  rw [spatialL2_sq hT.le,mul_pow,Real.sq_sqrt (by positivity)]
  rw [← un] at m
  nlinarith only [m,wp,w0,y2,u2,te,mul_nonneg (show 0 ≤ 1+3*L by positivity) (sq_nonneg e)]

end KdVFull.Lift
