module
public import KdVFull.Lift.BackwardLift
public import KdVFull.Lift.SmoothEnergy

@[expose] public section
namespace KdVFull.Lift
open Set MeasureTheory intervalIntegral KdV.Estimates KdV

private theorem norm_eq_on {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (fg : ∀ x ∈ Icc 0 L, f x = g x) : spatialL2 L f = spatialL2 L g := by
  apply congrArg Real.sqrt
  exact integral_congr (fun x hx => congrArg (fun y : ℝ => y^2) (fg x (uIcc_of_le hL ▸ hx)))

private theorem sixth {L : ℝ} (hL : 0 ≤ L) (y : ℝ → ℝ) :
    spatialL2 L (fun x => y x/6) = spatialL2 L y/6 := by
  have p : 0 ≤ spatialL2 L (fun x => y x/6) := Real.sqrt_nonneg _
  have q : 0 ≤ spatialL2 L y/6 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  apply (sq_eq_sq₀ p q).mp
  rw [spatialL2_sq hL,div_pow,spatialL2_sq hL]
  calc
    _ = ∫ x in 0..L, (1/6^2)*(y x)^2 := integral_congr (fun x _ => by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

/-- Manuscript Lemma 4.1 for every L>0. Smooth compatible Neumann data
are measured solely by ε=‖y(0)‖₂+‖yₓ(·,L)‖₂. The right Dirichlet condition
is supplied explicitly because CylinderSource already stores only the left one. -/
theorem backward_lift_from_data {L : ℝ} (hL : 0 < L) :
    ∃ δ C D : ℝ, 0 < δ ∧ 0 < C ∧ 0 < D ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
    ∀ Y : KdV.Lift.CylinderSource L T, (∀ t ∈ Icc 0 T, Y.y t L = 0) →
    ∀ ε : ℝ, ε = spatialL2 L (Y.y 0)+spatialL2 T (fun t => Y.y₁ t L) → ε ≤ δ →
    ∃ F : Moment.ClassicalField L,
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
        F.dxx t x = -(Y.y t x/6)*F.val t x ∧
        F.dt t x = (Y.y₁ t x/6)*F.val t x-(1+2*(Y.y t x/6))*F.dx t x) ∧
      F.val T 0 = 1 ∧ F.dx T 0 = 0 ∧
      (∀ t ∈ Icc 0 T, (∀ x ∈ Icc 0 L, 1/2 < F.val t x) ∧
        spatialH2 L (fun x => F.val t x-1) (F.dx t) (F.dxx t) ≤ C*ε) ∧
      spatialH2 L (fun x => F.val T x-1) (F.dx T) (F.dxx T) ≤ D*spatialL2 L (Y.y T) := by
  obtain ⟨r,C,rp,Cp,main⟩ := backward_lift_on_energy_ball hL
  let K := 1+Real.sqrt (1+3*L)
  have kp : 0 < K := by dsimp [K]; positivity
  refine ⟨min 1 (r/K),C*K,(2*L^2+2*L+2)/6,lt_min zero_lt_one (div_pos rp kp),
    mul_pos Cp kp,by positivity,?_⟩
  intro T hT short Y right ε eps small
  let YE := Y.extend hL hT
  have ey (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      YE.y t x = Y.y t x := KdV.Lift.rectExtend_eq hL hT Y.y ht hx
  have ex (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      YE.y₁ t x = Y.y₁ t x := KdV.Lift.rectExtend_eq hL hT Y.y₁ ht hx
  have en : spatialL2 L (YE.y 0)+spatialL2 T (fun t => YE.y₁ t L) = ε := by
    rw [norm_eq_on hL.le (ey 0 ⟨le_rfl,hT.le⟩), norm_eq_on hT.le (fun t ht => ex t ht L ⟨hL.le,le_rfl⟩)]
    exact eps.symm
  have ep : 0 ≤ ε := eps ▸ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have eSmall := (le_div_iff₀ kp).mp (small.trans (min_le_right ..))
  obtain ⟨state,grad⟩ := nonlinear_classical_energy hL hT short YE
    (fun t ht => (ey t ht L ⟨hL.le,le_rfl⟩).trans (right t ht)) en.le (small.trans (min_le_left ..))
  have state' (t : ℝ) (ht : t ∈ Icc 0 T) : spatialL2 L (fun x => Y.y t x/6) ≤ K*ε := by
    rw [sixth hL.le,← norm_eq_on hL.le (ey t ht)]
    have hp := mul_nonneg (Real.sqrt_nonneg (1+3*L)) ep
    change _ ≤ (1+Real.sqrt (1+3*L))*ε
    nlinarith only [state t ht,ep,hp]
  have grad' : spatialL2 T (fun t => spatialL2 L (fun x => Y.y₁ t x/6)) ≤ K*ε := by
    have eq := norm_eq_on hT.le (f := fun t => spatialL2 L (fun x => Y.y₁ t x/6))
      (g := fun t => spatialL2 L (YE.y₁ t)/6) (fun t ht => by rw [sixth hL.le,norm_eq_on hL.le (ex t ht)])
    rw [eq,sixth hT.le]
    change _ ≤ (1+Real.sqrt (1+3*L))*ε
    nlinarith only [grad,ep,mul_nonneg (Real.sqrt_nonneg (1+3*L)) ep]
  obtain ⟨F,pair,f₀,v₀,H,term⟩ := main hT short (mul_nonneg kp.le ep)
    (mul_comm K ε ▸ eSmall) Y state' grad'
  refine ⟨F,pair,f₀,v₀,fun t ht => ⟨(H t ht).1,?_⟩,?_⟩
  · simpa only [mul_assoc] using (H t ht).2
  · rw [sixth hL.le] at term
    calc
      _ ≤ _ := term
      _ = _ := by ring

end KdVFull.Lift
