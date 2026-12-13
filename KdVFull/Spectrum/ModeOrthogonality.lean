module
public import KdVFull.Spectrum.InvisibleModes
public import KdV.Moment.Green

@[expose] public section
noncomputable section
open KdV KdV.Spectrum Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

private abbrev z {L k l} (F : FrequencyData L k l) (d : ℝ) (n : ℕ) :=
  modeJet n F.a F.b F.c F.p d 0

private theorem z_cont {L k l} (F : FrequencyData L k l) (d : ℝ) (n : ℕ) :
    Continuous (z F d n) := by unfold z modeJet mix jet; fun_prop

private theorem z_airy {L k l} (F : FrequencyData L k l) (d x : ℝ) :
    z F d 1 x + z F d 3 x = F.p*z F (d+π/2) 0 x := by
  have h (r : ℝ) (e : r-r^3=F.p) : jet 1 r F.p d 0 x + jet 3 r F.p d 0 x =
      F.p*jet 0 r F.p (d+π/2) 0 x := by
    simp only [jet,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,pow_zero,pow_one,mul_zero,
      sub_zero,add_zero,show r*x+d+3*(π/2)=r*x+d+π/2+π by ring,cos_add_pi,← add_assoc,←e]
    ring
  unfold z modeJet mix
  linear_combination (F.b-F.c)*h F.a F.ha + (F.c-F.a)*h F.b F.hb + (F.a-F.b)*h F.c F.hc

private theorem modes_inner {L k l i j} (hL : 0<L) (F : FrequencyData L k l) (G : FrequencyData L i j)
    (d e : ℝ) : ⟪modeState hL F d,modeState hL G e⟫ = ∫ x in 0..L, z F d 0 x*z G e 0 x := by
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo]
  have H := intervalInner_eq (modeState hL F d) (modeState hL G e) (modeState_ae hL F d)
  refine H.trans (integral_congr_ae ?_)
  filter_upwards [modeState_ae hL G e] with x hx
  exact (congrArg (· * z F d 0 x) hx).trans (mul_comm ..)

/-- Green's identity for any two of the actual rotating packets. -/
theorem rotating_inner_green {L k l i j} (hL : 0<L) (F : FrequencyData L k l) (G : FrequencyData L i j)
    (d e : ℝ) : F.p*⟪modeState hL F (d+π/2),modeState hL G e⟫ +
      G.p*⟪modeState hL F d,modeState hL G (e+π/2)⟫ = 0 := by
  have H := Moment.airy_green_integral (a := 0) (b := L)
    (f := z F d 0) (f₁ := z F d 1) (f₂ := z F d 2) (f₃ := z F d 3)
    (h := z G e 0) (h₁ := z G e 1) (h₂ := z G e 2) (h₃ := z G e 3)
    (fun x _ => ⟨modeJet_x 0 ..,modeJet_x 1 ..,modeJet_x 2 ..,modeJet_x 0 ..,modeJet_x 1 ..,modeJet_x 2 ..⟩)
    ((((z_cont F d 1).add (z_cont F d 3)).mul (z_cont G e 0)).add
      ((z_cont F d 0).mul ((z_cont G e 1).add (z_cont G e 3))) |>.intervalIntegrable _ _)
  obtain ⟨a,b,c,f,_,_⟩ := boundary_jet F d 0
  obtain ⟨i,j,k,l,_,_⟩ := boundary_jet G e 0
  change z F d 0 0=0 at a
  change z F d 0 L=0 at b
  change z F d 1 0=0 at c
  change z F d 1 L=0 at f
  change z G e 0 0=0 at i
  change z G e 0 L=0 at j
  change z G e 1 0=0 at k
  change z G e 1 L=0 at l
  simp only [Moment.greenFlux,a,b,c,f,i,j,k,l,mul_zero,zero_mul,add_zero,sub_zero] at H
  rw [modes_inner,modes_inner,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (f := fun x => F.p*(z F (d+π/2) 0 x*z G e 0 x))
      (g := fun x => G.p*(z F d 0 x*z G (e+π/2) 0 x)) ((continuous_const.mul ((z_cont F _ 0).mul (z_cont G _ 0))).intervalIntegrable _ _)
      ((continuous_const.mul ((z_cont F _ 0).mul (z_cont G _ 0))).intervalIntegrable _ _)]
  refine (intervalIntegral.integral_congr (fun x _ => ?_)).trans H
  rw [z_airy,z_airy]
  ring

private theorem modeState_period {L k l} (hL : 0<L) (F : FrequencyData L k l) (d : ℝ) :
    modeState hL F (d+π/2+π/2) = -modeState hL F d := by
  apply Lp.ext
  filter_upwards [modeState_ae hL F (d+π/2+π/2),modeState_ae hL F d,Lp.coeFn_neg (modeState hL F d)] with x h g n
  rw [h,n]
  change _ = -(modeState hL F d x)
  rw [g]
  simp only [modeJet,mix,jet,Nat.cast_zero,pow_zero,mul_zero,sub_zero,zero_mul,add_zero,one_mul,
    show d+π/2+π/2=d+π by ring,←add_assoc,cos_add_pi]
  ring

/-- Distinct positive frequencies give orthogonal real rotating planes, for every phase. -/
theorem rotating_modes_orthogonal {L k l i j} (hL : 0<L) (F : FrequencyData L k l) (G : FrequencyData L i j)
    (hne : F.p^2≠G.p^2) (d e : ℝ) : ⟪modeState hL F d,modeState hL G e⟫ = 0 := by
  have A := rotating_inner_green hL F G (d+π/2) e
  have B := rotating_inner_green hL F G d (e+π/2)
  rw [modeState_period,inner_neg_left] at A
  rw [modeState_period,inner_neg_right] at B
  apply (mul_eq_zero.mp (show (F.p^2-G.p^2)*⟪modeState hL F d,modeState hL G e⟫=0 by
    linear_combination -F.p*A+G.p*B)).resolve_left (sub_ne_zero.mpr hne)

/-- Quadrature phases have zero inner product and equal nonzero norm. -/
theorem rotating_quadrature {L k l} (hL : 0<L) (F : FrequencyData L k l) :
    ⟪modeState hL F 0,modeState hL F (π/2)⟫=0 ∧
      ‖modeState hL F 0‖=‖modeState hL F (π/2)‖ ∧ modeState hL F 0≠0 := by
  have a := rotating_inner_green hL F F 0 0
  simp only [zero_add] at a
  rw [real_inner_comm (modeState hL F 0) (modeState hL F (π/2))] at a
  have b := rotating_inner_green hL F F (0+π/2) 0
  rw [modeState_period,inner_neg_left] at b
  simp only [zero_add,real_inner_self_eq_norm_sq] at b
  have ind := (linearIndependent_fin2.mp (independent_mode_states hL F)).1
  refine ⟨(mul_eq_zero.mp (show F.p*⟪modeState hL F 0,modeState hL F (π/2)⟫=0 by linarith only [a])).resolve_left F.hp,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,ind⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show F.p*(‖modeState hL F 0‖^2-‖modeState hL F (π/2)‖^2)=0 by
    linarith only [b])).resolve_left F.hp)

end KdVFull.Spectrum
