module
public import KdVFull.Static.DirichletBalance

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

/-- The derivative of the squared, L²-normalized critical free mode is
sin(x)/L. This fixes the normalization constant in the cubic integral. -/
theorem criticalFreeSquareSlope (n : ℕ) (hn : 0<n) {L : ℝ} (len : L=2*Real.pi*n) (hL : 0<L)
    (P : DirichletEigenProfile 0 (orderedState hL 0 (n-1)) (orderedValue hL 0 (n-1))) :
    ∀ x ∈ Icc 0 L, deriv (fun z => P.value z^2) x = (1/L)*Real.sin x := by
  let j := n-1
  let u := orderedState hL 0 j
  have E : orderedValue hL 0 j = 1/4 := by subst L; exact orderedCriticalFree n hn hL
  have un : ‖u‖=1 := (orderedState_spec hL 0 j).2.1
  have ne : u≠0 := by intro hz; simp [hz] at un
  obtain ⟨_,c,_,hc⟩ := freeEigenProfileSine hL ne (orderedState_spec hL 0 j).1 P
  have sc : Real.sqrt (orderedValue hL 0 j) = 1/2 := by
    rw [E,show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have val : EqOn P.value (fun x => c*Real.sin (x/2)) (Icc 0 L) := by
    intro x hx
    have hx' := hc x hx
    rw [sc] at hx'
    convert hx' using 2
    ring_nf
  have sinL : Real.sin L = 0 := by
    rw [len,show 2*Real.pi*n = (↑(2*n) : ℝ)*Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hs (x : ℝ) : HasDerivAt (fun z => (z-Real.sin z)/2) ((Real.sin (x/2))^2) x := by
    apply (((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).div_const 2).congr_deriv
    rw [Real.sin_sq_eq_half_sub,show 2*(x/2)=x by ring]
    ring
  have integ : (∫ x, (Real.sin (x/2))^2 ∂intervalMeasure L) = L/2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun x _ => hs x)
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2 |>.intervalIntegrable 0 L)
    rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at h
    simpa only [sinL,sub_zero,Real.sin_zero,sub_self,zero_div] using h
  have norm : c^2*(L/2) = 1 := by
    calc
      _ = ∫ x, c^2*(Real.sin (x/2))^2 ∂intervalMeasure L := by rw [integral_const_mul,integ]
      _ = ⟪u,u⟫ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [P.represents,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
        change u x = _ at hx
        rw [Real.inner_apply,hx,val (Ioo_subset_Icc_self hi)]
        ring
      _ = 1 := by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have norm' : c^2/2 = 1/L := (eq_div_iff hL.ne').mpr (by linarith)
  intro x hx
  have co := derivWithin_congr val (val hx)
  have d : HasDerivAt (fun z : ℝ => c * Real.sin (z/2)) (c*(Real.cos (x/2)*(1/2))) x :=
    ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).div_const 2)).const_mul c
  rw [(P.derivative x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx),
    d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)] at co
  change deriv (P.value^2) x = _
  rw [((P.derivative x).pow 2).deriv,co,val hx,←norm',
    show Real.sin x=2*Real.sin (x/2)*Real.cos (x/2) by
      simpa only [show 2*(x/2)=x by ring] using Real.sin_two_mul (x/2)]
  ring

theorem criticalSourceFlux (n : ℕ) (hn : 0<n) {L : ℝ} (len : L=2*Real.pi*n) (hL : 0<L)
    (F : SpatialL1 L) :
    dirichletSourceFlux hL 0 F (n-1) = (1/L)*∫ x, F x*Real.sin x ∂intervalMeasure L := by
  obtain ⟨P,_⟩ := (orderedState_spec hL 0 (n-1)).2.2
  rw [dirichletSourceFlux_integral hL 0 F (n-1) P,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  rw [criticalFreeSquareSlope n hn len hL P x (Ioo_subset_Icc_self hx)]
  ring

end KdVFull.Static
