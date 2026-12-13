module
public import KdVFull.Static.CubicProfiles
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
open Set KdVFull.Static.CubicProfiles
open scoped ContDiff
namespace KdVFull.Spectrum

/-- An invisible classical spatial eigenfunction, with both endpoint values
and both slope traces zero. The spectral parameter may be complex. -/
structure OverdeterminedMode (L : ℝ) (lam : ℂ) where
  f : S
  nonzero : ∃ x ∈ Icc 0 L, eval x f ≠ 0
  ode : ∀ x ∈ Icc 0 L, eval x (K f) = lam * eval x f
  left : eval 0 f = 0 ∧ eval 0 (D f) = 0
  right : eval L f = 0 ∧ eval L (D f) = 0

private theorem profileDerivative (f : S) (x : ℝ) :
    HasDerivAt f.val (eval x (D f)) x :=
  ((contDiff_infty_iff_deriv.mp f.property).1 x).hasDerivAt

theorem OverdeterminedMode.curvature_ne_zero {L : ℝ} {lam : ℂ} (M : OverdeterminedMode L lam) :
    eval 0 (D (D M.f)) ≠ 0 := by
  let P := ℂ × ℂ × ℂ
  let X := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let V := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let A := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let B : P →L[ℂ] P := V.prod (A.prod (lam • X - V))
  let U := fun x => (M.f.val x,(D M.f).val x,(D (D M.f)).val x)
  have du (x) (hx : x ∈ Icc 0 L) : HasDerivAt U (B (U x)) x := by
    have eq := M.ode x hx
    change (D M.f).val x + (D (D (D M.f))).val x = lam*M.f.val x at eq
    have e : (D (D (D M.f))).val x = lam*M.f.val x-(D M.f).val x := by linear_combination eq
    have hh := (profileDerivative M.f x).prodMk ((profileDerivative (D M.f) x).prodMk
      (profileDerivative (D (D M.f)) x))
    change HasDerivAt U ((D M.f).val x,(D (D M.f)).val x,(D (D (D M.f))).val x) x at hh
    rw [e] at hh
    exact hh
  intro hz
  have eq : EqOn U (fun _ => (0:P)) (Icc 0 L) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => B) (s := fun _ => univ)
      (fun _ _ => B.lipschitzWith.lipschitzOnWith)
      (fun x hx => (du x hx).continuousAt.continuousWithinAt)
      (fun x hx => (du x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const ?_ (fun _ _ => mem_univ _) ?_
    · intro x _
      rw [map_zero]
      exact (hasDerivAt_const x (0:P)).hasDerivWithinAt
    · change (eval 0 M.f,eval 0 (D M.f),eval 0 (D (D M.f))) = (0,0,0)
      rw [M.left.1,M.left.2,hz]
  obtain ⟨x,hx,hn⟩ := M.nonzero
  exact hn (congrArg Prod.fst (eq hx))

private def concomitant (f g : S) := f*g + D (D f)*g - D f*D g + f*D (D g)

/-- The left curvature determines an entire overdetermined eigenprofile
on the physical interval, up to its scalar normalization. -/
theorem OverdeterminedMode.proportional {L : ℝ} {lam : ℂ}
    (M N : OverdeterminedMode L lam) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 L, eval x M.f = c * eval x N.f := by
  let c := eval 0 (D (D M.f)) / eval 0 (D (D N.f))
  refine ⟨c, div_ne_zero M.curvature_ne_zero N.curvature_ne_zero, ?_⟩
  intro x hx
  by_contra ne
  let f := M.f - C c * N.f
  let Z : OverdeterminedMode L lam := {
    f := f
    nonzero := ⟨x,hx,by simpa only [f,map_sub,map_mul,eval_const,sub_ne_zero] using ne⟩
    ode := fun t ht => by
      simp only [f,Ksub,Kscale,map_sub,map_mul,eval_const,M.ode t ht,N.ode t ht]
      ring
    left := by simp [f,D_sub,Dscale,eval_const,M.left.1,M.left.2,N.left.1,N.left.2]
    right := by simp [f,D_sub,Dscale,eval_const,M.right.1,M.right.2,N.right.1,N.right.2] }
  apply Z.curvature_ne_zero
  change eval 0 (D (D f)) = 0
  simp only [f,D_sub,Dscale,map_sub,map_mul,eval_const,c]
  rw [div_mul_cancel₀ _ N.curvature_ne_zero,sub_self]

private theorem concomitant_deriv (f g : S) :
    D (concomitant f g) = K f*g + f*K g := by
  simp only [concomitant,K,D_add,D_sub,D_mul]
  ring

/-- Bilinear Green orthogonality for modes whose eigenvalues do not sum
to zero; opposite imaginary eigenvalues form a conjugate pair. -/
theorem OverdeterminedMode.product_integral_zero {L : ℝ} (hL : 0 < L) {lam mu : ℂ}
    (M : OverdeterminedMode L lam) (N : OverdeterminedMode L mu) (hne : lam+mu ≠ 0) :
    (∫ x in (0:ℝ)..L, eval x M.f * eval x N.f) = 0 := by
  let B := concomitant M.f N.f
  have bd (x) (hx : x ∈ Icc 0 L) :
      HasDerivAt B.val ((lam+mu)*(eval x M.f * eval x N.f)) x := by
    have d := profileDerivative B x
    change HasDerivAt B.val (eval x (D (concomitant M.f N.f))) x at d
    rw [concomitant_deriv,map_add,map_mul,map_mul,M.ode x hx,N.ode x hx] at d
    convert d using 1
    ring
  have cf : Continuous (fun x => (lam+mu)*(eval x M.f * eval x N.f)) :=
    continuous_const.mul (((show ContDiff ℝ ∞ M.f.val from M.f.property).continuous).mul
      (show ContDiff ℝ ∞ N.f.val from N.f.property).continuous)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => bd x (uIcc_of_le hL.le ▸ hx)) (cf.intervalIntegrable 0 L)
  change (∫ x in (0:ℝ)..L, (lam+mu)*(eval x M.f * eval x N.f)) =
    eval L (concomitant M.f N.f) - eval 0 (concomitant M.f N.f) at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [concomitant,map_add,map_sub,map_mul,M.left.1,M.left.2,M.right.1,M.right.2,
    N.left.1,N.right.1,mul_zero,zero_mul,add_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hne

theorem OverdeterminedMode.transfer {L : ℝ} (hL : 0 < L) {lam : ℂ}
    (M : OverdeterminedMode L lam) (g : S)
    (hg : ∀ x ∈ Icc 0 L, eval x (K g) = -lam*eval x g) :
    eval L (D (D M.f))*eval L g = eval 0 (D (D M.f))*eval 0 g := by
  let B := concomitant M.f g
  have hd (x) (hx : x ∈ Icc 0 L) : HasDerivAt B.val (0:ℂ) x := by
    have hh := profileDerivative B x
    change HasDerivAt B.val (eval x (D (concomitant M.f g))) x at hh
    rw [concomitant_deriv,map_add,map_mul,map_mul,M.ode x hx,hg x hx] at hh
    convert hh using 1
    ring
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := B.val) (f' := fun _ => (0:ℂ)) (fun x hx => hd x (uIcc_of_le hL.le ▸ hx))
    (continuous_const.intervalIntegrable 0 L)
  have ej : B.val L - B.val 0 = 0 := by simpa only [intervalIntegral.integral_zero] using j.symm
  have e : eval L (concomitant M.f g) = eval 0 (concomitant M.f g) := sub_eq_zero.mp ej
  simpa [concomitant,M.left.1,M.left.2,M.right.1,M.right.2] using e

private def expo (z : ℂ) : S := ⟨fun x => Complex.exp (z*(x:ℂ)),by
  change ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (z*(x:ℂ)))
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp⟩
private def coord : S := ⟨fun x : ℝ => (x:ℂ),by
  change ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ))
  exact Complex.ofRealCLM.contDiff⟩

private theorem dexpo (z : ℂ) : D (expo z) = C z * expo z := by
  ext x
  have hh := (((hasDerivAt_id x).ofReal_comp.const_mul z).cexp).deriv
  simpa [D,expo,C,mul_comm] using hh

private theorem dcoord : D coord = C 1 := by
  ext x
  exact (hasDerivAt_id x).ofReal_comp.deriv

private theorem kexpo (z : ℂ) : K (expo z) = C (z+z^3)*expo z := by
  rw [K,dexpo,Dscale,dexpo,Dscale,Dscale,dexpo]
  ext x
  change z*Complex.exp _ + z*(z*(z*(Complex.exp _))) = (z+z^3)*Complex.exp _
  ring

/-- Every root of the adjoint cubic has the same endpoint multiplier. -/
theorem OverdeterminedMode.root_transfer {L : ℝ} (hL : 0 < L) {lam z : ℂ}
    (M : OverdeterminedMode L lam) (hz : z+z^3 = -lam) :
    eval L (D (D M.f)) * Complex.exp (z*(L:ℂ)) = eval 0 (D (D M.f)) := by
  have h := M.transfer hL (expo z) (fun x _ => by rw [kexpo,map_mul,eval_const,hz])
  change _ * Complex.exp _ = _ * Complex.exp (z*(0:ℝ)) at h
  simpa using h

/-- Testing also against x exp(zx) rules out a repeated root. -/
theorem OverdeterminedMode.simple_roots {L : ℝ} (hL : 0 < L) {lam z : ℂ}
    (M : OverdeterminedMode L lam) (hz : z+z^3 = -lam) : 1+3*z^2 ≠ 0 := by
  intro repeated
  have dzero : D 0 = 0 := D_const 0
  have hg (x : ℝ) : eval x (K (coord*expo z)) = -lam*eval x (coord*expo z) := by
    simp only [K,D_mul,D_add,dcoord,D_const,dexpo,dzero,map_add,map_mul,map_zero,eval_const]
    linear_combination (eval x (expo z))*repeated + (eval x coord*eval x (expo z))*hz
  have h := M.transfer hL (coord*expo z) (fun x _ => hg x)
  simp only [map_mul] at h
  change _*((L:ℂ)*Complex.exp _) = _*(((0:ℝ):ℂ)*Complex.exp _) at h
  simp only [Complex.ofReal_zero,zero_mul,mul_zero] at h
  have lne : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have curv := (mul_eq_zero.mp h).resolve_right (mul_ne_zero lne (Complex.exp_ne_zero _))
  exact M.curvature_ne_zero (by rw [← M.root_transfer hL hz,curv,zero_mul])

theorem OverdeterminedMode.equal_multipliers {L : ℝ} (hL : 0 < L) {lam z w : ℂ}
    (M : OverdeterminedMode L lam) (hz : z+z^3 = -lam) (hw : w+w^3 = -lam) :
    Complex.exp (z*(L:ℂ)) = Complex.exp (w*(L:ℂ)) := by
  have ne : eval L (D (D M.f)) ≠ 0 := by
    intro h
    exact M.curvature_ne_zero (by rw [← M.root_transfer hL hz,h,zero_mul])
  exact mul_left_cancel₀ ne ((M.root_transfer hL hz).trans (M.root_transfer hL hw).symm)

end KdVFull.Spectrum
