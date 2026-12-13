module
public import KdVFull.Endpoints.DunfordKernel
public import KdVFull.Endpoints.SectorialRays

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 14
open Set MeasureTheory KdV Complex
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0<L)
local notation "R" => complexPositiveResolvent hL 1
local notation "S" => (1-R)
local notation "Op" => (IntervalCL2 L →L[ℂ] IntervalCL2 L)

abbrev logarithmicRayPoint (θ x : ℝ) : ℂ := (x:ℂ)+(θ:ℂ)*I

private theorem ray_valid {θ : ℝ} (hc : Real.cos θ= -(1/2:ℝ)) (x : ℝ) :
    0<(-Complex.exp (logarithmicRayPoint θ x)).re ∧ Complex.exp (logarithmicRayPoint θ x)≠ -1 := by
  have re : (Complex.exp (logarithmicRayPoint θ x)).re=Real.exp x * (-(1/2:ℝ)) := by
    simp [Complex.exp_re,logarithmicRayPoint,hc]
  refine ⟨by rw [Complex.neg_re,re]; nlinarith only [Real.exp_pos x],?_⟩
  intro e
  have n := congrArg norm e
  have er : Real.exp x=1 := by simpa [Complex.norm_exp,logarithmicRayPoint] using n
  rw [e,er] at re
  norm_num at re

private theorem kernel_zero_ray {θ : ℝ} (hc : Real.cos θ= -(1/2:ℝ)) (α x : ℝ) :
    dunfordKernel hL α 0 (logarithmicRayPoint θ x)=sectorShiftKernel hL α (logarithmicRayPoint θ x)+rationalCorrection α 0 (logarithmicRayPoint θ x) • R := by
  obtain ⟨p,n⟩ := ray_valid hc x
  simpa only [sectorShiftKernel,rationalCorrection,pow_zero,mul_one] using dunfordKernel_zero hL p n α

private theorem kernel_succ_ray {θ : ℝ} (hc : Real.cos θ= -(1/2:ℝ)) (α x : ℝ) (m : ℕ) :
    dunfordKernel hL α (m+1) (logarithmicRayPoint θ x)=dunfordKernel hL α m (logarithmicRayPoint θ x)*S+
      rationalCorrection α (m+1) (logarithmicRayPoint θ x) • R := by
  obtain ⟨p,n⟩ := ray_valid hc x
  exact dunfordKernel_succ hL p n α m

theorem dunford_ray_integrable {α θ : ℝ} (ha : α∈Ioo 0 1) (ht : |θ|≤dunfordAngle)
    (hc : Real.cos θ= -(1/2:ℝ)) (m : ℕ) :
    Integrable (fun x : ℝ => dunfordKernel hL α m ((x:ℂ)+(θ:ℂ)*I)) := by
  induction m with
  | zero =>
    simp_rw [show ∀ x : ℝ, dunfordKernel hL α 0 ((x:ℂ)+(θ:ℂ)*I)=_ from kernel_zero_ray hL hc α]
    exact (sectorShiftKernel_integrable hL ha hc.le).add ((rationalCorrection_integrable ha 0 ht).smul_const R)
  | succ m ih =>
    simp_rw [show ∀ x : ℝ, dunfordKernel hL α (m+1) ((x:ℂ)+(θ:ℂ)*I)=_ from fun x => kernel_succ_ray hL hc α x m]
    exact (ih.mul_const S).add ((rationalCorrection_integrable ha (m+1) ht).smul_const R)

private theorem integral_zero {α θ : ℝ} (ha : α∈Ioo 0 1) (ht : |θ|≤dunfordAngle)
    (hc : Real.cos θ= -(1/2:ℝ)) :
    (∫ x : ℝ, dunfordKernel hL α 0 (logarithmicRayPoint θ x)) =
      (∫ x : ℝ, sectorShiftKernel hL α (logarithmicRayPoint θ x))+(∫ x : ℝ, rationalCorrection α 0 (logarithmicRayPoint θ x)) • R := by
  simp_rw [kernel_zero_ray hL hc]
  rw [integral_add (sectorShiftKernel_integrable hL ha hc.le) ((rationalCorrection_integrable ha 0 ht).smul_const R),
    integral_smul_const]

private theorem integral_succ {α θ : ℝ} (ha : α∈Ioo 0 1) (ht : |θ|≤dunfordAngle)
    (hc : Real.cos θ= -(1/2:ℝ)) (m : ℕ) :
    (∫ x : ℝ, dunfordKernel hL α (m+1) (logarithmicRayPoint θ x)) =
      (∫ x : ℝ, dunfordKernel hL α m (logarithmicRayPoint θ x))*S+(∫ x : ℝ, rationalCorrection α (m+1) (logarithmicRayPoint θ x)) • R := by
  have i := dunford_ray_integrable hL ha ht hc m
  simp_rw [kernel_succ_ray hL hc]
  rw [integral_add (i.mul_const S) ((rationalCorrection_integrable ha (m+1) ht).smul_const R),integral_smul_const]
  let C := (ContinuousLinearMap.compL ℂ (IntervalCL2 L) (IntervalCL2 L) (IntervalCL2 L)).flip S
  exact congrArg (fun v => v+_) (C.integral_comp_comm i)

/-- The bounded Dunford value of the principal symbol z^(m+α)/(1+z)^(m+1)
on the lower and upper rays, oriented around the spectrum. -/
def dunfordBoundedValue (α : ℝ) (m : ℕ) : Op := ((2*(Real.pi:ℂ)*I)⁻¹) •
  ((∫ x : ℝ, dunfordKernel hL α m (logarithmicRayPoint (-dunfordAngle) x))-
   (∫ x : ℝ, dunfordKernel hL α m (logarithmicRayPoint dunfordAngle x)))

theorem dunford_bounded_symbol {α : ℝ} (ha : α∈Ioo 0 1) (m : ℕ) :
    dunfordBoundedValue hL α m=regularizedFraction hL α*S^m := by
  have hi : |dunfordAngle|≤dunfordAngle := (abs_of_pos dunfordAngle_pos).le
  have lo : |-dunfordAngle|≤dunfordAngle := by rwa [abs_neg]
  have lc : Real.cos (-dunfordAngle)= -(1/2:ℝ) := by rw [Real.cos_neg,cos_dunfordAngle]
  have cancel (a b c : Op) : (a+c)-(b+c)=a-b := by abel
  induction m with
  | zero =>
    rw [dunfordBoundedValue,integral_zero hL ha lo lc,integral_zero hL ha hi cos_dunfordAngle,
      rationalCorrection_rays ha 0,cancel,pow_zero,mul_one]
    exact sectorShiftKernel_dunford hL ha
  | succ m ih =>
    rw [dunfordBoundedValue,integral_succ hL ha lo lc,integral_succ hL ha hi cos_dunfordAngle,
      rationalCorrection_rays ha (m+1),cancel,←sub_mul,←scalar_mul_composition]
    change dunfordBoundedValue hL α m*S=_
    rw [ih,pow_succ,mul_assoc]

/-- The regularized sectorial power of the physical complex operator.
Integral powers use the differential iterate. Fractional powers use the
injective anchor (1+A)^(-(m+1)) and the two-ray Dunford integral. -/
def sectorialPowerGraph (s : ℝ) : Set (IntervalCL2 L × IntervalCL2 L) :=
  let m := ⌊s⌋₊
  if s=(m:ℝ) then {p | KdVComplexIterate L m p.1 p.2}
  else {p | (R^(m+1)) p.2=dunfordBoundedValue hL (s-m) m p.1}

theorem sectorial_equals_balakrishnan {s : ℝ} (hs : 0≤s) :
    sectorialPowerGraph hL s=closure (positivePowerCore hL s) := by
  rw [regularized_equals_closed_power hL hs]
  by_cases e : s=(⌊s⌋₊:ℝ)
  · ext p
    simp only [sectorialPowerGraph,regularizedPositiveGraph,ite_eq_left e,mem_ofPred_eq]
    exact iterate_iff_regularized hL _ _ _
  · have ha : s-(⌊s⌋₊:ℝ)∈Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm e)),
        by linarith [Nat.lt_floor_add_one s]⟩
    simp only [sectorialPowerGraph,regularizedPositiveGraph,ite_eq_right e,dunford_bounded_symbol hL ha]
    rfl

theorem real_sectorial_graph {s : ℝ} (hs : 0≤s) (x y : IntervalL2 L) :
    (x,y)∈realPowerGraph hL hs ↔ (embedReal L x,embedReal L y)∈sectorialPowerGraph hL s := by
  rw [sectorial_equals_balakrishnan hL hs]
  rfl

end KdVFull.Endpoints
