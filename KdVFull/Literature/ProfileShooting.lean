module
public import KdVFull.Literature.AdmissibleParameters
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
open KdVFull.Static.CubicProfiles Set MeasureTheory
open scoped ContDiff
namespace KdVFull.Literature.CC04

private abbrev Jet := ℂ × ℂ × ℂ
private def system (k : ℂ) : Jet →L[ℝ] Jet :=
  let X := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let P := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let Q := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  (P.prod (Q.prod ((-k) • X-P))).restrictScalars ℝ

private theorem propagate (k : ℂ) (f : S) (p : Jet) :
    ∃ Y : ℝ → Jet, ContDiff ℝ ∞ Y ∧ Y 0=p ∧
      (∀ x, HasDerivAt Y (system k (Y x)+(0,0,eval x f)) x) ∧
      (∀ x, Y x = NormedSpace.exp (x • system k) p +
        NormedSpace.exp (x • system k) (∫ s in (0:ℝ)..x,
          NormedSpace.exp ((-s) • system k) (0,0,eval s f))) := by
  let B := system k
  let E := fun x : ℝ => NormedSpace.exp (x • B)
  let F : ℝ → Jet := fun x => (0,0,eval x f)
  let g := fun s : ℝ => E (-s) (F s)
  let I := fun x : ℝ => ∫ s in (0:ℝ)..x, g s
  have ce : ContDiff ℝ ∞ (NormedSpace.exp : (Jet →L[ℝ] Jet) → _) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have eS : ContDiff ℝ ∞ E := ce.comp (contDiff_id.smul contDiff_const)
  have cg : ContDiff ℝ ∞ g := (eS.comp contDiff_neg).clm_apply
    (contDiff_const.prodMk (contDiff_const.prodMk (show ContDiff ℝ ∞ f.val from f.property)))
  have di (x) : HasDerivAt I (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (cg.continuous.intervalIntegrable 0 x)
      cg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuous.continuousAt
  have cI : ContDiff ℝ ∞ I := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (di x).differentiableAt,(funext fun x => (di x).deriv) ▸ cg⟩
  have inv (x) : E x * E (-x) = 1 := by
    let +nondep : NormedAlgebra ℚ (Jet →L[ℝ] Jet) := .restrictScalars ℚ ℝ _
    dsimp [E]
    rw [neg_smul x B,←NormedSpace.exp_add_of_commute (Commute.refl (x • B)).neg_right,
      add_neg_cancel,NormedSpace.exp_zero]
  let Y := fun x => E x (p+I x)
  refine ⟨Y,eS.clm_apply (contDiff_const.add cI),?_,?_,?_⟩
  · simp only [Y,E,I,intervalIntegral.integral_same,add_zero,zero_smul ℝ B,NormedSpace.exp_zero,one_apply_eq_self]
  · intro x
    have d := (hasDerivAt_exp_smul_const' B x).clm_apply ((di x).const_add p)
    have e : E x (g x)=F x := DFunLike.congr_fun (inv x) (F x)
    convert d using 1
    change B (E x (p+I x))+F x = B (E x (p+I x))+E x (g x)
    rw [e]
  · intro x; exact (E x).map_add .. 

private theorem from_jet {k : ℂ} {f : S} {Y : ℝ → Jet} (cY : ContDiff ℝ ∞ Y)
    (dY : ∀ x, HasDerivAt Y (system k (Y x)+(0,0,eval x f)) x) :
    ∃ u : S, (∀ t, eval t u = (Y t).1) ∧ (∀ t, eval t (D u) = (Y t).2.1) ∧
      (∀ t, eval t (D (D u)) = (Y t).2.2) ∧ ∀ t, eval t (K u)+k*eval t u=eval t f := by
  let u : S := ⟨fun t => (Y t).1,cY.fst⟩
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  let H := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)
  have d₁ (t) : (D u).val t = (Y t).2.1 := by
    have d := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t (dY t)
    simpa [system,u,D,Function.comp_def] using d.deriv
  have d₂ (t) : (D (D u)).val t = (Y t).2.2 := by
    change deriv (D u).val t=_
    rw [funext d₁]
    have d := P.hasFDerivAt.comp_hasDerivAt t (H.hasFDerivAt.comp_hasDerivAt t (dY t))
    simpa [P,H,system,Function.comp_def] using d.deriv
  have d₃ (t) : (D (D (D u))).val t = (-k)*(Y t).1-(Y t).2.1+eval t f := by
    change deriv (D (D u)).val t=_
    rw [funext d₂]
    have d := Q.hasFDerivAt.comp_hasDerivAt t (H.hasFDerivAt.comp_hasDerivAt t (dY t))
    simpa [Q,H,system,Function.comp_def] using d.deriv
  refine ⟨u,fun _ => rfl,d₁,d₂,fun t => ?_⟩
  change (D u).val t+(D (D (D u))).val t+k*(Y t).1=_
  rw [d₁,d₃]
  ring

/-- For any smooth complex forcing the periodic-slope Dirichlet problem
has a smooth profile on the original interval at every resolvent parameter. -/
theorem forced_profile_exists {L : ℝ} (hL : 0<L) {k : ℂ} (hk : k ∉ operatorSpectrum L) (f : S) :
    ∃ u : S, boundary L u ∧ ∀ x, eval x (K u)+k*eval x u=eval x f := by
  let E := NormedSpace.exp (L • system k)
  let X := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let P := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  let B : Jet →L[ℝ] Jet := X.prod ((X.comp E).prod (P-P.comp E))
  have inj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro p h
    obtain ⟨Y,cY,h0,dY,eq⟩ := propagate k (C 0) p
    obtain ⟨u,val,der,sec,ode⟩ := from_jet cY dY
    have endL : Y L=E p := by
      have zero (s : ℝ) : (NormedSpace.exp ((-s) • system k)) (0,0,eval s (C 0))=0 :=
        (NormedSpace.exp ((-s) • system k)).map_zero
      simpa only [zero,intervalIntegral.integral_zero,map_zero,add_zero,E] using eq L
    have ep : (p.1,(E p).1,p.2.1-(E p).2.1) = (0,0,0) := h
    have bc : boundary L u := ⟨by rw [val,h0]; exact congrArg Prod.fst ep,
      by rw [val,endL]; exact congrArg (fun z : Jet => z.2.1) ep,
      by rw [der,der,h0,endL]; exact sub_eq_zero.mp (congrArg (fun z : Jet => z.2.2) ep)⟩
    have z := trivialKernelOutsideSpectrum hL hk u bc (fun t _ => ode t)
    have eq0 : EqOn u.val (C 0).val (Icc 0 L) := fun t ht => z t ht
    have eq1 : EqOn (D u).val (D (C 0)).val (Icc 0 L) := fun _ ht => derivativeAgrees hL eq0 ht
    have left := left_mem_Icc.mpr hL.le
    have d1 := derivativeAgrees hL eq0 left
    have d2 := derivativeAgrees hL eq1 left
    rw [der,h0,D_const,map_zero] at d1
    rw [sec,h0,D_const,show D 0=0 from D_const 0,map_zero] at d2
    have z0 : p.1=0 := congrArg Prod.fst ep
    exact Prod.ext z0 (Prod.ext d1 d2)
  let q : Jet := E (∫ s in (0:ℝ)..L, NormedSpace.exp ((-s) • system k) (0,0,eval s f))
  obtain ⟨p,e⟩ := LinearMap.surjective_of_injective (f := B.toLinearMap) inj ((0:ℂ),-q.1,q.2.1)
  obtain ⟨Y,cY,h0,dY,eq⟩ := propagate k f p
  obtain ⟨u,val,der,_,ode⟩ := from_jet cY dY
  have atL : Y L=E p+q := eq L
  change (p.1,(E p).1,p.2.1-(E p).2.1)=((0:ℂ),-q.1,q.2.1) at e
  refine ⟨u,⟨?_,?_,?_⟩,ode⟩
  · rw [val,h0]; exact congrArg Prod.fst e
  · rw [val,atL,Prod.fst_add,show (E p).1= -q.1 from congrArg (fun z : Jet => z.2.1) e,neg_add_cancel]
  · rw [der,der,h0,atL]
    exact sub_eq_iff_eq_add'.mp (congrArg (fun z : Jet => z.2.2) e)

end KdVFull.Literature.CC04
