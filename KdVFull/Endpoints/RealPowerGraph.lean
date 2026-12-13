module
public import KdVFull.Endpoints.PowerClosure

@[expose] public section
noncomputable section
open Set KdV MeasureTheory
namespace KdVFull.Endpoints
variable {L : ℝ} (hL : 0 < L)
include hL in

private theorem complex_graph_combine {x y f g : IntervalCL2 L} (h : ComplexOperatorGraph L x f)
    (j : ComplexOperatorGraph L y g) (a b : ℂ) :
    ComplexOperatorGraph L (a • x+b • y) (a • f+b • g) := by
  rw [complexPositive_graph hL zero_lt_one,one_smul]
  have H := (complexPositive_graph hL zero_lt_one x f).mp h
  have J := (complexPositive_graph hL zero_lt_one y g).mp j
  simp only [one_smul] at H J
  rw [show a • x+b • y+(a • f+b • g) = a • (x+f)+b • (y+g) by simp only [smul_add]; abel,
    map_add,map_smul,map_smul,←H,←J]

include hL in
private theorem complex_iterate_combine {x y f g : IntervalCL2 L} {m : ℕ}
    (h : KdVComplexIterate L m x f) (j : KdVComplexIterate L m y g) (a b : ℂ) :
    KdVComplexIterate L m (a • x+b • y) (a • f+b • g) := by
  induction m generalizing x y with
  | zero => change x=f at h; change y=g at j; rw [h,j]; rfl
  | succ m ih =>
    obtain ⟨v,hv,iv⟩ := h
    obtain ⟨w,hw,iw⟩ := j
    exact ⟨_,complex_graph_combine hL hv hw a b,ih iv iw⟩

private theorem power_core_combine {s : ℝ} (hs : 0 ≤ s) {p q : IntervalCL2 L × IntervalCL2 L}
    (hp : p ∈ positivePowerCore hL s) (hq : q ∈ positivePowerCore hL s) (a b : ℂ) :
    a • p+b • q ∈ positivePowerCore hL s := by
  by_cases eq : s = (⌊s⌋₊:ℝ)
  · simp only [positivePowerCore,ite_eq_left eq,mem_ofPred_eq] at hp hq ⊢
    exact complex_iterate_combine hL hp hq a b
  · let α := s-(⌊s⌋₊:ℝ)
    have ha : α ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm eq)),
      by dsimp [α]; linarith [Nat.lt_floor_add_one s]⟩
    simp only [positivePowerCore,ite_eq_right eq,mem_ofPred_eq] at hp hq ⊢
    obtain ⟨v,f,hv,g,i,e⟩ := hp
    obtain ⟨w,k,hw,j,i',e'⟩ := hq
    have u := complex_graph_combine hL g j a b
    refine ⟨_,_,complex_iterate_combine hL hv hw a b,u,positive_fraction_integrable hL ha u,?_⟩
    have ax : axisIntegrand hL α (a • f+b • k) =
        fun t => a • axisIntegrand hL α f t + b • axisIntegrand hL α k t := by
      funext t
      simp only [axisIntegrand,map_add,map_smul,smul_add,smul_comm (t^(α-1)) a,smul_comm (t^(α-1)) b]
    change a • p.2+b • q.2 = positiveFraction hL α (a • f+b • k)
    rw [e,e']
    unfold positiveFraction
    have ia : Integrable (fun t => a • axisIntegrand hL α f t) (volume.restrict (Ioi 0)) := i.smul a
    have ib : Integrable (fun t => b • axisIntegrand hL α k t) (volume.restrict (Ioi 0)) := i'.smul b
    rw [ax,integral_add ia ib,integral_smul,integral_smul,smul_add]
    rw [smul_comm a (Real.sin _ / _),smul_comm b (Real.sin _ / _)]

def complexPowerSubmodule {s : ℝ} (hs : 0 ≤ s) :
    Submodule ℂ (IntervalCL2 L × IntervalCL2 L) := by
  let m := ⌊s⌋₊
  have zero_graph : ComplexOperatorGraph L 0 0 := by
    rw [complexPositive_graph hL zero_lt_one]; simp
  have iz (n : ℕ) : KdVComplexIterate L n 0 0 := by
    induction n with | zero => rfl | succ _ ih => exact ⟨0,zero_graph,ih⟩
  let core : Submodule ℂ (IntervalCL2 L × IntervalCL2 L) :=
    { carrier := positivePowerCore hL s
      zero_mem' := by
        by_cases e : s = (⌊s⌋₊:ℝ)
        · rw [positivePowerCore,ite_eq_left e]; exact iz m
        · rw [positivePowerCore,ite_eq_right e]
          refine ⟨0,0,iz m,zero_graph,?_,?_⟩
          · change IntegrableOn (axisIntegrand hL _ 0) (Ioi 0)
            exact positive_fraction_integrable hL
              ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm e)),
                by linarith [Nat.lt_floor_add_one s]⟩ zero_graph
          · change 0=positiveFraction hL _ 0
            simp [positiveFraction,axisIntegrand]
      add_mem' := fun {p q} hp hq => by simpa using power_core_combine hL hs hp hq 1 1
      smul_mem' := fun a p hp => by simpa using power_core_combine hL hs hp hp a 0 }
  exact core.topologicalClosure

theorem complex_power_carrier {s : ℝ} (hs : 0 ≤ s) :
    (complexPowerSubmodule hL hs : Set (IntervalCL2 L × IntervalCL2 L)) =
      closure (positivePowerCore hL s) := rfl

def realPowerGraph {s : ℝ} (hs : 0 ≤ s) : Submodule ℝ (IntervalL2 L × IntervalL2 L) :=
  ((complexPowerSubmodule hL hs).restrictScalars ℝ).comap
    ((embedReal L).prodMap (embedReal L)).toLinearMap

def realPowerInclusion {s : ℝ} (hs : 0 ≤ s) : realPowerGraph hL hs →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp (realPowerGraph hL hs).subtypeL

theorem real_power_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (realPowerInclusion hL hs) := by
  rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨x',z⟩,hz⟩ h
  change x=x' at h
  subst x'
  have e := positive_power_single_valued hL hs hy hz
  have h' := congrArg (rePart L) e
  change rePart L (embedReal L y) = rePart L (embedReal L z) at h'
  simp only [re_embed] at h'
  subst z; rfl

theorem compact_real_power {s : ℝ} (hs : 0 ≤ s) (ψ : SmoothInput L) :
    ∃ p, realPowerInclusion hL hs p = testState ψ := by
  let m := ⌊s⌋₊
  let v := testKdV^[m] ψ
  have H := compact_complex_iterate hL m ψ
  by_cases e : s = (⌊s⌋₊:ℝ)
  · refine ⟨⟨(testState ψ,testState v),?_⟩,rfl⟩
    change (embedReal L (testState ψ),embedReal L (testState v)) ∈ closure (positivePowerCore hL s)
    apply subset_closure
    rw [positivePowerCore,ite_eq_left e]
    exact H
  · let α := s-(m:ℝ)
    let f := embedReal L (testState (testKdV v))
    have ha : α ∈ Ioo 0 1 := ⟨sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hs) (Ne.symm e)),
      by dsimp [α,m]; linarith [Nat.lt_floor_add_one s]⟩
    have g : ComplexOperatorGraph L (embedReal L (testState v)) f := by
      obtain ⟨q,hq,k⟩ := compact_complex_iterate hL 1 v
      exact (show q=f from k) ▸ hq
    have i := positive_fraction_integrable hL ha g
    let z := positiveFraction hL α f
    have hi : imPart L z = 0 := by
      change imPart L (_ • ∫ t in Ioi 0, axisIntegrand hL α f t) = 0
      rw [map_smul,←(imPart L).integral_comp_comm i]
      suffices key : (∫ t in Ioi 0, imPart L (axisIntegrand hL α f t)) = 0 by rw [key,smul_zero]
      apply integral_eq_zero_of_ae
      filter_upwards with t
      simp only [axisIntegrand,map_smul,complexPositiveResolvent,(complexify_parts ..).2,f,im_embed,map_zero,smul_zero,Pi.zero_apply]
    have er : embedReal L (rePart L z) = z := complex_ext (re_embed _) ((im_embed _).trans hi.symm)
    refine ⟨⟨(testState ψ,rePart L z),?_⟩,rfl⟩
    change (embedReal L (testState ψ),embedReal L (rePart L z)) ∈ closure (positivePowerCore hL s)
    apply subset_closure
    rw [positivePowerCore,ite_eq_right e]
    exact ⟨_,f,H,g,i,er⟩

end KdVFull.Endpoints
