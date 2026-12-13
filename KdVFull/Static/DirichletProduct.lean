module
public import KdVFull.Static.DirichletFlux

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

def orderedProductSlope {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L) : OnSegment L ℝ :=
  orderedSlopeProfile hL a j * orderedValueProfile hL b j +
  orderedValueProfile hL a j * orderedSlopeProfile hL b j

def orderedProductSecond {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L) : IntervalL2 L :=
  potentialTimesState hL.le (orderedSecond hL b j) (orderedGradient hL a j) +
  potentialTimesState hL.le (orderedSecond hL a j) (orderedGradient hL b j) +
  (2:ℝ) • profileToLp hL.le (orderedSlopeProfile hL a j * orderedSlopeProfile hL b j)

theorem orderedProductSecond_continuous {L : ℝ} (hL : 0<L) (j : ℕ) :
    Continuous (fun x : IntervalL2 L × IntervalL2 L => orderedProductSecond hL j x.1 x.2) := by
  have H := orderedJetContinuous hL j
  have d := continuous_subtype_val.comp H.snd.fst
  have q := H.snd.snd
  have s := (orderedProfilesContinuous hL j).snd
  exact ((((spatialProductCLM hL.le).continuous.comp (d.comp continuous_fst)).clm_apply
    (q.comp continuous_snd)).add (((spatialProductCLM hL.le).continuous.comp
    (d.comp continuous_snd)).clm_apply (q.comp continuous_fst))).add
    (((profileToLp hL.le).continuous.comp ((s.comp continuous_fst).mul (s.comp continuous_snd))).const_smul (2:ℝ))

theorem orderedProductSlope_continuous {L : ℝ} (hL : 0<L) (j : ℕ) :
    Continuous (fun x : IntervalL2 L × IntervalL2 L => orderedProductSlope hL j x.1 x.2) := by
  have H := orderedProfilesContinuous hL j
  exact ((H.snd.comp continuous_fst).mul (H.fst.comp continuous_snd)).add
    ((H.fst.comp continuous_fst).mul (H.snd.comp continuous_snd))

theorem orderedProductSlope_identified {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L)
    (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j))
    (Q : DirichletEigenProfile b (orderedState hL b j) (orderedValue hL b j))
    (x : Icc (0:ℝ) L) : orderedProductSlope hL j a b x =
      P.slope x*Q.value x+P.value x*Q.slope x := by
  obtain ⟨v,s⟩ := orderedProfiles_identified hL a j P x
  obtain ⟨w,r⟩ := orderedProfiles_identified hL b j Q x
  simp only [orderedProductSlope,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    s,v,r,w,(P.derivative x).deriv,(Q.derivative x).deriv]

theorem orderedProductSecond_ae {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L)
    (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j))
    (Q : DirichletEigenProfile b (orderedState hL b j) (orderedValue hL b j)) :
    ∀ᵐ x ∂intervalMeasure L, HasDerivAt (fun z => P.slope z*Q.value z+P.value z*Q.slope z)
      (orderedProductSecond hL j a b x) x := by
  let A := potentialTimesState hL.le (orderedSecond hL b j) (orderedGradient hL a j)
  let B := potentialTimesState hL.le (orderedSecond hL a j) (orderedGradient hL b j)
  let C := profileToLp hL.le (orderedSlopeProfile hL a j * orderedSlopeProfile hL b j)
  have eA := potentialTimesState_ae hL.le (orderedSecond hL b j) (orderedGradient hL a j)
  have eB := potentialTimesState_ae hL.le (orderedSecond hL a j) (orderedGradient hL b j)
  rw [(orderedGradient_spec hL a j).1] at eA
  rw [(orderedGradient_spec hL b j).1] at eB
  filter_upwards [Lp.coeFn_add (A+B) ((2:ℝ) • C),Lp.coeFn_add A B,Lp.coeFn_smul (2:ℝ) C,
    eA,eB,profileToLp_ae hL.le (orderedSlopeProfile hL a j * orderedSlopeProfile hL b j),
    orderedSecond_ae hL a j,orderedSecond_ae hL b j,P.represents,Q.represents,P.equation,Q.equation,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hABC hAB hC ha hb hc hq hr hp hu hd hf hx
  let X : Icc (0:ℝ) L := ⟨x,Ioo_subset_Icc_self hx⟩
  have ds := (orderedProfiles_identified hL a j P X).2.trans (P.derivative x).deriv
  have es := (orderedProfiles_identified hL b j Q X).2.trans (Q.derivative x).deriv
  have hcx : C x = P.slope x * Q.slope x := by
    rw [show C x = _ from hc]
    change (orderedSlopeProfile hL a j * orderedSlopeProfile hL b j) (projIcc 0 L hL.le x) = _
    rw [show projIcc 0 L hL.le x = X from projIcc_of_mem hL.le X.property]
    exact congrArg₂ (· * ·) ds es
  apply ((hd.mul (Q.derivative x)).add ((P.derivative x).mul hf)).congr_deriv
  change _ = (A+B+(2:ℝ) • C : IntervalL2 L) x
  simp only [hABC,hAB,hC,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _ = A x + B x + 2*C x
  rw [show A x = _ from ha,show B x = _ from hb,hq,hr,hp,hu,hcx]
  ring

/-- Recover a continuous primitive from its almost everywhere L² derivative on
the interval, including the value of the right trace. -/
theorem ac_zero_primitive {L : ℝ} (hL : 0<L) {f : ℝ → ℝ} (q : IntervalL2 L)
    (hf : AbsolutelyContinuousOnInterval f 0 L) (hf0 : f 0 = 0)
    (hd : deriv f =ᵐ[intervalMeasure L] ⇑q) :
    (∀ x : Icc (0:ℝ) L, primitiveProfileCLM hL.le q x = f x) ∧
    ⇑(primitiveCLM hL.le q) =ᵐ[intervalMeasure L] f ∧ rightTraceCLM hL.le q = f L := by
  have hp (x : Icc (0:ℝ) L) : primitiveProfileCLM hL.le q x = f x := by
    have hs : uIcc 0 x.val ⊆ uIcc 0 L := by
      rw [uIcc_of_le x.property.1,uIcc_of_le hL.le]
      exact Icc_subset_Icc_right x.property.2
    have hi := (hf.mono hs).integral_deriv_eq_sub
    rw [hf0,sub_zero] at hi
    have he : (∫ t in 0..x.val,q t) = ∫ t in 0..x.val,deriv f t := by
      simp only [intervalIntegral.integral_of_le x.property.1,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.property.2) hd.symm)
    change integralAt x q = _
    rw [integralAt_eq,he,hi]
  refine ⟨hp,?_,hp ⟨L,hL.le,le_rfl⟩⟩
  filter_upwards [profileToLp_ae hL.le (primitiveProfileCLM hL.le q),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x he hx
  change primitiveCLM hL.le q x = _ at he
  rw [he]
  change primitiveProfileCLM hL.le q (projIcc 0 L hL.le x) = _
  rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)]
  exact hp _

/-- Mixed products have both zero traces. Their first and zeroth primitives
represent the literal first derivative and the pointwise product. -/
theorem orderedProduct_primitives {L : ℝ} (hL : 0<L) (j : ℕ) (a b : IntervalL2 L)
    (P : DirichletEigenProfile a (orderedState hL a j) (orderedValue hL a j))
    (Q : DirichletEigenProfile b (orderedState hL b j) (orderedValue hL b j)) :
    let q := orderedProductSecond hL j a b
    primitiveProfileCLM hL.le q = orderedProductSlope hL j a b ∧
    ⇑(primitiveCLM hL.le q) =ᵐ[intervalMeasure L] (fun x => P.slope x*Q.value x+P.value x*Q.slope x) ∧
    ⇑(primitiveCLM hL.le (primitiveCLM hL.le q)) =ᵐ[intervalMeasure L] (fun x => P.value x*Q.value x) ∧
    rightTraceCLM hL.le q = 0 ∧ rightTraceCLM hL.le (primitiveCLM hL.le q) = 0 := by
  let q := orderedProductSecond hL j a b
  let D := fun x => P.slope x*Q.value x+P.value x*Q.slope x
  have hD : AbsolutelyContinuousOnInterval D 0 L :=
    (P.slopeAC.fun_mul Q.valueAC).add (P.valueAC.fun_mul Q.slopeAC)
  have hd : deriv D =ᵐ[intervalMeasure L] ⇑q :=
    (orderedProductSecond_ae hL j a b P Q).mono (fun _ h => h.deriv)
  obtain ⟨hp,he,ht⟩ := ac_zero_primitive hL q hD (by simp [D,P.left,Q.left]) hd
  have dv : deriv (fun x => P.value x*Q.value x) =ᵐ[intervalMeasure L] ⇑(primitiveCLM hL.le q) :=
    he.symm.mono (fun x hx => by rw [←hx]; exact ((P.derivative x).mul (Q.derivative x)).deriv)
  obtain ⟨_,hv,hs⟩ := ac_zero_primitive hL (primitiveCLM hL.le q) (P.valueAC.fun_mul Q.valueAC)
    (by simp [P.left]) dv
  exact ⟨ContinuousMap.ext (fun x => (hp x).trans (orderedProductSlope_identified hL j a b P Q x).symm),
    he,hv,ht.trans (by simp [D,P.right,Q.right]),hs.trans (by simp [P.right])⟩

end KdVFull.Static
