module
public import KdVFull.Literature.LargeTimeExpansion

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
open KdV
namespace KdVFull.Literature.LargeTime

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- At the quotient scale of order two, correct the entire endpoint by a single
Banach contraction. The hypotheses are identities of a second-order cascade
and of its linear variation at a returning reference control. -/
theorem normalized_correction (E : Y →L[ℝ] X) (B : Y →L[ℝ] Y →L[ℝ] Y)
    (a b₀ : Y) (A J : X →L[ℝ] Y)
    (base : E (b₀+B a a)=0)
    (right : ∀ s, E (J s+B a (A s)+B (A s) a)=s) :
    ∃ δ > (0:ℝ), ∀ (r : ℝ) (b : Y) (h : X),
      |r|<δ → ‖b‖<δ → ‖h‖<δ →
      ∃ (s : X) (z : Y), ‖s‖≤1+‖E‖ ∧ E z=h ∧
        z=b+b₀+J s+B (a+A s+r • z) (a+A s+r • z) := by
  let W := (ℝ × X) × (Y × Y)
  let p := ContinuousLinearMap.fst ℝ (ℝ × X) (Y × Y)
  let q := ContinuousLinearMap.snd ℝ (ℝ × X) (Y × Y)
  let r₁ := (ContinuousLinearMap.fst ℝ ℝ X).comp p
  let h₁ := (ContinuousLinearMap.snd ℝ ℝ X).comp p
  let z₁ := (ContinuousLinearMap.fst ℝ Y Y).comp q
  let d₁ := (ContinuousLinearMap.snd ℝ Y Y).comp q
  let s₁ := h₁-E.comp z₁
  let z₀ := b₀+B a a
  let g := J+(B a).comp A+(B.flip a).comp A
  let v₁ := g.comp s₁+z₁
  let e₁ := A.comp s₁+r₁.smulRight z₀+d₁
  let C := B a+B.flip a
  let S : ℝ →L[ℝ] Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℝ
  let K := B.bilinearComp e₁ e₁+S.bilinearComp r₁ (C.comp v₁)
  let M := S.bilinearComp r₁ v₁
  let i₁ := (ContinuousLinearMap.inr ℝ (ℝ × X) (Y × Y)).comp (ContinuousLinearMap.inl ℝ Y Y)
  let i₂ := (ContinuousLinearMap.inr ℝ (ℝ × X) (Y × Y)).comp (ContinuousLinearMap.inr ℝ Y Y)
  let D : W →L[ℝ] W →L[ℝ] W := (i₁.postcomp W).comp K + (i₂.postcomp W).comp M
  let R := min 1 (1/(4*(‖D‖+1)))
  have hR : 0<R := lt_min zero_lt_one (by positivity)
  have hR1 : R≤1 := min_le_left .. 
  have contraction : ‖D‖*R≤1/4 := by
    have h : R≤1/(4*(‖D‖+1)) := min_le_right .. 
    have k := (le_div_iff₀ (by positivity : 0<4*(‖D‖+1))).mp h
    nlinarith
  let δ := R/(2*(1+‖C z₀‖))
  have hδ : 0<δ := div_pos hR (by positivity)
  have scale : δ*(2*(1+‖C z₀‖))=R := div_mul_cancel₀ _ (by positivity)
  have hdR : δ≤R/2 := by nlinarith [mul_nonneg hδ.le (norm_nonneg (C z₀))]
  refine ⟨δ,hδ,?_⟩
  intro r b h hr hb hh
  let d : W := ((r,h),(b+r • C z₀,0))
  have hnorm : ‖b+r • C z₀‖ ≤ R/2 := by
    have hn := norm_add_le b (r • C z₀)
    rw [norm_smul,Real.norm_eq_abs] at hn
    nlinarith only [hn,hb,scale,mul_le_mul_of_nonneg_right hr.le (norm_nonneg (C z₀))]
  have hd : ‖d‖≤R/2 := by
    change max (max ‖r‖ ‖h‖) (max ‖b+r • C z₀‖ ‖(0:Y)‖)≤R/2
    simp only [norm_zero,Real.norm_eq_abs,max_le_iff]
    exact ⟨⟨hr.le.trans hdR,hh.le.trans hdR⟩,hnorm,by positivity⟩
  obtain ⟨w,hw,eq⟩ := exists_quadratic_solution D d hR.le hd contraction
  have er : r=r₁ w := by
    have k := congrArg (fun v : W => v.1.1) eq
    change r+(0+0)=r₁ w at k
    simpa using k
  have eh : h=h₁ w := by
    have k := congrArg (fun v : W => v.1.2) eq
    change h+(0+0)=h₁ w at k
    simpa using k
  have ez : b+r • C z₀ + (B (e₁ w) (e₁ w) + r₁ w • C (v₁ w)) = z₁ w := by
    have k := congrArg (fun v : W => v.2.1) eq
    change b+r • C z₀ + ((B (e₁ w) (e₁ w)+r₁ w • C (v₁ w))+0)=z₁ w at k
    simpa only [add_zero] using k
  have ed : r₁ w • v₁ w=d₁ w := by
    have k := congrArg (fun v : W => v.2.2) eq
    change 0+(0+r₁ w • v₁ w)=d₁ w at k
    simpa only [zero_add] using k
  let s := s₁ w
  let z := z₀+v₁ w
  have se : s=h-E (z₁ w) := by rw [eh]; rfl
  have ve : v₁ w=g s+z₁ w := rfl
  have ee : e₁ w=A s+r • z := by
    change A s+r₁ w • z₀+d₁ w=A s+r • (z₀+v₁ w)
    rw [← ed,← er,smul_add r z₀ (v₁ w)]
    abel
  have sn : ‖s‖≤1+‖E‖ := by
    have zz : ‖z₁ w‖≤R := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hw
    have he := E.le_opNorm (z₁ w)
    rw [se]
    nlinarith only [norm_sub_le h (E (z₁ w)),hh,hdR,hR1,he,
      mul_le_mul_of_nonneg_left (zz.trans hR1) (norm_nonneg E)]
  refine ⟨s,z,sn,?_,?_⟩
  · have gs : E (g s)=s := right s
    change E (z₀+v₁ w)=h
    rw [map_add E z₀ _,ve,map_add E (g s) _,show E z₀=0 from base,gs,se]
    abel
  · rw [← er,ee] at ez
    have ce : C z₀+C (v₁ w)=C z := (C.map_add ..).symm
    have zz : z₁ w = b+B (A s+r • z) (A s+r • z)+r • C z := by
      rw [← ce,smul_add r (C z₀) (C (v₁ w)),← ez]
      abel
    change z₀+v₁ w=_
    rw [ve,zz]
    change b₀+B a a+(J s+B a (A s)+B (A s) a+
      (b+B (A s+r • z) (A s+r • z)+r • (B a z+B z a)))=_
    rw [show a+A s+r • z=a+(A s+r • z) by abel]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_add]
    abel

end KdVFull.Literature.LargeTime
