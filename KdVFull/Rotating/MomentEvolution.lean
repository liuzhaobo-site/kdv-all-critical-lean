module
public import KdVFull.Rotating.MomentDerivative

@[expose] public section
open Set MeasureTheory
namespace KdVFull.Rotating
noncomputable section
variable {L t : ℝ}

private def bulk (a u : Slice L t) (S F : ℝ → ℝ) (z : ℝ) :=
  a.v t z*S z-a.x z*F z+a.airy z*u.v t z

private theorem bulkInt (a u : Slice L t) {S F : ℝ → ℝ} (cs : ContinuousOn S (uIcc 0 L))
    (cf : ContinuousOn F (uIcc 0 L)) : IntervalIntegrable (bulk a u S F) volume 0 L :=
  ((((a.cv t).continuousOn.mul cs).sub (a.cx.mul cf)).add
    (a.cairy.mul (u.cv t).continuousOn)).intervalIntegrable

/-- The first three Green fluxes and the remaining weighted P² flux at an
endpoint. Slope is fₓ; the input flux identities are those of the two densities. -/
private theorem trace_point (H N K W h b P : Slice L t) (q : ℝ → ℝ) (e κ slope : ℝ)
    (hH : H.x e = 0 ∧ H.xx e = -H.v t e)
    (hN : N.v t e = 0 ∧ N.x e = -H.xx e)
    (hK : K.v t e = κ ∧ K.x e = 0 ∧ K.xx e = 0)
    (hP : P.x e = h.v t e) (trh : q e*(1+h.v t e)-h.xx e = 0)
    (trb : q e*(1+b.v t e)-b.xx e = 2*slope^2) :
    H.flux (h.sub b) (fun z => q z*(h.v t z-b.v t z)) e +
    N.flux (P.prod b) (fun z => P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z) e +
    K.flux b (fun z => q z*(1+b.v t z)) e +
    W.flux (P.prod P) (fun z => 3*(h.v t z)^2) e =
      2*(κ-H.v t e)*slope^2 -κ*b.v t e -
      N.xx e*P.v t e*b.v t e-H.xx e*(h.v t e*b.v t e+P.v t e*b.x e) +
      W.flux (P.prod P) (fun z => 3*(h.v t z)^2) e := by
  obtain ⟨hx,hxx⟩ := hH
  obtain ⟨hn,hnx⟩ := hN
  obtain ⟨hk,hkx,hkxx⟩ := hK
  simp only [Slice.flux,KdV.Moment.greenFlux,Slice.sub,Slice.prod,hx,hxx,hn,hnx,hk,hkx,hkxx,hP]
  linear_combination H.v t e*trh + (κ-H.v t e)*trb

/-- Explicit bulk density of the four tests, before integration; only the
third derivative and traces of the real weight are needed. -/
def momentBulk (H N h b P : Slice L t) (q w wx wxxx : ℝ → ℝ) (κ κ' z : ℝ) :=
  κ'*(b.v t z+w z*(P.v t z)^2) +
  H.xx z*(P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z) +
  N.v t z*h.v t L*b.v t z +
  κ*((wx z+wxxx z)*(P.v t z)^2 - 3*wx z*(h.v t z)^2 +
    2*w z*P.v t z*(h.v t L+q z*(1+h.v t z)))

def momentTrace (H N h b P : Slice L t) (fx : ℝ → ℝ) (κ e : ℝ) :=
  2*(κ-H.v t e)*(fx e)^2-κ*b.v t e -
  N.xx e*P.v t e*b.v t e - H.xx e*(h.v t e*b.v t e+P.v t e*b.x e)

/-- Reduces the derivative proved in moment_derivative to one actual bulk
integral plus the two endpoint traces and the additional positive right square. -/
theorem reduce_moment_rate (H N K W h b P : Slice L t) (q w wx wxxx fx : ℝ → ℝ) (κ κ' : ℝ)
    (cq : ContinuousOn q (uIcc 0 L))
    (hw : ∀ z ∈ uIcc 0 L, H.airy z = 0 ∧ N.airy z = 0 ∧ H.x z = -N.v t z ∧
      N.x z = -H.xx z ∧ K.x z = 0 ∧ K.airy z = κ' ∧ W.v t z = κ*w z ∧
      W.x z = κ*wx z ∧ W.airy z = κ'*w z+κ*(wx z+wxxx z))
    (he : ∀ e, e = 0 ∨ e = L → H.x e = 0 ∧ H.xx e = -H.v t e ∧
      N.v t e = 0 ∧ N.x e = -H.xx e ∧ K.v t e = κ ∧ K.x e = 0 ∧ K.xx e = 0 ∧
      P.x e = h.v t e ∧ q e*(1+h.v t e)-h.xx e = 0 ∧
      q e*(1+b.v t e)-b.xx e = 2*(fx e)^2)
    (hleft : W.v t 0 = 0 ∧ W.x 0 = 0 ∧ W.xx 0 = 0)
    (hright : W.v t L = κ ∧ P.v t L = 0) :
    H.testRate (h.sub b) 0 (fun z => q z*(h.v t z-b.v t z)) +
    N.testRate (P.prod b) (fun z => -q z*(h.v t z-b.v t z)+h.v t L*b.v t z)
      (fun z => P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z) +
    K.testRate b 0 (fun z => q z*(1+b.v t z)) +
    W.testRate (P.prod P) (fun z => 2*P.v t z*(h.v t L+q z*(1+h.v t z)))
      (fun z => 3*(h.v t z)^2) =
    (∫ z in 0..L, momentBulk H N h b P q w wx wxxx κ κ' z) +
      (momentTrace H N h b P fx κ L - momentTrace H N h b P fx κ 0) + κ*(h.v t L)^2 := by
  let F₁ := fun z => q z*(h.v t z-b.v t z)
  let F₂ := fun z => P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z
  let S₂ := fun z => -q z*(h.v t z-b.v t z)+h.v t L*b.v t z
  let F₃ := fun z => q z*(1+b.v t z)
  let F₄ := fun z => 3*(h.v t z)^2
  let S₄ := fun z => 2*P.v t z*(h.v t L+q z*(1+h.v t z))
  let B₁ := bulk H (h.sub b) 0 F₁
  let B₂ := bulk N (P.prod b) S₂ F₂
  let B₃ := bulk K b 0 F₃
  let B₄ := bulk W (P.prod P) S₄ F₄
  have ch := (h.cv t).continuousOn (s := uIcc 0 L)
  have cb := (b.cv t).continuousOn (s := uIcc 0 L)
  have cp := (P.cv t).continuousOn (s := uIcc 0 L)
  have i₁ : IntervalIntegrable B₁ volume 0 L := bulkInt H (h.sub b) continuousOn_const (cq.mul (ch.sub cb))
  have i₂ : IntervalIntegrable B₂ volume 0 L := bulkInt N (P.prod b)
    ((cq.neg.mul (ch.sub cb)).add (continuousOn_const.mul cb))
    (((cp.mul cq).mul (continuousOn_const.add cb)).add ((continuousOn_const.mul ch).mul b.cx))
  have i₃ : IntervalIntegrable B₃ volume 0 L := bulkInt K b continuousOn_const (cq.mul (continuousOn_const.add cb))
  have i₄ : IntervalIntegrable B₄ volume 0 L := bulkInt W (P.prod P)
    ((continuousOn_const.mul cp).mul (continuousOn_const.add (cq.mul (continuousOn_const.add ch))))
    (continuousOn_const.mul (ch.pow 2))
  have ib : (∫ z in 0..L, B₁ z)+(∫ z in 0..L, B₂ z)+(∫ z in 0..L, B₃ z)+(∫ z in 0..L, B₄ z) =
      ∫ z in 0..L, momentBulk H N h b P q w wx wxxx κ κ' z := by
    rw [← intervalIntegral.integral_add i₁ i₂,← intervalIntegral.integral_add (i₁.add i₂) i₃,
      ← intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄]
    apply intervalIntegral.integral_congr
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hw z hz
    dsimp [B₁,B₂,B₃,B₄,bulk,F₁,F₂,F₃,F₄,S₂,S₄,momentBulk,Slice.prod,Slice.sub]
    rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
    ring
  let Z := fun e => H.flux (h.sub b) F₁ e + N.flux (P.prod b) F₂ e +
    K.flux b F₃ e + W.flux (P.prod P) F₄ e
  have zb (e) (hE : e=0 ∨ e=L) : Z e = momentTrace H N h b P fx κ e+W.flux (P.prod P) F₄ e := by
    obtain ⟨a,a₂,b₁,b₂,k₀,k₁,k₂,p,th,tb⟩ := he e hE
    exact trace_point H N K W h b P q e κ (fx e) ⟨a,a₂⟩ ⟨b₁,b₂⟩ ⟨k₀,k₁,k₂⟩ p th tb
  have e₀ : W.flux (P.prod P) F₄ 0 = 0 := by
    simp [Slice.flux,KdV.Moment.greenFlux,hleft.1,hleft.2.1,hleft.2.2]
  have eL : W.flux (P.prod P) F₄ L = κ*(h.v t L)^2 := by
    obtain ⟨_,_,_,_,_,_,_,p,_,_⟩ := he L (.inr rfl)
    simp [Slice.flux,KdV.Moment.greenFlux,Slice.prod,hright.1,hright.2,p,F₄]
    ring
  have zl := zb 0 (.inl rfl)
  have zr := zb L (.inr rfl)
  rw [e₀,add_zero] at zl
  rw [eL] at zr
  change ((∫ z in 0..L, B₁ z)+_)+((∫ z in 0..L, B₂ z)+_)+
    ((∫ z in 0..L, B₃ z)+_)+((∫ z in 0..L, B₄ z)+_) = _
  dsimp only [Z] at zr zl
  linarith only [ib,zl,zr]

end
end KdVFull.Rotating
