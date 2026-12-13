module
public import KdVFull.Rotating.SliceArithmetic
public import KdVFull.Rotating.Terminal

@[expose] public section
open Set MeasureTheory
namespace KdVFull.Rotating

/-- Derivative of the explicit integral J(s). The inputs are the primitive and
reciprocal conservation laws for the individual fields. The product laws and
all four integrations by parts are performed here. N represents −Hₓ. -/
theorem moment_derivative {L t : ℝ} (H N K W h b P : Slice L t)
    (f : ℝ → ℝ → ℝ) (κ w : ℝ → ℝ) (q qx : ℝ → ℝ)
    (vals : ∀ s z, z ∈ uIcc 0 L →
      h.v s z = 1/(f s z)^2-1 ∧ b.v s z = (f s z-1/f s z)^2/2 ∧
      P.v s z = (∫ y in L..z, 1/(f s y)^2-1) ∧ K.v s z = κ s ∧ W.v s z = κ s*w z)
    (law : ∀ z ∈ uIcc 0 L, HasDerivAt q (qx z) z ∧
      h.airy z = qx z*(1+h.v t z)+q z*h.x z ∧
      b.airy z = qx z*(1+b.v t z)+q z*b.x z ∧
      P.airy z = h.v t L+q z*(1+h.v t z) ∧ P.x z = h.v t z ∧ P.xx z = h.x z) :
    HasDerivAt (fun s => terminalMoment L (κ s) (H.v s) (fun x => -N.v s x) w (f s))
      (H.testRate (h.sub b) 0 (fun z => q z*(h.v t z-b.v t z)) +
       N.testRate (P.prod b) (fun z => -q z*(h.v t z-b.v t z)+h.v t L*b.v t z)
         (fun z => P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z) +
       K.testRate b 0 (fun z => q z*(1+b.v t z)) +
       W.testRate (P.prod P) (fun z => 2*P.v t z*(h.v t L+q z*(1+h.v t z)))
         (fun z => 3*(h.v t z)^2)) t := by
  have cq : ContinuousOn q (uIcc 0 L) := fun z hz => (law z hz).1.continuousAt.continuousWithinAt
  have ch := (h.cv t).continuousOn (s := uIcc 0 L)
  have cb := (b.cv t).continuousOn (s := uIcc 0 L)
  have cp := (P.cv t).continuousOn (s := uIcc 0 L)
  have d₁ := H.test_rate (h.sub b) (F := fun z => q z*(h.v t z-b.v t z))
    (S := 0) continuousOn_const (by
      intro z hz
      obtain ⟨dq,kh,kb,_,_,_⟩ := law z hz
      convert dq.mul (((h.space z hz).1).sub (b.space z hz).1) using 1
      simp only [Slice.airy,Slice.sub,Pi.zero_apply,sub_zero,Pi.sub_apply]
      unfold Slice.airy at kh kb
      linear_combination kh-kb)
  have d₂ := N.test_rate (P.prod b) (F := fun z => P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z)
    (S := fun z => -q z*(h.v t z-b.v t z)+h.v t L*b.v t z)
    ((cq.neg.mul (ch.sub cb)).add (continuousOn_const.mul cb)) (by
      intro z hz
      obtain ⟨dq,_,kb,kp,p₁,p₂⟩ := law z hz
      have d := ((((P.space z hz).1.mul dq).mul ((b.space z hz).1.const_add 1)).add
        (((h.space z hz).1.const_mul 3).mul (b.space z hz).2.1))
      convert d using 1
      simp only [Slice.airy,Slice.prod,Pi.mul_apply]
      unfold Slice.airy at kb kp
      rw [p₁,p₂]
      rw [p₁] at kp
      linear_combination P.v t z*kb + b.v t z*kp)
  have d₃ := K.test_rate b (F := fun z => q z*(1+b.v t z)) (S := 0) continuousOn_const (by
    intro z hz
    obtain ⟨dq,_,kb,_,_,_⟩ := law z hz
    convert dq.mul ((b.space z hz).1.const_add 1) using 1
    simpa using kb)
  have d₄ := W.test_rate (P.prod P) (F := fun z => 3*(h.v t z)^2)
    (S := fun z => 2*P.v t z*(h.v t L+q z*(1+h.v t z)))
    ((continuousOn_const.mul cp).mul (continuousOn_const.add (cq.mul (continuousOn_const.add ch))))
    (by
      intro z hz
      obtain ⟨_,_,_,kp,p₁,p₂⟩ := law z hz
      convert (((h.space z hz).1.fun_pow 2).const_mul 3) using 1
      simp [Slice.airy,Slice.prod,p₁,p₂]
      unfold Slice.airy at kp
      rw [p₁] at kp
      linear_combination 2*P.v t z*kp)
  convert ((d₁.add d₂).add d₃).add d₄ using 1
  funext s
  let v₁ := fun z => H.v s z*(h.sub b).v s z
  let v₂ := fun z => N.v s z*(P.prod b).v s z
  let v₃ := fun z => K.v s z*b.v s z
  let v₄ := fun z => W.v s z*(P.prod P).v s z
  have i₁ : IntervalIntegrable v₁ volume 0 L := ((H.cv s).mul ((h.sub b).cv s)).intervalIntegrable ..
  have i₂ : IntervalIntegrable v₂ volume 0 L := ((N.cv s).mul ((P.prod b).cv s)).intervalIntegrable ..
  have i₃ : IntervalIntegrable v₃ volume 0 L := ((K.cv s).mul (b.cv s)).intervalIntegrable ..
  have i₄ : IntervalIntegrable v₄ volume 0 L := ((W.cv s).mul ((P.prod P).cv s)).intervalIntegrable ..
  change _ = ((∫ z in 0..L, v₁ z)+(∫ z in 0..L, v₂ z)+(∫ z in 0..L, v₃ z))+(∫ z in 0..L, v₄ z)
  rw [← intervalIntegral.integral_add i₁ i₂,← intervalIntegral.integral_add (i₁.add i₂) i₃,
    ← intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄]
  apply intervalIntegral.integral_congr
  intro z hz
  obtain ⟨hh,hb,hP,hK,hW⟩ := vals s z hz
  dsimp [v₁,v₂,v₃,v₄,Slice.prod,Slice.sub]
  rw [hh,hb,hP,hK,hW]
  ring

end KdVFull.Rotating
