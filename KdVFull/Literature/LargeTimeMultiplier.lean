module
public import KdVFull.Rotating.PhysicalRate

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdVFull.Rotating
namespace KdVFull.Literature.LargeTime

variable {L t : ℝ}

def squareFlux (a u : Slice L t) (x : ℝ) :=
  a.v t x*((u.x x)^2-(u.v t x)^2-2*u.v t x*u.xx x) +
    2*a.x x*u.v t x*u.x x-a.xx x*(u.v t x)^2

/-- Green's identity for the square of a smooth linear KdV profile, with
both endpoint traces kept. The multiplier may depend on time and space. -/
theorem square_test (a u : Slice L t) :
    HasDerivAt (fun s => ∫ x in 0..L, a.v s x * (u.v s x)^2)
      ((∫ x in 0..L, a.airy x*(u.v t x)^2 - 3*a.x x*(u.x x)^2
        + 2*a.v t x*u.v t x*u.airy x) + (squareFlux a u L-squareFlux a u 0)) t := by
  let S := fun x => 2*u.v t x*u.airy x
  let F := fun x => 3*(u.x x)^2
  have d := a.test_rate (u.prod u) (S := S) (F := F)
    ((continuousOn_const.mul (u.cv t).continuousOn).mul u.cairy) (by
      intro x hx
      convert (((u.space x hx).2.1.fun_pow 2).const_mul 3) using 1
      unfold S Slice.airy Slice.prod
      ring)
  have flux (x : ℝ) : a.flux (u.prod u) F x = squareFlux a u x := by
    unfold Slice.flux Slice.prod KdV.Moment.greenFlux F squareFlux
    ring
  have r : a.testRate (u.prod u) S F =
      (∫ x in 0..L, a.airy x*(u.v t x)^2 - 3*a.x x*(u.x x)^2
        + 2*a.v t x*u.v t x*u.airy x) + (squareFlux a u L-squareFlux a u 0) := by
    unfold Slice.testRate
    rw [flux,flux]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [S,F,Slice.prod]
    ring
  rw [r] at d
  simpa only [Slice.prod,pow_two] using d

def secondMoment (θ K W v h P : Slice L t) (s : ℝ) :=
  (∫ x in 0..L, θ.v s x*(v.v s x)^2) + (∫ x in 0..L, K.v s x*(h.v s x)^2) +
    2*(∫ x in 0..L, W.v s x*(P.v s x)^2)

/-- Exact quadratic moment for one frequency. v=hₓ and α=3vₓ, so the
first bulk term is precisely minus one third of the second-order control moment. -/
theorem second_moment_derivative (θ K W v h P : Slice L t) (κ kp : ℝ) (w w₁ w₃ : ℝ → ℝ)
    (eqn : ∀ x ∈ uIcc 0 L, θ.airy x=0 ∧ v.airy x=0 ∧ h.airy x=0 ∧ P.airy x=h.v t L ∧
      P.x x=h.v t x ∧ K.airy x=kp ∧ K.x x=0 ∧ W.airy x=kp*w x+κ*(w₁ x+w₃ x) ∧
      W.x x=κ*w₁ x ∧ W.v t x=κ*w x)
    (bd : ∀ e, e=0 ∨ e=L → θ.v t e=0 ∧ θ.x e=0 ∧ h.xx e=0 ∧
      h.x e=v.v t e ∧ K.v t e=κ ∧ K.x e=0 ∧ K.xx e=0)
    (w₀ : W.v t 0=0 ∧ W.x 0=0 ∧ W.xx 0=0)
    (wL : W.v t L=κ ∧ P.v t L=0 ∧ P.x L=h.v t L) :
    HasDerivAt (secondMoment θ K W v h P)
      ((∫ x in 0..L, -(θ.x x*(3*v.x x)^2/3)) + (∫ x in 0..L, kp*(h.v t x)^2) +
       2*(∫ x in 0..L, (kp*w x+κ*(w₁ x+w₃ x))*(P.v t x)^2 -
         3*(κ*w₁ x)*(h.v t x)^2+2*(κ*w x)*P.v t x*h.v t L) +
       ((κ-θ.xx L)*(v.v t L)^2-(κ-θ.xx 0)*(v.v t 0)^2) +
       κ*((h.v t L)^2+(h.v t 0)^2)) t := by
  let bulk (a u : Slice L t) := ∫ x in 0..L, a.airy x*(u.v t x)^2 -
    3*a.x x*(u.x x)^2+2*a.v t x*u.v t x*u.airy x
  have d := ((square_test θ v).add (square_test K h)).add ((square_test W P).const_mul 2)
  have bθ : bulk θ v = ∫ x in 0..L, -(θ.x x*(3*v.x x)^2/3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [(eqn x hx).1,(eqn x hx).2.1]
    ring
  have bK : bulk K h = ∫ x in 0..L, kp*(h.v t x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    obtain ⟨_,_,eh,_,_,ek,dk,_⟩ := eqn x hx
    rw [eh,ek,dk]
    ring
  have bW : bulk W P = ∫ x in 0..L, (kp*w x+κ*(w₁ x+w₃ x))*(P.v t x)^2 -
      3*(κ*w₁ x)*(h.v t x)^2+2*(κ*w x)*P.v t x*h.v t L := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    obtain ⟨_,_,_,eP,dP,_,_,eW,dW,vW⟩ := eqn x hx
    rw [eP,dP,eW,dW,vW]
  have flux (e : ℝ) (he : e=0 ∨ e=L) :
      squareFlux θ v e + squareFlux K h e=(κ-θ.xx e)*(v.v t e)^2-κ*(h.v t e)^2 := by
    obtain ⟨aa,bb,cc,dd,ee,ff,gg⟩ := bd e he
    simp only [squareFlux,aa,bb,cc,dd,ee,ff,gg]
    ring
  have fw₀ : squareFlux W P 0=0 := by simp [squareFlux,w₀.1,w₀.2.1,w₀.2.2]
  have fwL : squareFlux W P L=κ*(h.v t L)^2 := by simp [squareFlux,wL.1,wL.2.1,wL.2.2]
  change HasDerivAt _ (((bulk θ v+_)+(bulk K h+_))+2*(bulk W P+_)) t at d
  rw [bθ,bK,bW,fw₀,fwL] at d
  convert d using 1 <;> first | rfl | linarith only [flux L (Or.inr rfl),flux 0 (Or.inl rfl)]

end KdVFull.Literature.LargeTime
