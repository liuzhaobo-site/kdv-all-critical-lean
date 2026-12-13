module
public import KdVFull.Rotating.Balance
public import KdVFull.Rotating.Densities

@[expose] public section
open Set MeasureTheory
namespace KdVFull.Rotating.Slice
variable {L t : ℝ}

theorem cv (u : Slice L t) (s : ℝ) : Continuous (u.v s) :=
  u.cont.comp (continuous_const.prodMk continuous_id)
theorem cx (u : Slice L t) : ContinuousOn u.x (uIcc 0 L) :=
  fun z hz => (u.space z hz).2.1.continuousAt.continuousWithinAt
theorem cxx (u : Slice L t) : ContinuousOn u.xx (uIcc 0 L) :=
  fun z hz => (u.space z hz).2.2.continuousAt.continuousWithinAt
theorem cairy (u : Slice L t) : ContinuousOn u.airy (uIcc 0 L) :=
  ((u.contDt.comp (continuous_const.prodMk continuous_id)).continuousOn.add u.cx).add u.contXXX

def asJet (u : Slice L t) (z : ℝ) : AiryJet := ⟨u.v t z,u.dt t z,u.x z,u.xx z,u.xxx z⟩

theorem represents (u : Slice L t) {z : ℝ} (hz : z ∈ uIcc 0 L) :
    (u.asJet z).Represents u.v (fun _ => u.x) (fun _ => u.xx) t z :=
  ⟨rfl,u.time z hz t,(u.space z hz).1,(u.space z hz).2.1,(u.space z hz).2.2,rfl,rfl⟩

def prod (a u : Slice L t) : Slice L t where
  v s z := a.v s z * u.v s z
  dt s z := a.dt s z*u.v s z+a.v s z*u.dt s z
  x z := a.x z*u.v t z+a.v t z*u.x z
  xx z := a.xx z*u.v t z+2*a.x z*u.x z+a.v t z*u.xx z
  xxx z := a.xxx z*u.v t z+3*a.xx z*u.x z+3*a.x z*u.xx z+a.v t z*u.xxx z
  cont := a.cont.mul u.cont
  contDt := (a.contDt.mul u.cont).add (a.cont.mul u.contDt)
  time z hz s := (a.time z hz s).mul (u.time z hz s)
  space z hz := by
    have H := (a.represents hz).prod (u.represents hz)
    exact ⟨H.dx₁,H.dx₂,H.dx₃⟩
  contXXX := (((a.contXXX.mul (u.cv t).continuousOn).add
    ((continuousOn_const.mul a.cxx).mul u.cx)).add
    ((continuousOn_const.mul a.cx).mul u.cxx)).add ((a.cv t).continuousOn.mul u.contXXX)

def sub (a u : Slice L t) : Slice L t where
  v s z := a.v s z-u.v s z
  dt s z := a.dt s z-u.dt s z
  x z := a.x z-u.x z
  xx z := a.xx z-u.xx z
  xxx z := a.xxx z-u.xxx z
  cont := a.cont.sub u.cont
  contDt := a.contDt.sub u.contDt
  time z hz s := (a.time z hz s).sub (u.time z hz s)
  space z hz := ⟨((a.space z hz).1).sub (u.space z hz).1,
    ((a.space z hz).2.1).sub (u.space z hz).2.1,((a.space z hz).2.2).sub (u.space z hz).2.2⟩
  contXXX := a.contXXX.sub u.contXXX

noncomputable def testRate (a u : Slice L t) (S F : ℝ → ℝ) :=
  (∫ z in 0..L, a.v t z*S z-a.x z*F z+a.airy z*u.v t z) + (a.flux u F L - a.flux u F 0)

theorem test_rate (a u : Slice L t) {S F : ℝ → ℝ} (cs : ContinuousOn S (uIcc 0 L))
    (h : ∀ z ∈ uIcc 0 L, HasDerivAt F (u.airy z-S z) z) :
    HasDerivAt (fun s => ∫ z in 0..L, a.v s z*u.v s z) (a.testRate u S F) t := by
  have cf : ContinuousOn F (uIcc 0 L) := fun z hz => (h z hz).continuousAt.continuousWithinAt
  apply weighted_test a u S F (fun z => u.airy z-S z) h (fun _ _ => by ring)
  · exact ((((a.cv t).continuousOn.mul cs).sub (a.cx.mul cf)).add
      (a.cairy.mul (u.cv t).continuousOn)).intervalIntegrable
  · exact (((a.cx.mul cf).add ((a.cv t).continuousOn.mul (u.cairy.sub cs))).sub
      (((a.cx.add a.contXXX).mul (u.cv t).continuousOn).add
      ((a.cv t).continuousOn.mul (u.cx.add u.contXXX)))).intervalIntegrable

end KdVFull.Rotating.Slice
