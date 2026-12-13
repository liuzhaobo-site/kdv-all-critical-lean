module
public import KdVFull.Rotating.CylinderLaws
public import KdVFull.Rotating.WeightSlices
public import KdVFull.Rotating.MomentEvolution

@[expose] public section
noncomputable section
open Real Set KdV.Spectrum
namespace KdVFull.Rotating
variable {L T t : ℝ} {k l : ℕ}

def cubic (L x : ℝ) := (x/L)^3
def cubicDx (L x : ℝ) := 3*x^2/L^3
def cubicDxxx (L _x : ℝ) := 6/L^3

def physicalMoment (G : FrequencyData L k l) (d A T : ℝ)
    (f : ℝ → ℝ → ℝ) (s : ℝ) :=
  terminalMoment L (kappa G.p T s) (wave G d A 2 s) (wave G d A 3 s) (cubic L) (f s)

theorem terminalMoment_congr {κ : ℝ} {H Hx w f g : ℝ → ℝ}
    (hfg : ∀ z ∈ uIcc 0 L, f z = g z) :
    terminalMoment L κ H Hx w f = terminalMoment L κ H Hx w g := by
  apply intervalIntegral.integral_congr
  intro z hz
  have eq : (∫ x in L..z, 1/(f x)^2-1) = ∫ x in L..z, 1/(g x)^2-1 :=
    intervalIntegral.integral_congr (fun x hx => by rw [hfg x (uIcc_subset_uIcc right_mem_uIcc hz hx)])
  dsimp only
  rw [hfg z hz,eq]

namespace LaxSliceData
variable (D : LaxSliceData L T t) (G : FrequencyData L k l) (d A S : ℝ)

def rate :=
  let H : Slice L t := waveSlice G d A 2
  let N : Slice L t := waveSlice G d (-A) 3
  let κ := kappa G.p S t
  (∫ z in 0..L, momentBulk H N D.h D.b D.P D.q (cubic L) (cubicDx L) (cubicDxxx L)
    κ (cos (G.p*(t+S))) z) + (momentTrace H N D.h D.b D.P (D.field.dx t) κ L -
    momentTrace H N D.h D.b D.P (D.field.dx t) κ 0) + κ*(D.h.v t L)^2

/-- The physical rotating moment has this bulk-and-endpoint derivative on the
closed cylinder, including its one-sided time derivatives at zero and T. -/
theorem physical_derivative (hp : 0 < G.p)
    (hpos : ∀ s ∈ Icc 0 T, ∀ z ∈ Icc 0 L, 1/2 < D.field.val s z) :
    HasDerivWithinAt (physicalMoment G d A S D.field.val) (D.rate G d A S) (Icc 0 T) t := by
  let H : Slice L t := waveSlice G d A 2
  let N : Slice L t := waveSlice G d (-A) 3
  let K : Slice L t := timeWeight G.p S hp
  let W := K.prod (cubicWeight L t D.length_pos)
  let κ := kappa G.p S t
  have dw := moment_derivative H N K W D.h D.b D.P D.u.v (kappa G.p S) (cubic L) D.q D.qx
    (fun s z _ => ⟨(D.field_values s z).1,(D.field_values s z).2.1,(D.field_values s z).2.2,rfl,rfl⟩) D.laws
  have red := reduce_moment_rate H N K W D.h D.b D.P D.q (cubic L) (cubicDx L) (cubicDxxx L)
    (D.field.dx t) κ (cos (G.p*(t+S))) D.q_cont.continuousOn (by
      intro z _
      dsimp [H,N,K,W,κ,Slice.airy,Slice.prod,waveSlice,wave,timeWeight,cubicWeight,cubic,cubicDx,cubicDxxx]
      exact ⟨by ring,by ring,by ring,by ring,rfl,by ring,rfl,by ring,by ring⟩) (by
      intro e he
      obtain ⟨h₃,h₄⟩ := higher_boundary G d t e he
      obtain ⟨dh,db⟩ := D.density_endpoints he
      refine ⟨?_,?_,?_,?_,rfl,rfl,rfl,rfl,dh,db⟩
      · change A*modeJet 3 _ _ _ _ d t e=0
        rw [h₃,mul_zero]
      · change A*modeJet 4 _ _ _ _ d t e = -(A*modeJet 2 _ _ _ _ d t e)
        linear_combination A*h₄
      · change -A*modeJet 3 _ _ _ _ d t e=0
        rw [h₃,mul_zero]
      · change -A*modeJet 4 _ _ _ _ d t e = -(A*modeJet 4 _ _ _ _ d t e)
        ring) (by simp [W,K,Slice.prod,cubicWeight,timeWeight]) (by
          constructor
          · simp [κ,W,K,Slice.prod,cubicWeight,timeWeight,D.length_pos.ne']
          · exact intervalIntegral.integral_same)
  rw [red] at dw
  apply dw.hasDerivWithinAt.congr_of_mem _ D.time_mem
  intro s hs
  have eq (x : ℝ) : -N.v s x = wave G d A 3 s x := by
    change -(-A*_) = A*_
    ring
  dsimp only [physicalMoment]
  simp_rw [eq]
  apply terminalMoment_congr
  intro z hz
  exact (positiveExtension_eq (hpos s hs z (uIcc_of_le D.length_pos.le ▸ hz)).le).symm

end LaxSliceData
end KdVFull.Rotating
