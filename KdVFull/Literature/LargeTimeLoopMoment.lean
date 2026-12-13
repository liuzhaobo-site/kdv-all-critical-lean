module
public import KdVFull.Literature.LargeTimeCoercivity

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV KdV.Spectrum KdVFull.Rotating KdV.Estimates
namespace KdVFull.Literature.LargeTime

variable {L T : ℝ} {k l : ℕ}

def classicalSlice (H : Moment.ClassicalField L) (t : ℝ) : Slice L t :=
  ⟨H.val,H.dt,H.dx t,H.dxx t,H.dxxx t,H.cont,H.contT,fun x hx s => H.time s x hx,
    H.space t,(H.contXXX t).continuousOn⟩

/-- A linear Airy profile and its first derivative on a closed time window.
The boundary law is the homogeneous Dirichlet law on α=3hₓₓ. -/
structure AiryProfile (L T : ℝ) where
  h : Moment.ClassicalField L
  v : Moment.ClassicalField L
  vx_cont : Continuous (Function.uncurry v.dx)
  link : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L, h.dx t x=v.val t x
  airy : ∀ t ∈ Icc 0 T, ∀ x ∈ uIcc 0 L,
    h.dt t x+h.dx t x+h.dxxx t x=0 ∧ v.dt t x+v.dx t x+v.dxxx t x=0
  boundary : ∀ t ∈ Icc 0 T, h.dxx t 0=0 ∧ h.dxx t L=0

namespace AiryProfile
variable (C : AiryProfile L T) (G : FrequencyData L k l)

def moment (d A S s : ℝ) :=
  (∫ x in 0..L, Rotating.wave G d A 0 s x*(C.v.val s x)^2) +
  (∫ x in 0..L, kappa G.p S s*(C.h.val s x)^2) +
  2*(∫ x in 0..L, (kappa G.p S s*cubic L x)*(rightPrimitive L C.h.val s x)^2)

def work (d A s : ℝ) := ∫ x in 0..L, Rotating.wave G d A 1 s x*(3*C.v.dx s x)^2/3

def density (s : ℝ) := (spatialL2 L (C.h.val s))^2/4

theorem local_rate (hL : 0<L) (hp : 0<G.p) {t S θ : ℝ} {m : ℕ} (ht : t∈Icc 0 T)
    (htS : t∈Icc 0 S) (phase : G.a*L=2*θ-m*(2*π)) (hθ : 0≤θ) (hθ' : θ≤2*π/3)
    (cap : 2*G.p*S≤π/6) (timeSmall : linearMomentCost L*(2*S)≤1/4) :
    let d := π/2-(G.p*S+θ)
    let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
    ∃ D : ℝ, HasDerivAt (C.moment G d A S) D t ∧ C.density t ≤ D+C.work G d A t := by
  let d := π/2-(G.p*S+θ)
  let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
  let Θ : Slice L t := waveSlice G d A 0
  let h := classicalSlice C.h t
  let v := classicalSlice C.v t
  let P := h.primitive
  let K : Slice L t := timeWeight G.p S hp
  let W := K.prod (cubicWeight L t hL)
  let κ := kappa G.p S t
  let kp := cos (G.p*(t+S))
  have dp (x : ℝ) (hx : x∈uIcc 0 L) : P.airy x = C.h.val t L := by
    have sub : uIcc L x ⊆ uIcc 0 L := uIcc_subset_uIcc right_mem_uIcc hx
    have de := primitive_evolution L t x (hx := h.x) (hxx := h.xx) (hxxx := h.xxx)
      (F := fun _ => 0) (Fx := fun _ => 0) h.cv h.contDt (fun z hz => h.time z (sub hz))
      (fun z hz => ⟨(h.space z (sub hz)).1,(h.space z (sub hz)).2.2,hasDerivAt_const ..⟩)
      (fun z hz => (C.airy t ht z (sub hz)).1) (C.boundary t ht).2.symm
    have e := (P.time x hx t).unique de
    change P.dt t x+h.v t x+h.xx x=_
    rw [e]
    change C.h.val t L+0-h.v t x-h.xx x+h.v t x+h.xx x=C.h.val t L
    ring
  have dr := second_moment_derivative Θ K W v h P κ kp (cubic L) (cubicDx L) (cubicDxxx L)
    (fun x hx => by
      refine ⟨?_,(C.airy t ht x hx).2,(C.airy t ht x hx).1,dp x hx,rfl,?_,rfl,?_,?_,rfl⟩ <;>
        dsimp [Θ,K,W,κ,kp,Slice.airy,Slice.prod,waveSlice,timeWeight,cubicWeight,cubic,cubicDx,cubicDxxx] <;> ring)
    (fun e he => by
      obtain ⟨b0,bL,x0,xL,_⟩ := boundary_jet G d t
      rcases he with h0|h1
      · subst e
        exact ⟨mul_eq_zero_of_right _ b0,mul_eq_zero_of_right _ x0,
          (C.boundary t ht).1,C.link t ht 0 left_mem_uIcc,rfl,rfl,rfl⟩
      · subst e
        exact ⟨mul_eq_zero_of_right _ bL,mul_eq_zero_of_right _ xL,
          (C.boundary t ht).2,C.link t ht L right_mem_uIcc,rfl,rfl,rfl⟩)
    (by simp [W,K,Slice.prod,cubicWeight,timeWeight])
    ⟨by simp [W,K,κ,Slice.prod,cubicWeight,timeWeight,hL.ne'],intervalIntegral.integral_same,rfl⟩
  obtain ⟨_,_,_,ck,hlo,hhi⟩ := weight_bounds hp htS cap hθ hθ'
  rw [(kappa_derivative S t hp).deriv] at ck
  have hk : 0≤κ := by change 0≤kappa G.p S t; linarith only [hlo,htS.1,htS.2]
  have cost : 0 ≤ linearMomentCost L := by unfold linearMomentCost; positivity
  have bulk := quadratic_bulk_lower hL hk ck ((mul_le_mul_of_nonneg_left hhi cost).trans timeSmall)
    (h.v t) (h.cv t)
  obtain ⟨sL,s0⟩ := wave_sandwich G hp htS phase hθ hθ' cap
  have flux : 0 ≤ (κ-Θ.xx L)*(v.v t L)^2-(κ-Θ.xx 0)*(v.v t 0)^2 :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr s0) (sq_nonneg _)).trans
      (mul_nonneg (sub_nonneg.mpr sL) (sq_nonneg _)))
  refine ⟨_,dr,?_⟩
  rw [intervalIntegral.integral_neg]
  let I := ∫ x in 0..L, Θ.x x*(3*v.x x)^2/3
  let U := ∫ x in 0..L, kp*(h.v t x)^2
  let B := ∫ x in 0..L, (kp*cubic L x+κ*(cubicDx L x+cubicDxxx L x))*(P.v t x)^2 -
    3*(κ*cubicDx L x)*(h.v t x)^2+2*(κ*cubic L x)*P.v t x*h.v t L
  change C.density t ≤ -I+U+2*B+_+_+I
  change C.density t ≤ U+2*B+_ at bulk
  linarith only [bulk,flux]

end AiryProfile
end KdVFull.Literature.LargeTime
