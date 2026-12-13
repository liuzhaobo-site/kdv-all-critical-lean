module
public import KdVFull.Literature.AppendixParticular
public import KdVFull.Literature.BoundaryInterpolation

@[expose] public section
noncomputable section
open Complex Set
namespace KdVFull.Literature.CC04

def endpointWave (r : ℂ) (L : ℝ) := Complex.exp (r*(L:ℂ))
def leftDecay (L b : ℝ) := endpointWave (rate (-b) (-rootWidth b)) L
def rightGrowth (L b : ℝ) := endpointWave (rate (-b) (rootWidth b)) L
def lastTerm (L b : ℝ) := endpointWave (lastRate b) L

private theorem norm_wave (L a c : ℝ) : ‖endpointWave (rate a c) L‖=Real.exp (c*L) := by
  simp [endpointWave,rate,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem rates_distinct {L b : ℝ} (hL : 0<L) (hq : 0<rootWidth b) :
    rightGrowth L b≠leftDecay L b := by
  intro e
  have h := congrArg norm e
  simp only [rightGrowth,leftDecay,norm_wave,neg_mul] at h
  linarith only [Real.exp_injective h,mul_pos hq hL]

private theorem terminal_conjugate {L b : ℝ} (hL : 0<L) (hq : 0<rootWidth b) :
    star (coeff L b)*leftDecay L b + (1-star (coeff L b))*rightGrowth L b =
      lastTerm L (-b) := by
  let A := endpointWave (rate b (-rootWidth b)) L
  let B := endpointWave (rate b (rootWidth b)) L
  let Z := lastTerm L b
  have h : A-B≠0 := by
    apply sub_ne_zero.mpr
    intro e
    have s := congrArg norm e
    simp only [A,B,norm_wave,neg_mul] at s
    linarith only [Real.exp_injective s,mul_pos hq hL]
  have q := div_mul_cancel₀ (Z-B) h
  change coeff L b*(A-B)=Z-B at q
  have t : coeff L b*A+(1-coeff L b)*B=Z := by linear_combination q
  have c (w : ℝ) : star (endpointWave (rate b w) L)=endpointWave (rate (-b) w) L := by
    change (starRingEnd ℂ) (Complex.exp _)=Complex.exp _
    rw [←Complex.exp_conj]
    simp [rate]
  have cZ : star (lastTerm L b)=lastTerm L (-b) := by
    change (starRingEnd ℂ) (Complex.exp _)=Complex.exp _
    rw [←Complex.exp_conj]
    norm_num [lastRate]
    rw [map_ofNat (starRingEnd ℂ) 2]
  have st := congrArg (star : ℂ → ℂ) t
  simpa only [star_add,star_mul',star_sub,star_one,A,B,Z,c,cZ,rightGrowth,leftDecay] using st

/-- Exact terminal value of the entire printed (C.3), including its Mλ
term. Here vL is the terminal value of the particular solution. -/
def printedZRight (L a b : ℝ) (vL M : ℂ) :=
  let v := printedParticular a (rootWidth a) (coeff L a) 1 1 1
  let A := leftDecay L b
  let B := rightGrowth L b
  rightValue v vL A B ((vL-v)/(B-A)) +
    M*(-lastTerm L b+star (coeff L b)*A+(1-star (coeff L b))*B)

theorem printed_C3_right {L b : ℝ} (hL : 0<L) (hq : 0<rootWidth b) (a : ℝ) (vL M : ℂ) :
    printedZRight L a b vL M =
      printedParticular a (rootWidth a) (coeff L a) 1 1 1 * (1-leftDecay L b) +
      M*(lastTerm L (-b)-lastTerm L b) := by
  dsimp only [printedZRight]
  rw [printed_endpoint _ _ _ _ (rates_distinct hL hq)]
  linear_combination M*(terminal_conjugate hL hq)

theorem interpolation_residual_ne {L a b : ℝ} (hL : 0<L)
    (ha : a ∈ admissibleParameters L) (hb : 0<rootWidth b) :
    printedParticular a (rootWidth a) (coeff L a) 1 1 1 * (1-leftDecay L b) ≠ 0 := by
  apply mul_ne_zero (printed_k1_zero_ne hL ha) (sub_ne_zero.mpr ?_)
  intro e
  have h := congrArg norm e
  rw [norm_one,leftDecay,norm_wave] at h
  have lt : Real.exp (-rootWidth b*L)<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hL)
  linarith only [h,lt]

/-- For an exponential e^(rx), its contribution to (D+D³+2λ) is
(r+r³+2λ)e^(rx). At x=0 the last wave printed in (C.3) has this
nonzero residual; the two conjugated rates have zero residual. -/
theorem printed_C3_characteristic {b : ℝ} (hq : (rootWidth b)^2=3*b^2-1) :
    (∀ v ∈ ({-rootWidth b,rootWidth b} : Set ℝ),
      rate (-b) v+(rate (-b) v)^3-spectralParameter b=0) ∧
    lastRate b+(lastRate b)^3-spectralParameter b= -2*spectralParameter b := by
  constructor
  · intro v hv
    have e : v^2=3*b^2-1 := by
      rcases Set.mem_insert_iff.mp hv with e|e
      · rw [e,neg_sq]; exact hq
      · rw [Set.mem_singleton_iff.mp e]; exact hq
    apply Complex.ext
    · simp [rate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
      linear_combination v*e
    · simp [rate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
      linear_combination 3*b*e
  · apply Complex.ext <;> simp [lastRate,spectralParameter,pow_succ,Complex.mul_re,Complex.mul_im]
    ring

/-- No choice of Mλ simultaneously cancels the characteristic error at
x=0 and the right Dirichlet residual in the published formula. -/
theorem printed_C3_incompatible {L a b : ℝ} (hL : 0<L)
    (ha : a ∈ admissibleParameters L) (hb : 0<rootWidth b) (nz : spectralParameter b≠0)
    (vL M : ℂ) :
    ¬ (M*(lastRate b+(lastRate b)^3-spectralParameter b)=0 ∧ printedZRight L a b vL M=0) := by
  have p : 0<3*b^2-1 := Real.sqrt_pos.mp hb
  have q := (printed_C3_characteristic (b:=b) (Real.sq_sqrt p.le)).2
  rintro ⟨ch,endpt⟩
  rw [q] at ch
  have me := (mul_eq_zero.mp ch).resolve_right (mul_ne_zero (by norm_num) nz)
  rw [printed_C3_right hL hb,me,zero_mul,add_zero] at endpt
  exact interpolation_residual_ne hL ha hb endpt

end KdVFull.Literature.CC04
