module
public import KdVFull.Rotating.CylinderBounds
public import KdVFull.Rotating.CoerciveRate

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV.Spectrum KdV.Estimates
namespace KdVFull.Rotating
variable {L T t : ℝ} {k l : ℕ}

theorem cubic_bounds (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 ≤ cubic L x ∧ |cubic L x| ≤ 1 ∧ |cubicDx L x| ≤ 3/L ∧
      |cubicDx L x+cubicDxxx L x| ≤ 3/L+6/L^3 := by
  have hn : 0 ≤ x/L := div_nonneg hx.1 hL.le
  have hu : x/L ≤ 1 := (div_le_one hL).mpr hx.2
  have hw : 0 ≤ cubic L x := pow_nonneg hn 3
  have hd : 0 ≤ cubicDx L x := by unfold cubicDx; positivity
  have hd' : cubicDx L x ≤ 3/L := by
    unfold cubicDx
    field_simp
    nlinarith only [mul_self_le_mul_self hx.1 hx.2]
  refine ⟨hw,?_,by rwa [abs_of_nonneg hd],?_⟩
  · rw [abs_of_nonneg hw]
    exact pow_le_one₀ hn hu
  · rw [abs_of_nonneg (add_nonneg hd (show 0 ≤ cubicDxxx L x by unfold cubicDxxx; positivity))]
    exact add_le_add hd' le_rfl

def modeConstant (K : ℝ) := 3*K^3+3*K^2
def bulkConstant (L K : ℝ) := 4*K^2+3*K+L*K^3+8*(L*K)^2
def traceConstant (K : ℝ) := K^2+K^3

/-- A common constant for the wave, cubic weight, Sobolev embedding, and
primitive. Every term is independent of the phase, horizon, and trajectory. -/
def sliceConstant (G : FrequencyData L k l) (A : ℝ) :=
  1+|sqrt L|+|fluxFactor L|+10*|supFactor L|+|3/L|+|3/L+6/L^3|+
    |waveBound G (-A) 3|+|waveBound G A 4|+|waveBound G (-A) 5|

namespace LaxSliceData
variable (D : LaxSliceData L T t)

theorem density_small {E K : ℝ} (hE : D.energy ≤ E)
    (hs : 10*supFactor L ≤ K) (hsmall : 6*(supFactor L*E) ≤ 1/5) {z : ℝ} (hz : z ∈ Icc 0 L) :
    |D.h.v t z| ≤ 1/5 ∧ |D.h.v t z| ≤ K*E ∧ |D.b.v t z| ≤ 1 ∧
    |D.b.v t z| ≤ (D.h.v t z)^2 ∧ |D.b.v t z| ≤ K*E*|D.h.v t z| ∧
    |D.b.x z| ≤ K*E*|D.h.v t z| ∧
    D.b.v t z = (D.h.v t z)^2/(2*(1+D.h.v t z)) := by
  let δ := supFactor L*E
  have ⟨df,dv⟩ := D.actual_sup hE hz
  have e₀ := (show 0 ≤ D.energy from sqrt_nonneg _).trans hE
  have hL := D.length_pos
  have s₀ : 0 ≤ supFactor L := by unfold supFactor; positivity
  have δ₀ : 0 ≤ δ := mul_nonneg s₀ e₀
  have δ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hF := (D.original_values hz).1
  let f := D.u.v t z
  have hf : 1/2 < f := by dsimp [f]; rw [hF]; exact D.positive z hz
  have hf₀ : 0 < f := by linarith
  have hf₂ : f ≤ 2 := by
    change D.u.v t z ≤ 2
    rw [hF]
    have := (abs_le.mp df).2
    linarith
  have hd := (density_small_sup δ₁ (D.positive z hz).le df).1
  rw [← D.actual_h hz] at hd
  have hhs := hd.trans hsmall
  have hK : 6*δ ≤ K*E := by
    calc
      6*δ ≤ 10*supFactor L*E := by dsimp [δ]; nlinarith only [δ₀]
      _ ≤ K*E := mul_le_mul_of_nonneg_right hs e₀
  have eq := ((D.u.asJet z).density_values (D.nz t z)).2.2
  change 2*(1+D.h.v t z)*D.b.v t z = (D.h.v t z)^2 at eq
  have den : 0 < 2*(1+D.h.v t z) := by linarith [(abs_le.mp hhs).1]
  have eb : D.b.v t z = (D.h.v t z)^2/(2*(1+D.h.v t z)) :=
    (eq_div_iff den.ne').mpr (by linarith only [eq, mul_comm (D.b.v t z) (2*(1+D.h.v t z))])
  have bpos : 0 ≤ D.b.v t z := by rw [eb]; positivity
  have b2 : |D.b.v t z| ≤ (D.h.v t z)^2 := by
    rw [abs_of_nonneg bpos,eb]
    linarith only [(density_comparison _ hhs).2,sq_nonneg (D.h.v t z)]
  have h2 := mul_self_le_mul_self (abs_nonneg _) hhs
  have hb₁ : |D.b.v t z| ≤ 1 := by nlinarith only [b2,h2,sq_abs (D.h.v t z)]
  have hh := hd.trans hK
  have hb : |D.b.v t z| ≤ K*E*|D.h.v t z| := by
    refine b2.trans ?_
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  refine ⟨hhs,hh,hb₁,b2,hb,?_,eb⟩
  rw [D.actual_bx]
  change |-(f)*(1+1/f^2)*D.field.dx t z*D.h.v t z| ≤ _
  simp only [abs_mul,abs_neg,abs_of_nonneg hf₀.le,abs_of_nonneg (by positivity : 0 ≤ 1+1/f^2)]
  have hi : 1/f^2 ≤ 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hf₀)).mpr
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hf.le]
  have hprod : f*(1+1/f^2) ≤ 2*5 := mul_le_mul hf₂ (by linarith) (by positivity) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ (2*5)*(supFactor L*E) := mul_le_mul hprod dv (abs_nonneg _) (by norm_num)
    _ = 10*supFactor L*E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs e₀

end LaxSliceData
end KdVFull.Rotating
