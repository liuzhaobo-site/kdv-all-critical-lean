module
public import KdVFull.Rotating.CylinderCoercivity
public import KdVFull.Rotating.Initial

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV.Spectrum
namespace KdVFull.Rotating
variable {L T t : ℝ} {k l : ℕ}

def endpointConstant (G : FrequencyData L k l) (A : ℝ) :=
  1+|1/G.p|+|waveBound G A 0|+|waveBound G A 2|+|waveBound G A 3|

private theorem endpoint_bounds (G : FrequencyData L k l) (d A t z : ℝ) :
    0 ≤ endpointConstant G A ∧ |1/G.p| ≤ endpointConstant G A ∧
    |wave G d A 0 t z| ≤ endpointConstant G A ∧ |wave G d A 2 t z| ≤ endpointConstant G A ∧
      |wave G d A 3 t z| ≤ endpointConstant G A := by
  have h (i : ℕ) := (wave_uniform G d A t z i).trans (le_abs_self _)
  unfold endpointConstant
  constructor
  · positivity
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h 0,h 2,h 3,abs_nonneg (1/G.p),
    abs_nonneg (waveBound G A 0),abs_nonneg (waveBound G A 2),abs_nonneg (waveBound G A 3)]

namespace LaxSliceData
variable (D : LaxSliceData L T t)
set_option maxHeartbeats 800000

theorem physical_upper (G : FrequencyData L k l) (d A S E : ℝ) (hE : D.energy ≤ E)
    (hδ : supFactor L*E ≤ 1) :
    let M := endpointConstant G A
    |physicalMoment G d A S D.field.val t| ≤
      (11*M+5*(M+M*(6*L))+M*(6*L)^2)*(supFactor L*E)*L := by
  have hL := D.length_pos
  have e₀ := (show 0 ≤ D.energy from sqrt_nonneg _).trans hE
  have δ₀ : 0 ≤ supFactor L*E := by unfold supFactor; positivity
  apply terminal_upper hL.le δ₀ hδ
  · obtain ⟨_,hK,_⟩ := endpoint_bounds G d A t 0
    apply le_trans _ hK
    unfold kappa
    rw [div_eq_mul_inv,abs_mul,one_div]
    simpa using mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg G.p⁻¹)
  · intro z hz
    obtain ⟨_,_,_,h₂,h₃⟩ := endpoint_bounds G d A t z
    exact ⟨h₂,h₃,(cubic_bounds hL hz).2.1,(D.positive z hz).le,(D.actual_sup hE hz).1⟩

theorem physical_projected_lower (G : FrequencyData L k l) (d A S E : ℝ) (hE : D.energy ≤ E)
    (hδ : supFactor L*E ≤ 1) (hk : 0 ≤ kappa G.p S t)
    (hsmall : (2+6*L)*endpointConstant G A*(supFactor L*E) ≤ kappa G.p S t)
    (hm : 0 ≤ ∫ x in 0..L, wave G d A 0 t x) (y : ℝ → ℝ) (cy : Continuous y)
    (hy : ∀ x ∈ Icc 0 L, D.source.y t x = y x) :
    let M := endpointConstant G A
    (1/3)*(∫ x in 0..L, wave G d A 0 t x*y x) -
      (M/3+4*M*L/3)*(supFactor L*E)*(∫ x in 0..L, |y x|) ≤
      physicalMoment G d A S D.field.val t := by
  let M := endpointConstant G A
  let δ := supFactor L*E
  let κ := kappa G.p S t
  let f := D.u.v t
  let w := cubic L
  have hL := D.length_pos
  have h₀ := hL.le
  have e₀ := (show 0 ≤ D.energy from sqrt_nonneg _).trans hE
  have δ₀ : 0 ≤ δ := by dsimp [δ,supFactor]; positivity
  have hM := (endpoint_bounds G d A t 0).1
  have wd (j : ℕ) (z : ℝ) : HasDerivAt (wave G d A j t) (wave G d A (j+1) t z) z :=
    (modeJet_x j G.a G.b G.c G.p d t z).const_mul A
  have wc (j : ℕ) : Continuous (wave G d A j t) := wave_space_cont G d A j t
  have cw : Continuous w := (continuous_id.div_const L).pow 3
  have ef {x : ℝ} (hx : x ∈ Icc 0 L) : f x = D.field.val t x := (D.original_values hx).1
  have bnd {x : ℝ} (hx : x ∈ Icc 0 L) : 1/2 < f x ∧ |f x-1| ≤ δ ∧ |f x| ≤ 2 ∧
      |D.field.dx t x| ≤ δ := by
    rw [ef hx]
    obtain ⟨df,dv⟩ := D.actual_sup hE hx
    have hp := D.positive x hx
    exact ⟨hp,df,abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp df).2]⟩,dv⟩
  have bp {x : ℝ} (hx : x ∈ Icc 0 L) : |∫ z in L..x, 1/(f z)^2-1| ≤ (6*L)*δ := by
    have hz : ∀ z ∈ uIoc L x, ‖1/(f z)^2-1‖ ≤ 6*δ := by
      intro z hz
      have seg : z ∈ Icc x L := by simpa [uIcc_of_ge hx.2] using (uIoc_subset_uIcc hz)
      obtain ⟨hp,df,_⟩ := bnd (x := z) ⟨hx.1.trans seg.1,seg.2⟩
      exact (density_small_sup hδ hp.le df).1
    have H := intervalIntegral.norm_integral_le_of_norm_le_const hz
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.2)] at H
    exact H.trans (by nlinarith only [mul_nonneg δ₀ hx.1])
  have co : Continuous (fun z => 1/(f z)^2-1) :=
    (continuous_const.div ((D.u.cv t).pow 2) (fun x => pow_ne_zero 2 (D.nz t x))).sub continuous_const
  have cb : Continuous (fun z => (f z-1/f z)^2/2) :=
    (((D.u.cv t).sub (continuous_const.div (D.u.cv t) (D.nz t))).pow 2).div_const 2
  have cp : Continuous (fun x => ∫ z in L..x, 1/(f z)^2-1) := continuous_iff_continuousAt.mpr
    (fun x => (intervalIntegral.integral_hasDerivAt_right (co.intervalIntegrable L x)
      co.stronglyMeasurable.stronglyMeasurableAtFilter co.continuousAt).continuousAt)
  obtain ⟨w₀,wL,d₀,dL,_⟩ := boundary_jet G d t
  have mag := slice_moment_lower (L := L) (M := M) (δ := δ) (κ := κ)
    (θ := wave G d A 0 t) (θ₁ := wave G d A 1 t) (H := wave G d A 2 t)
    (Hx := wave G d A 3 t) (w := w) (y := y) (f := f) (fx := D.field.dx t) (fxx := D.field.dxx t)
    h₀ hM δ₀ hδ hk (wc 0) (wc 2) cy (D.u.cv t)
    (D.field.contX t) (uIcc_of_le h₀ ▸ D.second_cont) (fun z _ => wd 0 z) (fun z _ => wd 1 z)
    (fun z hz => (D.u.space z hz).1) (fun z hz => (D.u.space z hz).2.1) (fun z hz => by
      have hz' : z ∈ Icc 0 L := uIcc_of_le h₀ ▸ hz
      have pair := (D.pair z hz').1
      change D.field.dxx t z = -y z*f z/6
      rw [ef hz',← hy z hz',pair]
      ring) (by simp [wave,w₀]) (by simp [wave,wL]) (by simp [wave,d₀]) (by simp [wave,dL]) hm
    (fun z hz => ⟨(endpoint_bounds G d A t z).2.2.1,(bnd hz).2⟩) (by
      intro z hz
      obtain ⟨_,_,_,hh,hx⟩ := endpoint_bounds G d A t z
      refine ⟨by linarith only [(bnd hz).1],(cubic_bounds hL hz).1,?_⟩
      have err := mul_le_mul hx (bp hz) (abs_nonneg _) hM
      have main := mul_le_mul hh (bnd hz).2.1 (abs_nonneg _) hM
      rw [← abs_mul] at err
      linarith only [main,err,le_abs_self (wave G d A 3 t z*(∫ y in L..z, 1/(f y)^2-1)),hsmall])
    (((((wc 2).mul (co.sub cb)).add ((continuous_const.sub ((wc 3).mul cp)).mul cb)).add
      ((continuous_const.mul cw).mul (cp.pow 2))).intervalIntegrable 0 L)
  exact mag.trans_eq (terminalMoment_congr (fun z hz => ef (uIcc_of_le h₀ ▸ hz)))

end LaxSliceData
end KdVFull.Rotating
