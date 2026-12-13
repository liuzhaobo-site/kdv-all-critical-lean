module
public import KdVFull.Rotating.CylinderCoercivity

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV.Spectrum KdV.Estimates
namespace KdVFull.Rotating
variable {L T t : ℝ} {k l : ℕ}

theorem wave_jet (G : FrequencyData L k l) (d A s : ℝ) (j : ℕ) :
    iteratedDeriv j (wave G d A 0 s) = wave G d A j s := by
  unfold wave
  funext x
  rw [iteratedDeriv_const_mul_field,modeJet_iterated]

theorem wave_sandwich (G : FrequencyData L k l) (hp : 0 < G.p) (ht : t ∈ Icc 0 T)
    {θ : ℝ} {m : ℕ} (phase : G.a*L = 2*θ-m*(2*π))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 2*π/3) (cap : 2*G.p*T ≤ π/6) :
    let d := π/2-(G.p*T+θ)
    let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
    wave G d A 2 t L ≤ kappa G.p T t ∧ kappa G.p T t ≤ wave G d A 2 t 0 := by
  obtain ⟨h₀,hL,_⟩ := KdVFull.Spectrum.normalized_traces G θ (G.p*(t+T)) m phase
  rw [← show wave G (π/2-(G.p*T+θ)) (G.p*KdVFull.Spectrum.vandermonde G)⁻¹ 0 t =
    KdVFull.Spectrum.phaseWeight G θ (G.p*(t+T)) from funext (wave_as_phase G θ T t),
    wave_jet] at h₀ hL
  obtain ⟨lo,hi,_⟩ := weight_bounds hp ht cap hθ hθ'
  exact ⟨hL.trans_le lo,hi.trans_eq h₀.symm⟩

theorem constant_bounds (G : FrequencyData L k l) (A : ℝ) :
    let K := sliceConstant G A
    1 ≤ K ∧ sqrt L ≤ K ∧ fluxFactor L ≤ K ∧ 10*supFactor L ≤ K ∧
      3/L ≤ K ∧ 3/L+6/L^3 ≤ K ∧ waveBound G (-A) 3 ≤ K ∧ waveBound G A 4 ≤ K ∧
      waveBound G (-A) 5 ≤ K := by
    dsimp only [sliceConstant]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [le_abs_self (sqrt L),
      le_abs_self (fluxFactor L),le_abs_self (supFactor L),le_abs_self (3/L),le_abs_self (3/L+6/L^3),
      le_abs_self (waveBound G (-A) 3),le_abs_self (waveBound G A 4),le_abs_self (waveBound G (-A) 5),
      abs_nonneg (sqrt L),abs_nonneg (fluxFactor L),abs_nonneg (supFactor L),abs_nonneg (3/L),
      abs_nonneg (3/L+6/L^3),abs_nonneg (waveBound G (-A) 3),abs_nonneg (waveBound G A 4),
      abs_nonneg (waveBound G (-A) 5)]

namespace LaxSliceData
variable (D : LaxSliceData L T t)
set_option maxHeartbeats 1400000

/-- The quantitative rate for the actual Lax slice. The only smallness inputs
are scalar conditions on its H² energy and the horizon. -/
theorem physical_rate_lower (G : FrequencyData L k l) (d A S E : ℝ)
    (hE : D.energy ≤ E) (e₁ : E ≤ 1)
    (hsmall : 6*(supFactor L*E) ≤ 1/5)
    (hk : 0 ≤ kappa G.p S t) (hkp : 1/2 ≤ cos (G.p*(t+S)))
    (hs : wave G d A 2 t L ≤ kappa G.p S t ∧ kappa G.p S t ≤ wave G d A 2 t 0)
    (sm₁ : (modeConstant (sliceConstant G A)+2*traceConstant (sliceConstant G A))*E+
      bulkConstant L (sliceConstant G A)*kappa G.p S t ≤ 1/16)
    (sm₂ : traceConstant (sliceConstant G A)*E ≤ kappa G.p S t/16) :
    D.radius^2/8+kappa G.p S t*((D.h.v t 0)^2+(D.h.v t L)^2)/8 ≤ D.rate G d A S := by
  let H : Slice L t := waveSlice G d A 2
  let N : Slice L t := waveSlice G d (-A) 3
  let K := sliceConstant G A
  let κ := kappa G.p S t
  have hL := D.length_pos
  have h₀ := hL.le
  have e₀ := (show 0 ≤ D.energy from sqrt_nonneg _).trans hE
  have r₀ : 0 ≤ D.radius := sqrt_nonneg _
  obtain ⟨k₁,kr,kq,ks,kw₁,kw₃,km₁,km₂,km₃⟩ := constant_bounds G A
  have k₀ := zero_le_one.trans k₁
  have small := fun z (hz : z ∈ Icc 0 L) => D.density_small hE ks hsmall hz
  have pr := fun z (hz : z ∈ Icc 0 L) => (D.primitive_bound hz).trans (mul_le_mul_of_nonneg_right kr r₀)
  have nz (z : ℝ) : 0 ≤ D.q z := mul_nonneg (by norm_num) (sq_nonneg _)
  have qm : (∫ z in 0..L, D.q z) ≤ K*E*D.radius := by
    apply (D.flux_mass hE (fun z hz => by
      linarith only [(abs_le.mp (D.actual_sup hE hz).1).2,hsmall])).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kq e₀) r₀
  have qm' := qm.trans (mul_le_mul_of_nonneg_right
    (show K*E ≤ K from (mul_le_mul_of_nonneg_left e₁ k₀).trans_eq (mul_one K)) r₀)
  have re : (∫ z in 0..L, (D.h.v t z)^2) = D.radius^2 := (spatialL2_sq h₀ _).symm
  have ch := D.h.cv t
  have cb := D.b.cv t
  have cp := D.P.cv t
  have cH : Continuous H.xx := wave_space_cont G d A 4 t
  have cN := N.cv t
  have cw : Continuous (cubic L) := (continuous_id.div_const L).pow 3
  have cx : Continuous (cubicDx L) := (continuous_const.mul (continuous_id.pow 2)).div_const _
  have cxx : Continuous (cubicDxxx L) := continuous_const
  have bH (x : ℝ) : |H.xx x| ≤ K := (wave_uniform G d A t x 4).trans km₂
  have bN (x : ℝ) : |N.v t x| ≤ K := (wave_uniform G d (-A) t x 3).trans km₁
  have bN' (x : ℝ) : |N.xx x| ≤ K := (wave_uniform G d (-A) t x 5).trans km₃
  apply rate_lower_bound (ε := E) (r := D.radius) (Cm := modeConstant K) (Cw := bulkConstant L K)
    (Ce := traceConstant K) h₀ hk hkp H N D.h D.b D.P D.q (cubic L) (cubicDx L) (cubicDxxx L)
    (D.field.dx t) cw cx cxx D.q_cont (fun z hz =>
      ⟨(cubic_bounds hL hz).1,(small z hz).1,(small z hz).2.2.2.2.2.2⟩) hs re sm₁ sm₂
  · have hm := mode_bulk_bound h₀ k₀ e₀ r₀ (H₁ := fun x => -N.v t x) (H₂ := H.xx)
      (P := D.P.v t) (q := D.q) (h := D.h.v t) (b := D.b.v t) (bx := D.b.x)
      ((cH.mul (((cp.mul D.q_cont).mul (continuous_const.add cb)).add
        ((continuous_const.mul ch).mul D.bx_cont))).sub ((cN.neg.mul continuous_const).mul cb))
      D.q_cont ch (fun z hz => by
        obtain ⟨_,_,hb,hb₂,_,hbx,_⟩ := small z hz
        exact ⟨by simpa using bN z,bH z,pr z hz,nz z,hb,(by
          calc
            _ ≤ (D.h.v t z)^2 := hb₂
            _ ≤ K*(D.h.v t z)^2 := le_mul_of_one_le_left (sq_nonneg _) k₁),hbx⟩)
      (small L ⟨h₀,le_rfl⟩).2.1 qm re
    simpa only [neg_mul,sub_neg_eq_add,modeConstant] using hm
  · exact weight_bulk_bound h₀ k₀ hk r₀
      ((((cx.add cxx).mul (cp.pow 2)).sub ((continuous_const.mul cx).mul (ch.pow 2))).add
        (((continuous_const.mul cw).mul cp).mul (continuous_const.add (D.q_cont.mul (continuous_const.add ch)))))
      D.q_cont ch (fun z hz => by
        obtain ⟨_,hw,hx',hxx⟩ := cubic_bounds hL hz
        exact ⟨hw,hx'.trans kw₁,hxx.trans kw₃,pr z hz,nz z,(small z hz).1.trans (by norm_num)⟩) qm' re
  · intro z hz
    have hz' : z ∈ Icc 0 L := by rcases hz with rfl | rfl <;> simp [h₀]
    obtain ⟨_,_,_,_,hb,hbx,_⟩ := small z hz'
    exact boundary_remainder_bound k₀ e₀ r₀ (bH z) (by simpa using bN' z) (pr z hz') hb hbx

end LaxSliceData
end KdVFull.Rotating
