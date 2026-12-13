module
public import KdVFull.Arithmetic.Frequency
public import KdVFull.Spectrum.StrictModes

@[expose] public section
noncomputable section
namespace KdVFull.Spectrum
open KdV.Spectrum KdVFull.Arithmetic

/-- The physical time frequency of every three-wave packet has the
frequency numerator in the manuscript; the scale is √(3Q). -/
theorem physical_frequency {k l : ℕ} (hs : l < k)
    (F : FrequencyData (length k l) k l) :
    F.p * (Real.sqrt (3*(form k l:ℝ)))^3 = (frequencyNumerator k l:ℝ) := by
  let q := Real.sqrt ((form k l:ℝ)/3)
  have hq : 0 < q := by
    dsimp [q,form]
    have hk : 0 < k := by omega
    positivity
  have qsq : 3*q^2 = (k:ℝ)^2+k*l+(l:ℝ)^2 := by
    dsimp [q,form]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have R : Real.sqrt (3*(form k l:ℝ)) = 3*q := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    · dsimp [q]
      nlinarith [Real.sq_sqrt (show 0 ≤ (form k l:ℝ)/3 by positivity)]
  have A := F.phaseA
  change F.a*(2*Real.pi*q) = _ at A
  simp only [angle,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at A
  have B := F.phaseB
  change F.b*(2*Real.pi*q) = F.a*(2*Real.pi*q) + _ at B
  have b : F.b*(3*q) = (k:ℝ)-l := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination 3/2 * (A+B)
  have d := F.hb
  rw [R]
  calc
    F.p*(3*q)^3 = F.b*(3*q)*(3*q)^2-(F.b*(3*q))^3 := by rw [←d]; ring
    _ = (frequencyNumerator k l:ℝ) := by
      rw [b]
      simp only [frequencyNumerator,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hs.le]
      linear_combination 3*((k:ℝ)-l)*qsq

/-- Distinct strict representations at the same physical length have
different actual time frequencies. -/
theorem same_physical_frequency_iff {k l i j : ℕ} (hl : 0 < l) (hj : 0 < j)
    (hk : l < k) (hi : j < i) (eqL : length k l = length i j)
    (F : FrequencyData (length k l) k l) (G : FrequencyData (length i j) i j) :
    F.p = G.p ↔ k=i ∧ l=j := by
  have eqQ := form_eq_of_length_eq eqL
  have f := physical_frequency hk F
  have g := physical_frequency hi G
  constructor
  · intro e
    rw [e,eqQ,g] at f
    exact frequency_separates hl hj hk hi eqQ (by exact_mod_cast f.symm)
  · rintro ⟨rfl,rfl⟩
    apply mul_right_cancel₀ (b := (Real.sqrt (3*(form k l:ℝ)))^3)
    · unfold form
      positivity
    · exact f.trans g.symm
end KdVFull.Spectrum
