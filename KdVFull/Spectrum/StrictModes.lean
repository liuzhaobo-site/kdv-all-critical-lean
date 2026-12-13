module
public import KdV.Spectrum.HigherJet

@[expose] public section
noncomputable section
namespace KdVFull.Spectrum
open KdV.Spectrum

/-- Extension of the three-wave construction to strict pairs of either phase. -/
theorem strictFrequencies {k l : ℕ} (hl : 0 < l) (hs : l < k) :
    ∃ F : FrequencyData (length k l) k l, 0 < F.p := by
  have hk := hl.trans hs
  let q : ℝ := Real.sqrt ((form k l : ℝ) / 3)
  have hq : 0 < q := by dsimp [q, form]; positivity
  have hq2 : 3*q^2 = (k:ℝ)^2 + k*l + (l:ℝ)^2 := by
    dsimp [q]; rw [Real.sq_sqrt (by positivity)]; unfold form; push_cast; ring
  let a : ℝ := -(2*k+l)/(3*q)
  let b : ℝ := ((k:ℝ)-l)/(3*q)
  let c : ℝ := ((k:ℝ)+2*l)/(3*q)
  have ha : a < 0 := by exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  have hc' : 0 < c := by dsimp [c]; positivity
  have hkl : k ≠ l := hs.ne'
  have hb : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hkl)) (by positivity)
  have H : a^2+a*b+b^2 = 1 := by
    dsimp [a,b]
    field_simp [ne_of_gt hq]
    nlinarith [hq2]
  have S : c = -(a+b) := by dsimp [c,a,b]; ring
  have hab : a < b := by dsimp [a,b]; apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; linarith [show (0:ℝ)<k by exact_mod_cast hk]
  have hbc : b < c := by dsimp [b,c]; apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; linarith [show (0:ℝ)<l by exact_mod_cast hl]
  let p := -(a*b*c)
  have hp : p ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha.ne hb) hc'.ne')
  have hbpos : 0 < b := div_pos (sub_pos.mpr (by exact_mod_cast hs)) (by positivity)
  have hpPos : 0 < p := neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hbpos) hc')
  refine ⟨⟨a,b,c,p,hab,hbc,hp,?_,?_,?_,?_,?_,?_⟩,hpPos⟩
  · dsimp [p]; rw [S]; linear_combination -a * H
  · dsimp [p]; rw [S]; linear_combination -b * H
  · dsimp [p]; rw [S]; linear_combination (a+b)* H
  · change a*(2*Real.pi*q) = _
    unfold a angle; push_cast; field_simp [ne_of_gt hq]
  · change b*(2*Real.pi*q) = a*(2*Real.pi*q) + _
    unfold a b; field_simp [ne_of_gt hq]; ring
  · change c*(2*Real.pi*q) = b*(2*Real.pi*q) + _
    unfold b c; field_simp [ne_of_gt hq]; ring


/-- The three-wave superposition has the double boundary traces and solves
the adjoint evolution, including when all waves return with phase one. -/
theorem strictMode {k l : ℕ} (hl : 0 < l) (hs : l < k) :
    ∃ F : FrequencyData (length k l) k l, 0 < F.p ∧ ∀ d t,
      let z := fun j => modeJet j F.a F.b F.c F.p d
      (∀ x, deriv (fun s => z 0 s x) t + deriv (z 0 t) x + iteratedDeriv 3 (z 0 t) x = 0) ∧
      z 0 t 0 = 0 ∧ z 0 t (length k l) = 0 ∧
      z 1 t 0 = 0 ∧ z 1 t (length k l) = 0 := by
  obtain ⟨F,hF⟩ := strictFrequencies hl hs
  refine ⟨F,hF,fun d t => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := boundary_jet F d t
  exact ⟨mode_pde F.ha F.hb F.hc d t,h₁,h₂,h₃,h₄⟩

end KdVFull.Spectrum
