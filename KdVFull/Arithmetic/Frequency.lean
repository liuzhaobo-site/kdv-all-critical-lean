module

public import KdV.Spectrum.Frequencies

@[expose] public section

namespace KdVFull.Arithmetic
open KdV.Spectrum

def frequencyNumerator (k l : ℕ) := (2*k+l)*(k-l)*(k+2*l)

private theorem freq_injective_real {d e Q : ℝ}
    (hd : d^2 < Q) (he : e^2 < Q)
    (h : d*(3*Q-d^2) = e*(3*Q-e^2)) : d = e := by
  have factor : (d-e)*(3*Q-d^2-d*e-e^2) = 0 := by linarith only [h]
  have pos : 0 < 3*Q-d^2-d*e-e^2 := by nlinarith [sq_nonneg (d-e)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right pos.ne')

/-- For fixed Q the numerator separates the strict ordered representatives. -/
theorem frequency_separates {k l i j : ℕ} (hl : 0 < l) (hj : 0 < j)
    (hk : l < k) (hi : j < i) (hQ : form k l = form i j)
    (hN : frequencyNumerator k l = frequencyNumerator i j) : k = i ∧ l = j := by
  let Q := (k:ℝ)^2+k*l+l^2
  have Qe : Q = (i:ℝ)^2+i*j+j^2 := by
    dsimp [Q]
    unfold form at hQ
    exact_mod_cast hQ
  have n : ((2*(k:ℝ)+l)*(k-l)*(k+2*l)) = ((2*(i:ℝ)+j)*(i-j)*(i+2*j)) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) hN
    simpa [frequencyNumerator, Nat.cast_sub hk.le, Nat.cast_sub hi.le] using hh
  have kl : 0 < (k:ℝ)*l := by exact_mod_cast (Nat.mul_pos (hl.trans hk) hl)
  have ij : 0 < (i:ℝ)*j := by exact_mod_cast (Nat.mul_pos (hj.trans hi) hj)
  have d := freq_injective_real (d:=(k:ℝ)-l) (e:=(i:ℝ)-j) (Q:=Q)
    (by dsimp [Q]; nlinarith) (by rw [Qe]; nlinarith) (by
      calc
        _ = (2*(k:ℝ)+l)*(k-l)*(k+2*l) := by dsimp [Q]; ring
        _ = _ := n
        _ = ((i:ℝ)-j)*(3*Q-((i:ℝ)-j)^2) := by rw [Qe]; ring)
  have sq : ((k:ℝ)+l)^2 = ((i:ℝ)+j)^2 := by
    dsimp [Q] at Qe
    nlinarith only [Qe, congrArg (fun x : ℝ => x^2) d]
  have sum : (k:ℝ)+l = i+j := by
    have hs₁ : 0 ≤ (k:ℝ)+l := by positivity
    have hs₂ : 0 ≤ (i:ℝ)+j := by positivity
    nlinarith only [sq, hs₁, hs₂]
  exact ⟨by exact_mod_cast (show (k:ℝ) = i by linarith),by exact_mod_cast (show (l:ℝ) = j by linarith)⟩

end KdVFull.Arithmetic
