module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace KdVFull.Literature.LargeTime
open Finset Complex
open scoped ComplexConjugate

def wave (ζ : ℂ) (m t : ℕ) := (ζ^m)^t

private theorem wave_add (ζ : ℂ) (a b t : ℕ) :
    wave ζ (a+b) t=wave ζ a t*wave ζ b t := by simp [wave,pow_add,mul_pow]

theorem wave_sum {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∑ t ∈ range N, wave ζ m t = if N ∣ m then (N:ℂ) else 0 := by
  split_ifs with hd
  · simp [wave,(hζ.pow_eq_one_iff_dvd m).mpr hd]
  have e := geom_sum_mul (ζ^m) N
  rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd m).mp hd))

theorem conj_wave {ζ : ℂ} {N a : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0<N)
    (ha : a≤N) (t : ℕ) : conj (wave ζ a t) = wave ζ (N-a) t := by
  have H : ‖wave ζ a t‖ = 1 := by
    simp [wave,norm_pow,Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN.ne']
  have eq : wave ζ a t * wave ζ (N-a) t = 1 := by
    rw [← wave_add,Nat.add_sub_of_le ha]
    simp [wave,hζ.pow_eq_one]
  rw [← Complex.inv_eq_conj H]
  exact inv_eq_of_mul_eq_one_right eq

/-- A real nonnegative weight selects one complex Fourier coefficient. -/
def weight (ζ c : ℂ) (a t : ℕ) : ℝ := 2*‖c‖+2*(c*conj (wave ζ a t)).re

theorem weight_bounds {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0<N)
    (c : ℂ) (a t : ℕ) : 0≤weight ζ c a t ∧ weight ζ c a t≤4*‖c‖ := by
  have H := Complex.abs_re_le_norm (c*conj (wave ζ a t))
  rw [norm_mul,Complex.norm_conj] at H
  simp only [wave,norm_pow,Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN.ne',one_pow,mul_one] at H
  obtain ⟨lo,hi⟩ := abs_le.mp H
  unfold weight wave
  constructor <;> linarith only [lo,hi]

theorem filter_coefficient {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0<N)
    (c : ℂ) {a b : ℕ} (ha : 0<a) (hb : 0<b) (hs : a+b<N) :
    ∑ t ∈ range N, (weight ζ c a t:ℂ)*wave ζ b t = if a=b then (N:ℂ)*c else 0 := by
  have below {x : ℕ} (hx : 0<x) (h : x<N) : ¬N∣x := fun hd => (not_le_of_gt h) (Nat.le_of_dvd hx hd)
  have central : N ∣ (N-a)+b ↔ a=b := by
    constructor
    · rintro ⟨k,hk⟩
      by_cases h : k≤1
      · interval_cases k <;> simp_all
        omega
      have big := Nat.mul_le_mul_left N (show 2≤k by omega)
      omega
    · rintro rfl
      simp [Nat.sub_add_cancel (show a≤N by omega)]
  have e (t : ℕ) : (weight ζ c a t:ℂ)*wave ζ b t =
      (2*(‖c‖:ℂ))*wave ζ b t + c*wave ζ ((N-a)+b) t + conj c * wave ζ (a+b) t := by
    unfold weight
    push_cast
    have rc := Complex.add_conj (c*conj (wave ζ a t))
    push_cast at rc
    rw [← rc,map_mul,conj_conj,conj_wave hζ hN (by omega)]
    rw [wave_add,wave_add]
    ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,wave_sum hζ]
  simp only [below hb (by omega),below (show 0<a+b by omega) hs,ite_false,mul_zero,
    zero_add,add_zero,central]
  split <;> simp_all [mul_comm]

end KdVFull.Literature.LargeTime
