module
public import KdVFull.Arithmetic.Counting
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

theorem chi3_mul (a b : ℕ) : chi3 (a*b) = chi3 a * chi3 b := by
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  have hb := Nat.mod_lt b (by decide : 0 < 3)
  unfold chi3
  rw [Nat.mul_mod]
  interval_cases ea : a%3 <;> interval_cases eb : b%3 <;> decide

def chiFun : ArithmeticFunction ℤ := ⟨chi3,rfl⟩

def divsum (Q : ℕ) := ∑ d ∈ Q.divisors, chi3 d

theorem chi_convolution (m : ℕ) : (chiFun * ζ) m = divsum m := by
  rw [coe_mul_zeta_apply]
  rfl

theorem divsum_mul {a b : ℕ} (h : Nat.Coprime a b) :
    divsum (a*b) = divsum a * divsum b := by
  have hf : chiFun.IsMultiplicative := ⟨rfl,fun _ => chi3_mul ..⟩
  have H := (hf.mul (isMultiplicative_zeta.natCast (R:=ℤ))).map_mul_of_coprime h
  simpa only [chi_convolution] using H

theorem chi3_pow (p j : ℕ) : chi3 (p^j) = (chi3 p)^j := by
  induction j with
  | zero => simp [chi3]
  | succ j ih => rw [pow_succ,chi3_mul,ih,pow_succ]

theorem divsum_prime_pow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    divsum (p^e) = ∑ j ∈ range (e+1), (chi3 p)^j := by
  simp only [divsum,Nat.sum_divisors_prime_pow hp,chi3_pow]

theorem divsum_dimension_family (e : ℕ) : divsum (3*7^e) = (e:ℤ)+1 := by
  have hc : Nat.Coprime 3 (7^e) := (show Nat.Coprime 3 7 by decide).pow_right e
  rw [divsum_mul hc,divsum_prime_pow (by decide : Nat.Prime 7)]
  have h₃ : divsum 3 = 1 := by decide +kernel
  simp [h₃,show chi3 7 = 1 from rfl]

theorem dimension_family_nonsquare (e : ℕ) : squareTerm (3*7^e) = 0 := by
  have h7 : 7^e % 3 = 1 := by rw [Nat.pow_mod]; simp
  have no (n : ℕ) : n^2 ≠ 3*7^e := by
    intro h
    have hd : 3 ∣ n^2 := h ▸ dvd_mul_right _ _
    obtain ⟨a,rfl⟩ := (show Nat.Prime 3 by decide).dvd_of_dvd_pow hd
    have he : 7^e = 3*a^2 := by nlinarith only [h]
    rw [he] at h7
    omega
  simp [squareTerm,no]

/-- Prime factors of 3n² other than those congruent to one contribute one. -/
theorem divisor_product_static (n : ℕ) (hn : 0 < n) :
    divsum (3*n^2) = ∏ p ∈ (3*n^2).primeFactors,
      (if p%3 = 1 then (2*(n.factorization p : ℤ)+1) else 1) := by
  let f : ArithmeticFunction ℤ := chiFun * ζ
  have hchi : chiFun.IsMultiplicative := ⟨rfl,fun _ => chi3_mul ..⟩
  have hf : f.IsMultiplicative := hchi.mul (isMultiplicative_zeta.natCast (R:=ℤ))
  have fe (m : ℕ) : f m = divsum m := chi_convolution m
  have hQ : 3*n^2 ≠ 0 := by positivity
  rw [← fe, hf.multiplicative_factorization f hQ]
  apply prod_congr (Nat.support_factorization ..)
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  change f (p ^ (3*n^2).factorization p) = _
  rw [fe,divsum_prime_pow prime]
  by_cases he : p = 3
  · subst p
    simp [show chi3 3 = 0 from rfl]
  · have fact : (3*n^2).factorization p = 2*n.factorization p := by
      rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hn.ne'),Nat.factorization_pow,
        (by decide : Nat.Prime 3).factorization]
      simp [Finsupp.single_eq_of_ne he]
    have hn0 : p%3 ≠ 0 := by
      intro h
      exact he ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp (Nat.dvd_of_mod_eq_zero h)).symm
    rw [fact]
    by_cases h1 : p%3=1
    · simp [chi3,h1]
    · simp [chi3,hn0,h1]

theorem first_mixed_index :
    (∀ n ∈ range 7, 0 < n → (reps (3*n^2)).card = 1) ∧
       (reps (3*7^2)).card = 3 := by decide +kernel

end KdVFull.Arithmetic
