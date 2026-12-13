module
public import KdVFull.Arithmetic.HirschhornFibers
public import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section
noncomputable section
namespace KdVFull.Arithmetic.Hirschhorn
open KdVFull.Arithmetic

private theorem prime_residues {p : ℕ} (hp : p.Prime) : p=3 ∨ p%3=1 ∨ p%3=2 := by
  by_cases h : p%3=0
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  omega

theorem count_prime_once {p m : ℕ} (hp : p.Prime) (hm : ¬p∣m) :
    count (p*m) = (1+chi3 p)*count m := by
  rcases prime_residues hp with rfl|h|h
  · simpa [show chi3 3=0 from rfl] using ramified_count m
  · have e := split_count hp h m
    rw [rational_count_once hp.pos hm] at e
    simpa [chi3,h] using e
  · have e := inert_count hp h m
    rw [rational_count_once hp.pos hm] at e
    simpa [chi3,h] using e

theorem count_prime_twice {p : ℕ} (hp : p.Prime) (m : ℕ) :
    count (p*(p*m)) = (1+chi3 p)*count (p*m)-chi3 p*count m := by
  rcases prime_residues hp with rfl|h|h
  · simp [show chi3 3=0 from rfl,ramified_count]
  · have e := split_count hp h (p*m)
    rw [rational_count_square hp.pos] at e
    simp [chi3,h]
    linarith only [e]
  · have e := inert_count hp h (p*m)
    rw [rational_count_square hp.pos] at e
    simpa [chi3,h] using e

private theorem divsum_rec {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divsum (p^(k+2)) = (1+chi3 p)*divsum (p^(k+1))-chi3 p*divsum (p^k) := by
  simp only [divsum_prime_pow hp]
  rw [Finset.sum_range_succ _ (k+2),Finset.sum_range_succ _ (k+1),pow_succ (chi3 p) (k+1)]
  ring

theorem count_coprime_prime_power {p m : ℕ} (hp : p.Prime) (hm : ¬p∣m) (e : ℕ) :
    count (p^e*m) = divsum (p^e)*count m := by
  induction e using Nat.twoStepInduction with
  | zero => simp [divsum,chi3]
  | one =>
    rw [divsum_prime_pow hp 1]
    simpa [Finset.sum_range_succ] using count_prime_once hp hm
  | more k ih₀ ih₁ =>
    have eq : p^(k+2)*m=p*(p*(p^k*m)) := by ring
    have eq' : p*(p^k*m) = p^(k+1)*m := by ring
    rw [eq,count_prime_twice hp,eq',ih₁,ih₀,divsum_rec hp]
    ring

theorem count_one : count 1 = 6 := by
  have h := integer_count (by decide : 0<1)
  have hr : (reps 1).card + squareTerm 1 = 1 := by decide +kernel
  rw [hr] at h
  change (Nat.card {z // latticeNorm z = (1:ℤ)}:ℤ) = 6
  simp only [Nat.cast_one,mul_one] at h
  exact_mod_cast h

/-- Hirschhorn's representation formula for the full integer lattice. -/
theorem integer_representation_formula {n : ℕ} (hn : 0<n) :
    (Nat.card {z // latticeNorm z=(n:ℤ)}:ℤ) = 6 * ∑ d ∈ n.divisors, chi3 d := by
  change count n = 6*divsum n
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => simpa [divsum,chi3] using count_one
  | prime_pow_mul a p n hp hpa _ ih =>
    have ha : 0<a := Nat.pos_of_ne_zero (fun h => hpa (h ▸ dvd_zero _))
    rw [count_coprime_prime_power hp hpa, ih ha,
      divsum_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left _)]
    ring

/-- Exact positive-sector count in Proposition 2.1 for every positive index. -/
theorem positive_sector_divisor_count {n : ℕ} (hn : 0<n) :
    ((reps n).card:ℤ) = (∑ d ∈ n.divisors, chi3 d) - squareTerm n :=
  divisor_count_of_hirschhorn hn (integer_representation_formula hn)

end KdVFull.Arithmetic.Hirschhorn
