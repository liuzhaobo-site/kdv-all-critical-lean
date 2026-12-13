module
public import KdVFull.Arithmetic.PhysicalExamples

@[expose] public section
noncomputable section
open KdV KdV.Spectrum Finset
namespace KdVFull.Arithmetic

theorem indexed_static (n : ℕ) : indexedLength (3*n^2)=2*Real.pi*n := by
  unfold indexedLength
  push_cast
  rw [show 3*(n:ℝ)^2/3=(n:ℝ)^2 by ring,Real.sqrt_sq (by positivity)]

/-- The exact index set for the product in the paragraph after the table. -/
theorem static_divisor_product {n : ℕ} (hn : 0<n) :
    divsum (3*n^2) = ∏ p ∈ n.primeFactors.filter (fun p => p%3=1),
      (2*(n.factorization p:ℤ)+1) := by
  rw [divisor_product_static n hn,←Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_filter,mem_filter]
  constructor
  · rintro ⟨hp,pr⟩
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    rcases prime.dvd_mul.mp div with three|square
    · have p3 := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp three
      subst p
      simp at pr
    · exact ⟨Nat.mem_primeFactors.mpr ⟨prime,prime.dvd_of_dvd_pow square,hn.ne'⟩,pr⟩
  · rintro ⟨hp,pr⟩
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_of_dvd_right (dvd_pow div (by decide)) _,
      by positivity⟩,pr⟩

/-- The first integer multiple 2πn with a rotating plane is 14π.
The dimension is one for n=1,…,6 and exactly three for n=7. -/
theorem first_mixed_length {T : ℝ} (ht : 0<T) :
    indexedLength (3*7^2)=14*Real.pi ∧
      physicalDimension (3*7^2) T (by decide) ht=3 ∧
      ∀ n : ℕ, ∀ hn : 0<n, n<7 → physicalDimension (3*n^2) T (by positivity) ht=1 := by
  refine ⟨by rw [indexed_static]; norm_num; ring,?_,?_⟩
  · rw [dimension_of_represented (by decide) ⟨(7,7),by decide +kernel⟩ ht]
    exact first_mixed_index.2
  · intro n hn small
    have m : (n,n) ∈ reps (3*n^2) := mem_reps.mpr ⟨hn,hn,by unfold form; ring⟩
    exact (dimension_of_represented (by positivity) ⟨_,m⟩ ht).trans
      (first_mixed_index.1 n (mem_range.mpr small) hn)

/-- Proposition 2.1's strict-pair criterion stated directly for the
physical unreachable space at the given length and time. -/
theorem dimension_iff_strict_length {L T : ℝ} (hL : 0<L) (hT : 0<T) (hc : Paper.IsCritical L) :
    (2 ≤ Module.finrank ℝ (Spectrum.unreachable hL.le hT.le) ↔
      ∃ k l : ℕ, 0<l ∧ l<k ∧ L=length k l) ∧
    (Module.finrank ℝ (Spectrum.unreachable hL.le hT.le)<2 → Paper.IsStaticLength L) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hc
  rw [Spectrum.dimension_positive_representations (l:=j) hi hT,two_le_card_iff_strict]
  constructor
  · constructor
    · rintro ⟨k,l,mem,lt⟩
      obtain ⟨_,hl,e⟩ := mem_reps.mp mem
      exact ⟨k,l,hl,lt,by simp only [length,e]⟩
    · rintro ⟨k,l,hl,lt,e⟩
      exact ⟨k,l,mem_reps.mpr ⟨hl.trans lt,hl,(form_eq_of_length_eq e).symm⟩,lt⟩
  · intro small
    have mem : (i,j) ∈ reps (form i j) := mem_reps.mpr ⟨hi,hj,rfl⟩
    have no := mt (two_le_card_iff_strict _).mpr (not_le.mpr small)
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (no ⟨j,i,swap_mem mem,lt⟩).elim
    · exact ⟨i,hi,diagonal_length i⟩
    · exact (no ⟨i,j,mem,gt⟩).elim

end KdVFull.Arithmetic
