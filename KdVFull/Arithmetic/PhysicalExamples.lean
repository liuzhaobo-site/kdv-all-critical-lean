module
public import KdVFull.Spectrum.UnobservableDimension
public import KdVFull.Arithmetic.DivisorFamilies
public import KdVFull.Arithmetic.Tables

@[expose] public section
noncomputable section
open KdV KdV.Spectrum Finset
namespace KdVFull.Arithmetic

def indexedLength (Q : ℕ) := 2*Real.pi*Real.sqrt ((Q:ℝ)/3)

theorem indexedLength_pos {Q : ℕ} (hq : 0<Q) : 0 < indexedLength Q := by
  unfold indexedLength
  positivity

def physicalDimension (Q : ℕ) (T : ℝ) (hq : 0<Q) (ht : 0<T) :=
  Module.finrank ℝ (Spectrum.unreachable (indexedLength_pos hq).le ht.le)

theorem dimension_of_represented {Q : ℕ} (hq : 0<Q) (h : (reps Q).Nonempty)
    {T : ℝ} (ht : 0<T) : physicalDimension Q T hq ht = (reps Q).card := by
  obtain ⟨⟨k,l⟩,p⟩ := h
  obtain ⟨hk,_,rfl⟩ := mem_reps.mp p
  exact Spectrum.dimension_positive_representations (l:=l) hk ht

theorem table_physical_dimensions {T : ℝ} (ht : 0<T) :
    [physicalDimension 21 T (by decide) ht,physicalDimension 39 T (by decide) ht,
      physicalDimension 63 T (by decide) ht,physicalDimension 147 T (by decide) ht,
      physicalDimension 273 T (by decide) ht]=[2,2,2,3,4] := by
  have h := five_rows.2.2.2.2.2
  rw [dimension_of_represented (Q:=21) (by decide) ⟨(4,1),by decide +kernel⟩,
      dimension_of_represented (Q:=39) (by decide) ⟨(5,2),by decide +kernel⟩,
      dimension_of_represented (Q:=63) (by decide) ⟨(6,3),by decide +kernel⟩,
      dimension_of_represented (Q:=147) (by decide) ⟨(7,7),by decide +kernel⟩,
      dimension_of_represented (Q:=273) (by decide) ⟨(16,1),by decide +kernel⟩]
  exact h

/-- All dimensions d≥2 occur at an actual unit-phase critical length. -/
theorem every_rotating_dimension {d : ℕ} (hd : 2≤d) {T : ℝ} (ht : 0<T) :
    let Q := 3*7^(d-1)
    ∃ k l : ℕ, 0<l ∧ l<k ∧ form k l=Q ∧ 3∣Q ∧
      physicalDimension Q T (by change 0<3*7^(d-1); positivity) ht=d := by
  let Q := 3*7^(d-1)
  have hq : 0<Q := by dsimp [Q]; positivity
  have h := Hirschhorn.positive_sector_divisor_count hq
  change ((reps Q).card:ℤ)=divsum Q-squareTerm Q at h
  simp only [Q,divsum_dimension_family,dimension_family_nonsquare,Nat.cast_zero,sub_zero] at h
  have hc : (reps Q).card=d := by dsimp [Q]; omega
  obtain ⟨k,l,H,lt⟩ := (two_le_card_iff_strict Q).mp (hc ▸ hd)
  obtain ⟨_,hl,f⟩ := mem_reps.mp H
  exact ⟨k,l,hl,lt,f,dvd_mul_right ..,(dimension_of_represented hq ⟨_,H⟩ ht).trans hc⟩

private theorem static_nonsquare {n : ℕ} (hn : 0<n) : squareTerm (3*n^2)=0 := by
  have no (m : ℕ) : m^2≠3*n^2 := by
    intro e
    have h := congrArg (fun a : ℕ => a.factorization 3) e
    simp only [Nat.factorization_pow,Nat.factorization_mul (by decide : (3:ℕ)≠0)
      (pow_ne_zero _ hn.ne'),Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      (by decide : Nat.Prime 3).factorization_self] at h
    omega
  simp [squareTerm,no]

/-- Exact prime criterion for the presence of a rotating plane at 2πn. -/
theorem static_prime_criterion {n : ℕ} (hn : 0<n) {T : ℝ} (ht : 0<T) :
    2≤physicalDimension (3*n^2) T (by positivity) ht ↔
      ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%3=1 := by
  let Q := 3*n^2
  have hQ : 0<Q := by dsimp [Q]; positivity
  have mem : (n,n) ∈ reps Q := mem_reps.mpr ⟨hn,hn,by dsimp [Q,form]; ring⟩
  rw [dimension_of_represented hQ ⟨_,mem⟩ ht]
  have h := Hirschhorn.positive_sector_divisor_count hQ
  change ((reps Q).card:ℤ)=divsum Q-squareTerm Q at h
  rw [static_nonsquare hn,Nat.cast_zero,sub_zero,divisor_product_static n hn] at h
  let f (p : ℕ) := if p%3=1 then 2*n.factorization p+1 else 1
  have c : (reps Q).card=∏ p ∈ Q.primeFactors, f p := by
    exact_mod_cast (show ((reps Q).card:ℤ) = ∏ p ∈ Q.primeFactors, (f p:ℤ) by
      simpa [f,apply_ite] using h)
  change 1<(reps Q).card ↔ _
  rw [c,Finset.one_lt_prod_iff_of_one_le (fun p _ => show 1≤f p by dsimp [f]; split <;> omega)]
  constructor
  · rintro ⟨p,hp,v⟩
    have h1 : p%3=1 := by by_contra e; simp [f,e] at v
    have h2 : n.factorization p≠0 := by intro e; simp [f,e,h1] at v
    exact ⟨p,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_factorization_pos h2,h1⟩
  · rintro ⟨p,hp,div,e⟩
    have q : p∣Q := dvd_mul_of_dvd_right (dvd_pow div (by decide : (2:ℕ)≠0)) _
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,q,hQ.ne'⟩,?_⟩
    simp only [f,e,ite_true]
    have v := hp.factorization_pos_of_dvd hn.ne' div
    omega

end KdVFull.Arithmetic
