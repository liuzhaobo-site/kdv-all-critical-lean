module
public import KdVFull.Literature.LargeTimeCone
public import KdVFull.Spectrum.PhysicalFrequency
public import KdVFull.Arithmetic.Representations

@[expose] public section
noncomputable section
namespace KdVFull.Literature.LargeTime
open KdV.Spectrum KdVFull.Arithmetic Complex

abbrev StrictPair (Q : ℕ) := {z : ↥(reps Q) // z.val.2<z.val.1}
def modeIndex {Q : ℕ} (i : StrictPair Q) := frequencyNumerator i.val.val.1 i.val.val.2

theorem modeIndex_pos {Q : ℕ} (i : StrictPair Q) : 0<modeIndex i := by
  obtain ⟨⟨⟨k,l⟩,h⟩,lt⟩ := i
  obtain ⟨hk,hl,_⟩ := mem_reps.mp h
  change l<k at lt
  change 0 < (2*k+l)*(k-l)*(k+2*l)
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt lt)) (by omega)

theorem modeIndex_injective (Q : ℕ) : Function.Injective (@modeIndex Q) := by
  rintro ⟨⟨⟨k,l⟩,h₁⟩,s₁⟩ ⟨⟨⟨a,b⟩,h₂⟩,s₂⟩ he
  obtain ⟨_,hl,q₁⟩ := mem_reps.mp h₁
  obtain ⟨_,hb,q₂⟩ := mem_reps.mp h₂
  obtain ⟨rfl,rfl⟩ := frequency_separates hl hb s₁ s₂ (q₁.trans q₂.symm) he
  rfl

def clockScale (Q : ℕ) := (Real.sqrt (3*(Q:ℝ)))^3
def tick (Q N : ℕ) := 2*Real.pi*clockScale Q / N

theorem phase_at_tick {Q k l N : ℕ} (F : FrequencyData (length k l) k l) (hs : l<k)
    (hQ : form k l=Q) (n : ℕ) :
    Complex.exp (((F.p*(tick Q N*n):ℝ):ℂ)*I) = wave (phaseStep N) (frequencyNumerator k l) n := by
  have eq : F.p*clockScale Q = (frequencyNumerator k l:ℝ) := by
    have h := KdVFull.Spectrum.physical_frequency hs F
    rw [hQ] at h
    exact h
  unfold wave phaseStep tick
  have ec : (F.p:ℂ)*(clockScale Q:ℂ)=(frequencyNumerator k l:ℂ) := by exact_mod_cast eq
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← ec]
  push_cast
  ring_nf

theorem wave_period {N : ℕ} (hN : 0<N) (m n k : ℕ) :
    wave (phaseStep N) m (n+N*k) = wave (phaseStep N) m n := by
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  have e : (phaseStep N)^N=1 := hζ.pow_eq_one
  simp only [wave,pow_add,pow_mul]
  have h : ((phaseStep N)^m)^N=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,e,one_pow]
  simp [h]

theorem sampled_mode_cone (Q : ℕ) (V : StrictPair Q → StrictPair Q → ℂ)
    (hv : ∀ i, V i i ≠ 0) (z : StrictPair Q → ℂ) (j : StrictPair Q) :
    ∑ i, ∑ t ∈ Finset.range (samples (@modeIndex Q)),
      ((amplitude modeIndex V z i t:ℂ)^2 * wave (phaseStep (samples (@modeIndex Q))) (modeIndex j) t)
        * V i j = z j :=
  positive_rotation_cone _ modeIndex_pos (modeIndex_injective Q) V hv z j

end KdVFull.Literature.LargeTime
