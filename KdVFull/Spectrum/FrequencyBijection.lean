module
public import KdVFull.Spectrum.PhysicalFrequency
public import KdVFull.Spectrum.SpectralQuantization

@[expose] public section
noncomputable section
open KdV.Spectrum Set Complex
namespace KdVFull.Spectrum

def middleWaveNumber (L : ℝ) (k l : ℕ) := (2*Real.pi/(3*L))*((k:ℝ)-l)
def signedFrequency (L : ℝ) (k l : ℕ) :=
  middleWaveNumber L k l-(middleWaveNumber L k l)^3

theorem signedFrequency_swap (L : ℝ) (k l : ℕ) :
    signedFrequency L l k = -signedFrequency L k l := by unfold signedFrequency middleWaveNumber; ring

theorem frequencyData_signed {L : ℝ} (hL : 0<L) {k l : ℕ} (F : FrequencyData L k l) :
    F.p = signedFrequency L k l := by
  have A := F.phaseA
  simp only [angle,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at A
  have B := F.phaseB
  have eb : F.b=middleWaveNumber L k l := by
    unfold middleWaveNumber
    field_simp
    linear_combination 3*A+3*B
  rw [←F.hb,eb]
  rfl

theorem signedLengthScale {L : ℝ} {k l : ℕ} (e : L=length k l) :
    3*L^2=(2*Real.pi)^2*((k:ℝ)^2+k*l+(l:ℝ)^2) := by
  rw [e,length,mul_pow,Real.sq_sqrt (by positivity)]
  unfold form
  push_cast
  ring

private theorem length_of_scale {L : ℝ} (hL : 0<L) {k l : ℕ}
    (e : 3*L^2=(2*Real.pi)^2*((k:ℝ)^2+k*l+(l:ℝ)^2)) : L=length k l := by
  have E := signedLengthScale (k := k) (l := l) rfl
  have pos : 0≤length k l := by unfold length; positivity
  nlinarith only [e,E,pos,hL]

private theorem middle_small {L : ℝ} {k l : ℕ} (hk : 0<k) (hl : 0<l) (eqL : L=length k l) :
    3*(middleWaveNumber L k l)^2 < 1 := by
  have hL := eqL ▸ length_pos (l := l) hk
  have scale := signedLengthScale eqL
  have A : middleWaveNumber L k l*(3*L) = (2*Real.pi)*((k:ℝ)-l) := by
    unfold middleWaveNumber
    field_simp
  have kl : 0<(k:ℝ)*l := by exact_mod_cast Nat.mul_pos hk hl
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (3*L)^2)).mp
  calc
    _ = 3*(2*Real.pi)^2*((k:ℝ)-l)^2 := by
      rw [show 3*middleWaveNumber L k l^2*(3*L)^2=3*(middleWaveNumber L k l*(3*L))^2 by ring,A]; ring
    _ < 3*(2*Real.pi)^2*((k:ℝ)^2+k*l+(l:ℝ)^2) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      nlinarith only [kl]
    _ = _ := by linear_combination -3*scale

/-- All ordered positive lattice points at one length, including reversed
pairs and the static diagonal, have distinct signed frequencies. -/
theorem signedFrequency_injective {L : ℝ} {k l i j : ℕ} (hk : 0 < k) (hl : 0 < l) (hi : 0 < i)
    (hj : 0<j) (e : L=length k l) (f : L=length i j) (h : signedFrequency L k l=signedFrequency L i j) :
    k=i ∧ l=j := by
  let b := middleWaveNumber L k l
  let d := middleWaveNumber L i j
  have sm : 3*b^2<1 := middle_small hk hl e
  have sd : 3*d^2<1 := middle_small hi hj f
  have fac : (b-d)*(1-b^2-b*d-d^2)=0 := by change b-b^3=d-d^3 at h; linear_combination h
  have pos : 0 < 1-b^2-b*d-d^2 := by nlinarith only [sm,sd,sq_nonneg (b-d)]
  have same := sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right pos.ne')
  have hL : 0<L := e ▸ length_pos (l := l) hk
  have diff : (k:ℝ)-l=i-j := mul_left_cancel₀ (a := 2*Real.pi/(3*L)) (by positivity) same
  have eqQ := form_eq_of_length_eq (e.symm.trans f)
  unfold form at eqQ
  have q : (k:ℝ)^2+k*l+(l:ℝ)^2=(i:ℝ)^2+i*j+(j:ℝ)^2 := by exact_mod_cast eqQ
  have sq : ((k:ℝ)+l)^2=((i:ℝ)+j)^2 := by linear_combination (4*q-congrArg (fun x : ℝ => x^2) diff)/3
  have sum : (k:ℝ)+l=i+j := (sq_eq_sq₀ (by positivity) (by positivity)).mp sq
  exact ⟨by exact_mod_cast (show (k:ℝ)=i by linarith),by exact_mod_cast (show (l:ℝ)=j by linarith)⟩

private theorem rootGap {L : ℝ} (hL : 0<L) {lam : ℂ} (M : OverdeterminedMode L lam)
    {a b : ℝ} (ha : pureRoot lam a) (hb : pureRoot lam b) (ab : a<b) :
    ∃ k : ℕ, 0<k ∧ (b-a)*L=2*Real.pi*k := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (M.equal_multipliers hL hb ha)
  have eq := congrArg Complex.im hm
  simp [Complex.mul_im,Complex.mul_re] at eq
  have val : (b-a)*L=2*Real.pi*(m:ℝ) := by linear_combination eq
  have hp := mul_pos (sub_pos.mpr ab) hL
  rw [val] at hp
  have pm : 0<m := by exact_mod_cast pos_of_mul_pos_right hp (by positivity)
  exact ⟨m.toNat,by omega,by simpa only [show (m.toNat:ℝ)=(m:ℝ) by exact_mod_cast Int.toNat_of_nonneg pm.le] using val⟩

/-- The ordered roots of the boundary multiplier have consecutive gaps k,l.
They give the eigenvalue of K as −i times the signed frequency. -/
theorem OverdeterminedMode.quantized_parameter {L : ℝ} (hL : 0<L) {lam : ℂ} (M : OverdeterminedMode L lam) :
    ∃ k l : ℕ, 0<k ∧ 0<l ∧ L=length k l ∧ lam=-(signedFrequency L k l:ℂ)*I := by
  obtain ⟨a,b,c,ab,bc,ra,rb,rc,s,q⟩ := M.ordered_roots hL
  obtain ⟨k,hk,ek⟩ := rootGap hL M ra rb ab
  obtain ⟨l,hl,el⟩ := rootGap hL M rb rc bc
  have gap : (b-a)^2+(b-a)*(c-b)+(c-b)^2=3 := by linear_combination (a+b+c)*s-3*q
  have scale : 3*L^2=(2*Real.pi)^2*((k:ℝ)^2+k*l+(l:ℝ)^2) := calc
    _ = ((b-a)*L)^2+((b-a)*L)*((c-b)*L)+((c-b)*L)^2 := by rw [←gap]; ring
    _ = _ := by rw [ek,el]; ring
  have mid : b=middleWaveNumber L k l := by
    unfold middleWaveNumber
    field_simp
    linear_combination ek-el+L*s
  refine ⟨k,l,hk,hl,length_of_scale hL scale,?_⟩
  change (b:ℂ)*I+((b:ℂ)*I)^3 = -lam at rb
  have pp : signedFrequency L k l=b-b^3 := by rw [signedFrequency,←mid]
  rw [pp]
  push_cast
  rw [mul_pow,show I^3=-I by rw [pow_succ,Complex.I_sq]; ring] at rb
  linear_combination rb

theorem OverdeterminedMode.quantized_frequency {L : ℝ} (hL : 0<L) {μ : ℝ}
    (M : OverdeterminedMode L (-(μ:ℂ)*I)) :
    ∃ k l : ℕ, 0<k ∧ 0<l ∧ L=length k l ∧ μ=signedFrequency L k l := by
  obtain ⟨k,l,hk,hl,e,h⟩ := M.quantized_parameter hL
  exact ⟨k,l,hk,hl,e,Complex.ofReal_injective (neg_injective (mul_right_cancel₀ Complex.I_ne_zero h))⟩

end KdVFull.Spectrum
