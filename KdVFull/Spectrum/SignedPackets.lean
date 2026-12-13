module
public import KdVFull.Spectrum.FrequencyBijection
public import KdVFull.Arithmetic.Representations

@[expose] public section
noncomputable section
open KdV.Spectrum KdVFull.Static.CubicProfiles Complex Set
open scoped ContDiff
namespace KdVFull.Spectrum

private def rate (r : ℝ) : ℂ := -(r:ℂ)*I
private def backwardWave (r : ℝ) : S := ⟨fun x => Complex.exp (rate r*(x:ℂ)),by
  change ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (rate r*(x:ℂ)))
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp⟩

private theorem waveD (r : ℝ) : D (backwardWave r) = C (rate r)*backwardWave r := by
  ext x
  simpa [D,backwardWave,C,mul_comm] using (((hasDerivAt_id x).ofReal_comp.const_mul (rate r)).cexp).deriv

private theorem waveK (r : ℝ) : K (backwardWave r) = C (rate (r-r^3))*backwardWave r := by
  rw [K,waveD,Dscale,waveD,Dscale,Dscale,waveD]
  ext x
  change rate r*Complex.exp _+rate r*(rate r*(rate r*Complex.exp _))=rate (r-r^3)*Complex.exp _
  have he : rate r+(rate r)^3=rate (r-r^3) := by
    simp only [rate,Complex.ofReal_sub,Complex.ofReal_pow,mul_pow,show I^3=-I by rw [pow_succ,Complex.I_sq]; ring]
    ring
  rw [←he]
  ring

private theorem waveZero (r : ℝ) : eval 0 (backwardWave r)=1 := by
  change Complex.exp (rate r*((0:ℝ):ℂ))=1
  simp

private theorem wavePeriod {L r s : ℝ} {k : ℕ} (h : (s-r)*L=2*Real.pi*k) :
    eval L (backwardWave r)=eval L (backwardWave s) := by
  change Complex.exp (rate r*(L:ℂ))=Complex.exp (rate s*(L:ℂ))
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(k:ℤ),?_⟩
  have hh := congrArg (Complex.ofReal) h
  push_cast at hh ⊢
  unfold rate
  linear_combination I*hh

private theorem packet_of_roots {L p a b c : ℝ} (hL : 0<L) (ab : a<b) (bc : b<c)
    (ar : a-a^3=p) (br : b-b^3=p) (cr : c-c^3=p)
    (abE : eval L (backwardWave a)=eval L (backwardWave b))
    (bcE : eval L (backwardWave b)=eval L (backwardWave c)) :
    Nonempty (OverdeterminedMode L (-(p:ℂ)*I)) := by
  let r := rate a
  let s := rate b
  let t := rate c
  let f := C (s-t)*backwardWave a + C (t-r)*backwardWave b + C (r-s)*backwardWave c
  have left : eval 0 f=0 ∧ eval 0 (D f)=0 := by
    constructor <;> simp only [f,D_add,Dscale,waveD,map_add,map_mul,eval_const,waveZero,mul_one]
    · ring
    · dsimp [r,s,t]; ring
  have right : eval L f=0 ∧ eval L (D f)=0 := by
    constructor <;> simp only [f,D_add,Dscale,waveD,map_add,map_mul,eval_const,abE,bcE]
    · ring
    · dsimp [r,s,t]; ring
  have rateInj : Function.Injective rate := fun x y e =>
    Complex.ofReal_injective (neg_injective (mul_right_cancel₀ Complex.I_ne_zero e))
  have nz : (r-s)*(s-t)*(r-t)≠0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (rateInj.ne ab.ne)) (sub_ne_zero.mpr (rateInj.ne bc.ne)))
    (sub_ne_zero.mpr (rateInj.ne (ab.trans bc).ne))
  refine ⟨⟨f,?_,?_,left,right⟩⟩
  · by_contra! h
    have he : EqOn f.val (C 0).val (Icc 0 L) := fun x hx => h x hx
    have hd : EqOn (D f).val (D (C 0)).val (Icc 0 L) := fun _ hx => derivativeAgrees hL he hx
    have hq := derivativeAgrees hL hd (left_mem_Icc.mpr hL.le)
    simp only [f,D_add,Dscale,waveD,map_add,map_mul,eval_const,waveZero,mul_one,D_const,
      show D 0=0 from D_const 0,map_zero] at hq
    apply nz
    dsimp [r,s,t] at hq ⊢
    linear_combination hq
  · intro x _
    simp only [f,Kadd,Kscale,waveK,map_add,map_mul,eval_const,ar,br,cr]
    change _ = rate p*_
    ring

/-- Every ordered positive pair, including k=l, defines a nonzero physical
overdetermined mode with spatial exponents −i times the ordered wave numbers. -/
theorem signedMode_of_representation {L : ℝ} {k l : ℕ} (hk : 0<k) (hl : 0<l) (e : L=length k l) :
    Nonempty (OverdeterminedMode L (-(signedFrequency L k l:ℂ)*I)) := by
  have hL : 0<L := e ▸ length_pos (l := l) hk
  let f := 2*Real.pi/(3*L)
  let a := -f*(2*k+l)
  let b := f*((k:ℝ)-l)
  let c := f*((k:ℝ)+2*l)
  have fp : 0<f := by dsimp [f]; positivity
  have fL : f*L = 2*Real.pi/3 := by dsimp [f]; field_simp
  have g₁ : b-a=3*f*k := by dsimp [a,b]; ring
  have g₂ : c-b=3*f*l := by dsimp [b,c]; ring
  have ab : a<b := sub_pos.mp (g₁ ▸ (show 0<3*f*k by positivity))
  have bc : b<c := sub_pos.mp (g₂ ▸ (show 0<3*f*l by positivity))
  have hs : 3*f^2*((k:ℝ)^2+k*l+(l:ℝ)^2)=1 := by
    have sc := signedLengthScale e
    dsimp [f]
    field_simp
    linear_combination -sc
  have h : a^2+a*b+b^2=1 := by dsimp [a,b]; linear_combination hs
  have sc : c=-(a+b) := by dsimp [a,b,c]; ring
  have gL₁ : (b-a)*L=2*Real.pi*k := by rw [g₁]; linear_combination 3*(k:ℝ)*fL
  have gL₂ : (c-b)*L=2*Real.pi*l := by rw [g₂]; linear_combination 3*(l:ℝ)*fL
  apply packet_of_roots (a := a) (b := b) (c := c) hL ab bc _ rfl _
    (wavePeriod gL₁) (wavePeriod gL₂)
  · linear_combination -(a-b)*h
  · rw [sc]
    linear_combination (a+2*b)*h

theorem signedMode_iff {L : ℝ} (hL : 0<L) (μ : ℝ) :
    Nonempty (OverdeterminedMode L (-(μ:ℂ)*I)) ↔
      ∃ k l : ℕ, 0<k ∧ 0<l ∧ L=length k l ∧ μ=signedFrequency L k l := by
  constructor
  · rintro ⟨M⟩; exact M.quantized_frequency hL
  · rintro ⟨k,l,hk,hl,e,rfl⟩; exact signedMode_of_representation hk hl e

/-- Index the complex spectral lines, before taking any real span, by the
arithmetic representation finset used in Proposition 2.1. -/
def signedModeIndexEquiv {k l : ℕ} (hk : 0<k) :
    ↥(Arithmetic.reps (form k l)) ≃
      {μ : ℝ // Nonempty (OverdeterminedMode (length k l) (-(μ:ℂ)*I))} := by
  let L := length k l
  have rep (u : Arithmetic.reps (form k l)) :
      0<u.val.1 ∧ 0<u.val.2 ∧ L=length u.val.1 u.val.2 := by
    obtain ⟨a,b,e⟩ := Arithmetic.mem_reps.mp u.property
    exact ⟨a,b,by simp only [L,length,e]⟩
  let F := fun u : Arithmetic.reps (form k l) =>
    (⟨signedFrequency L u.val.1 u.val.2,signedMode_of_representation (rep u).1 (rep u).2.1 (rep u).2.2⟩ :
      {μ : ℝ // Nonempty (OverdeterminedMode L (-(μ:ℂ)*I))})
  apply Equiv.ofBijective F
  constructor
  · intro u v h
    apply Subtype.ext
    exact Prod.ext_iff.mpr (signedFrequency_injective (rep u).1 (rep u).2.1 (rep v).1 (rep v).2.1
      (rep u).2.2 (rep v).2.2 (congrArg Subtype.val h))
  · rintro ⟨μ,⟨M⟩⟩
    obtain ⟨a,b,ha,hb,e,hw⟩ := M.quantized_frequency (length_pos (l := l) hk)
    refine ⟨⟨(a,b),Arithmetic.mem_reps.mpr ⟨ha,hb,(form_eq_of_length_eq e).symm⟩⟩,Subtype.ext hw.symm⟩

end KdVFull.Spectrum
