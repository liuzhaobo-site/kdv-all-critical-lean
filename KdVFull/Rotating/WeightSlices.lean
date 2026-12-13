module
public import KdVFull.Rotating.SliceArithmetic
public import KdVFull.Rotating.Primitive
public import KdVFull.Rotating.Phase
public import KdVFull.Spectrum.NormalizedMode

@[expose] public section
noncomputable section
open Real Set KdV.Spectrum
namespace KdVFull.Rotating
variable {L t : ℝ} {k l : ℕ}

def timeWeight (p T : ℝ) (hp : 0 < p) : Slice L t where
  v s _ := kappa p T s
  dt s _ := cos (p*(s+T))
  x _ := 0
  xx _ := 0
  xxx _ := 0
  cont := (continuous_iff_continuousAt.mpr (fun s => (kappa_derivative T s hp).continuousAt)).comp continuous_fst
  contDt := continuous_cos.comp (continuous_const.mul (continuous_fst.add continuous_const))
  time _ _ s := kappa_derivative T s hp
  space _ _ := ⟨hasDerivAt_const ..,hasDerivAt_const ..,hasDerivAt_const ..⟩
  contXXX := continuousOn_const

def cubicWeight (L t : ℝ) (hL : 0 < L) : Slice L t where
  v _ z := (z/L)^3
  dt _ _ := 0
  x z := 3*z^2/L^3
  xx z := 6*z/L^3
  xxx _ := 6/L^3
  cont := (continuous_snd.div_const _).pow 3
  contDt := continuous_const
  time _ _ _ := hasDerivAt_const ..
  space z _ := by
    obtain ⟨dw,dw'⟩ := (cubic_weight_jets hL.ne').1 z
    refine ⟨dw,dw',?_⟩
    convert ((hasDerivAt_id' z).const_mul 6).div_const (L^3) using 1
    ring
  contXXX := continuousOn_const

def wave (F : FrequencyData L k l) (d A : ℝ) (j : ℕ) : ℝ → ℝ → ℝ :=
  fun s z => A*modeJet j F.a F.b F.c F.p d s z

theorem wave_cont (F : FrequencyData L k l) (d A : ℝ) (j : ℕ) :
    Continuous (Function.uncurry (wave F d A j)) := by unfold wave Function.uncurry modeJet jet mix; fun_prop

theorem wave_space_cont (F : FrequencyData L k l) (d A : ℝ) (j : ℕ) (s : ℝ) :
    Continuous (wave F d A j s) := by unfold wave modeJet jet mix; fun_prop

def waveSlice (F : FrequencyData L k l) (d A : ℝ) (j : ℕ) : Slice L t where
  v := wave F d A j
  dt s z := -(wave F d A (j+1) s z + wave F d A (j+3) s z)
  x := wave F d A (j+1) t
  xx := wave F d A (j+2) t
  xxx := wave F d A (j+3) t
  cont := wave_cont ..
  contDt := ((wave_cont F d A (j+1)).add (wave_cont F d A (j+3))).neg
  time z _ s := by
    have hs : DifferentiableAt ℝ (fun r => modeJet j F.a F.b F.c F.p d r z) s := by
      unfold modeJet jet mix; fun_prop
    have h := jet_evolution F.ha F.hb F.hc j d s z
    have eq : -(wave F d A (j+1) s z + wave F d A (j+3) s z) =
        A*deriv (fun r => modeJet j F.a F.b F.c F.p d r z) s := by
      unfold wave
      linear_combination -A*h
    rw [eq]
    exact hs.hasDerivAt.const_mul A
  space z _ := ⟨(modeJet_x j F.a F.b F.c F.p d t z).const_mul A,
    (modeJet_x (j+1) F.a F.b F.c F.p d t z).const_mul A,
    (modeJet_x (j+2) F.a F.b F.c F.p d t z).const_mul A⟩
  contXXX := ((wave_cont F d A (j+3)).comp (continuous_const.prodMk continuous_id)).continuousOn

def waveBound (F : FrequencyData L k l) (A : ℝ) (j : ℕ) :=
  |A| * (|F.b-F.c| * |F.a|^j+|F.c-F.a| * |F.b|^j+|F.a-F.b| * |F.c|^j)

theorem wave_uniform (F : FrequencyData L k l) (d A s z : ℝ) (j : ℕ) :
    |wave F d A j s z| ≤ waveBound F A j := by
  have bound (r : ℝ) : |jet j r F.p d s z| ≤ |r|^j := by
    unfold jet
    rw [abs_mul,abs_pow]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (pow_nonneg (abs_nonneg r) j)
  unfold wave waveBound
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold modeJet mix
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  simp only [abs_mul]
  gcongr <;> apply bound

theorem wave_as_phase (F : FrequencyData L k l) (θ T s z : ℝ) :
    wave F (π/2-(F.p*T+θ)) (F.p*KdVFull.Spectrum.vandermonde F)⁻¹ 0 s z =
      KdVFull.Spectrum.phaseWeight F θ (F.p*(s+T)) z := by
  have eq (r : ℝ) : jet 0 r F.p (π/2-(F.p*T+θ)) s z =
      jet 0 r F.p (π/2-(F.p*(s+T)+θ)) 0 z := by
    unfold jet
    rw [show r*z-F.p*s+(π/2-(F.p*T+θ)) =
      r*z-F.p*0+(π/2-(F.p*(s+T)+θ)) by ring]
  simp only [wave,KdVFull.Spectrum.phaseWeight,modeJet,eq]

end KdVFull.Rotating
