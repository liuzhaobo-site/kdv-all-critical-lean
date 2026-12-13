module
public import KdVFull.Literature.LargeTimePhysicalPulse

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set KdV KdV.Spectrum KdVFull.Spectrum MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Literature.LargeTime
variable {L T S : ℝ} {k l : ℕ}

private theorem integral_translate_window (f g : ℝ → ℝ) (cf : Continuous f)
    (hS : 0≤S) {a : ℝ} (ha : 0≤a) (ht : a+S≤T)
    (left : ∀ t ∈ Icc 0 a, f t=0) (right : ∀ t ∈ Icc (a+S) T, f t=0)
    (move : ∀ t ∈ Icc 0 S, f (t+a)=g t) :
    (∫ t in 0..T, f t)=∫ t in 0..S, g t := by
  have z {d e : ℝ} (de : d≤e) (eq : ∀ t ∈ Icc d e, f t=0) : (∫ t in d..e, f t)=0 := by
    calc
      _ = ∫ _ in d..e, (0:ℝ) := intervalIntegral.integral_congr (uIcc_of_le de ▸ eq)
      _ = _ := by simp
  have pre := z ha left
  have post := z ht right
  have cut := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 a)
    (cf.intervalIntegrable a (a+S))
  have cut' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (a+S))
    (cf.intervalIntegrable (a+S) T)
  rw [pre,zero_add] at cut
  rw [post,add_zero] at cut'
  rw [← cut',←cut,show a+S=S+a by ring]
  have ch := intervalIntegral.integral_comp_add_right (a:=0) (b:=S) f a
  rw [zero_add] at ch
  rw [←ch]
  exact intervalIntegral.integral_congr (uIcc_of_le hS ▸ move)

namespace CompactAiryJet
variable (J : CompactAiryJet L S)

def pulseResponse (hL : 0<L) (hT : 0<T) (a : ℝ) : IntervalL2 L :=
  energyCurve (secondOrder (Spectrum.observationResponse hL hT) (J.pulseControl T a) 0) T

theorem pulseResponse_eq (hL : 0<L) (hT : 0<T) (a : ℝ) :
    J.pulseResponse hL hT a =
      terminalEnergy hL hT ((Spectrum.observationResponse hL hT).duhamel
        (boundaryResponse hL hT (J.pulseControl T a)) (boundaryResponse hL hT (J.pulseControl T a))) := by
  let F := Spectrum.observationResponse hL hT
  let u := J.pulseControl T a
  have ez : secondOrder F u 0=F.duhamel (firstOrder F u) (firstOrder F u) := by
    unfold secondOrder
    rw [show F.data (0,0)=0 from F.data.map_zero,zero_add]
  change energyCurve (secondOrder F u 0) T=_
  rw [ez]
  unfold energyCurve flattenProfile
  rw [projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]
  rfl

/-- Time translation of the actual quadratic PDE endpoint, tested against
every real phase, with a possibly longer observation horizon. -/
theorem pulse_phase_translation (hL : 0<L) (hS : 0<S) (hT : 0<T)
    (G : FrequencyData L k l) (d : ℝ) {a : ℝ} (ha : 0≤a) (endT : a+S≤T) :
    ⟪(rotatingWave G d).state hL.le T,J.pulseResponse hL hT a⟫ =
    ⟪(rotatingWave G (d-G.p*a)).state hL.le S,J.pulseResponse hL hS 0⟫ := by
  obtain ⟨R,er⟩ := J.pulse_rep hL hT (Spectrum.observationResponse hL hT) ha
  obtain ⟨R₀,e₀⟩ := J.pulse_rep hL hS (Spectrum.observationResponse hL hS) (a:=0) le_rfl
  unfold pulseResponse
  rw [second_projection hL hT G d _ _ 0 R,second_projection hL hS G (d-G.p*a) _ _ 0 R₀,er,e₀]
  let w := fun (a d t x : ℝ) => modeJet 1 G.a G.b G.c G.p d t x*((J.pulse a).val t x)^2/2
  change (∫ t in 0..T, ∫ x in 0..L, w a d t x)=∫ t in 0..S, ∫ x in 0..L, w 0 (d-G.p*a) t x
  have cw : Continuous (Function.uncurry (modeJet 1 G.a G.b G.c G.p d)) := by
    unfold Function.uncurry modeJet jet mix
    fun_prop
  have c : Continuous (fun t => ∫ x in 0..L, w a d t x) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((cw.mul ((J.pulse a).cont.pow 2)).div_const 2) 0 L
  have zero (t : ℝ) (s : t≤a ∨ a+S≤t) : (∫ x in 0..L, w a d t x)=0 := by
    calc
      _ = ∫ _ in 0..L, (0:ℝ) := intervalIntegral.integral_congr
        (fun x hx => by simp [w,J.pulse_zero a t s x hx])
      _ = _ := by simp
  apply integral_translate_window _ _ c hS.le ha endT (fun t ht => zero t (Or.inl ht.2))
    (fun t ht => zero t (Or.inr ht.1))
  intro t ht
  apply intervalIntegral.integral_congr
  intro x hx
  have e (v : ℝ) : jet 1 v G.p d (t+a) x=jet 1 v G.p (d-G.p*a) t x := by
    unfold jet
    congr 2
    ring
  simp only [w,modeJet,e,pulse,translatedField,add_sub_cancel_right,sub_zero]

theorem pulse_excites (hL : 0<L) (hS : 0<S) (G : FrequencyData L k l) (hp : 0<G.p)
    {θ : ℝ} {m : ℕ} (phase : G.a*L=2*θ-m*(2*Real.pi)) (hθ : 0≤θ)
    (hθ' : θ≤2*Real.pi/3) (cap : 2*G.p*S≤Real.pi/6) (cost : linearMomentCost L*(2*S)≤1/4) :
    ∃ d : ℝ, 0<⟪(rotatingWave G d).state hL.le S,J.pulseResponse hL hS 0⟫ := by
  let F := Spectrum.observationResponse hL hS
  obtain ⟨R,e⟩ := J.pulse_rep hL hS F (a:=0) le_rfl
  refine ⟨_,nonzero_second_projection hL hS G hp le_rfl phase hθ hθ' cap cost J.profile
    (fun t ht => J.profile_quiet hL t (by rcases ht with rfl|rfl; exact Or.inl le_rfl; exact Or.inr le_rfl))
    (J.profile_nonzero hL) F _ 0 R ?_⟩
  intro t ht x hx
  rw [e]
  change 3*(J.Y 2).val (t-0) x=3*(J.Y 2).val t x
  rw [sub_zero]

end CompactAiryJet
end KdVFull.Literature.LargeTime
