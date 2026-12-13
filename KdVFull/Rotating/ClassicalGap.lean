module
public import KdVFull.Rotating.PhysicalComparison
public import KdVFull.Lift.DataLift
public import KdV.Paper.ModeData

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV KdV.Spectrum KdV.Estimates KdVFull.Lift
open scoped ContDiff
namespace KdVFull.Rotating

private theorem small_linear (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ e ∈ Icc 0 δ, a*e ≤ b := by
  have hp : 0 < 1+|a| := by positivity
  refine ⟨b/(1+|a|),div_pos hb hp,?_⟩
  intro e he
  have H := (le_div_iff₀ hp).mp he.2
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self a) he.1,H,he.1]

private theorem state_nonzero {L : ℝ} (hL : 0 < L) (ψ : SmoothInput L) (v : ℝ → ℝ)
    (proj : (∫ x in 0..L, ψ x*v x) = 1) : testState ψ ≠ 0 := by
  intro h
  have ae := (smooth_memLp ψ).coeFn_toLp.symm
  change ⇑ψ =ᵐ[intervalMeasure L] ⇑(testState ψ) at ae
  rw [h] at ae
  have H := ae.trans (Lp.coeFn_zero ..)
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at proj
  have z : (∫ x in Ioo 0 L, ψ x*v x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [H] with x hx
    simp [hx]
  linarith only [proj,z]

/-- For every strict representation, one smooth ray, one positive time and
one positive data radius work for every shorter smooth Dirichlet trajectory. -/
theorem strict_classical_gap {k l : ℕ} (hl : 0 < l) (hkl : l < k) :
    let L := length k l
    ∃ S δ c : ℝ, 0 < S ∧ S ≤ 1 ∧ 0 < δ ∧ 0 < c ∧ ∃ ψ : SmoothInput L, testState ψ ≠ 0 ∧
      ∀ {T ρ : ℝ}, 0 < T → T ≤ S → 0 ≤ ρ → ∀ Y : KdV.Lift.CylinderSource L T,
        (∀ t ∈ Icc 0 T, Y.y t L = 0) → (∀ x ∈ Icc 0 L, Y.y 0 x = ρ*ψ x) →
        spatialL2 L (Y.y 0)+spatialL2 T (fun t => Y.y₁ t L) ≤ δ →
        c*ρ ≤ spatialL2 L (Y.y T) := by
  let L := length k l
  have hL : 0 < L := length_pos (hl.trans hkl)
  obtain ⟨G,hp⟩ := KdVFull.Spectrum.strictFrequencies hl hkl
  obtain ⟨θ,m,hθ,ph⟩ := KdVFull.Spectrum.half_phase (2*k+l)
  have phase := G.phaseA.trans ph
  have θb : 0 ≤ θ ∧ θ ≤ 2*π/3 := by
    rcases hθ with rfl | rfl | rfl <;> constructor <;> linarith only [pi_pos]
  let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
  let K := sliceConstant G A
  let M := endpointConstant G A
  let B := bulkConstant L K
  obtain ⟨s₁,ps₁,bs₁⟩ := small_linear (2*G.p) (show 0 < π/6 by positivity)
  obtain ⟨s₂,ps₂,bs₂⟩ := small_linear (2*B) (show (0:ℝ)<1/32 by norm_num)
  let S := min 1 (min s₁ s₂)
  have ps : 0 < S := lt_min zero_lt_one (lt_min ps₁ ps₂)
  have short : S ≤ 1 := min_le_left .. 
  have cap := bs₁ S ⟨ps.le,(min_le_right ..).trans (min_le_left ..)⟩
  have hBK : B*(2*S) ≤ 1/32 := by
    linarith only [bs₂ S ⟨ps.le,(min_le_right ..).trans (min_le_right ..)⟩]
  let d := π/2-(G.p*S+θ)
  let v := wave G d A 0 0
  have eqv : v = KdVFull.Spectrum.phaseWeight G θ (G.p*(0+S)) := funext (wave_as_phase G θ S 0)
  have smooth : ContDiff ℝ 2 v := by unfold v wave modeJet mix jet; fun_prop
  have curve : 0 < iteratedDeriv 2 v 0 := by
    rw [eqv,(KdVFull.Spectrum.normalized_traces G θ _ m phase).1,zero_add]
    apply div_pos _ hp
    apply sin_pos_of_pos_of_lt_pi
    · linarith only [θb.1,mul_pos hp ps]
    · linarith only [cap,θb.2,pi_pos]
  obtain ⟨φ,cf,hc,hs,proj,_⟩ := KdVFull.Spectrum.normalized_direction_of_curvature hL smooth curve.ne'
  let ψ : SmoothInput L := ⟨φ,cf,hc,hs⟩
  have nz := state_nonzero hL ψ v proj
  have proj' : (∫ z in 0..L, v z*ψ z) = 1 :=
    (intervalIntegral.integral_congr (fun z _ => mul_comm (v z) (φ z))).trans proj
  obtain ⟨r,C,D,pr,pC,pD,lift⟩ := backward_lift_from_data hL
  obtain ⟨a,pa,ba⟩ := small_linear (6*supFactor L) (show (0:ℝ)<1/5 by norm_num)
  obtain ⟨b,pb,bb⟩ := small_linear (modeConstant K+2*traceConstant K) (show (0:ℝ)<1/32 by norm_num)
  obtain ⟨e,pe,be⟩ := small_linear (traceConstant K) (show 0<S/32 by positivity)
  obtain ⟨f,pf,bf⟩ := small_linear ((2+6*L)*M*supFactor L) (show 0<S/2 by positivity)
  obtain ⟨g,pg,bg⟩ := small_linear ((M/3+4*M*L/3)*supFactor L*(∫ z in 0..L, |ψ z|))
    (show (0:ℝ)<1/12 by norm_num)
  let E := min 1 (min a (min b (min e (min f g))))
  have ep : 0 < E := lt_min zero_lt_one (lt_min pa (lt_min pb (lt_min pe (lt_min pf pg))))
  have e₁ : E ≤ 1 := min_le_left ..
  have rest : E ≤ min a (min b (min e (min f g))) := min_le_right ..
  obtain ⟨ea,eb,ee,ef,eg⟩ := (show E ≤ a ∧ E ≤ b ∧ E ≤ e ∧ E ≤ f ∧ E ≤ g by simpa [le_min_iff] using rest)
  let δ := min r (E/C)
  have pd : 0 < δ := lt_min pr (div_pos ep pC)
  let Q := LaxCylinder.terminalCoefficient G A
  let Z := 1+|Q| *D
  have zp : 0 < Z := by dsimp [Z]; positivity
  refine ⟨S,δ,1/(4*Z),ps,short,pd,by positivity,ψ,nz,?_⟩
  intro T ρ hT hTS hρ Y right init he
  let ε := spatialL2 L (Y.y 0)+spatialL2 T (fun s => Y.y₁ s L)
  obtain ⟨F,pair,_,_,hF,ht⟩ := lift hT (hTS.trans short) Y right ε rfl (he.trans (min_le_left ..))
  let U : LaxCylinder L T := ⟨hL,Y,F,fun s hs' => (hF s hs').1,pair,right⟩
  have hUE (s : ℝ) (hs' : s ∈ Icc 0 T) : U.energy s ≤ E := by
    apply (hF s hs').2.trans
    have z := (le_div_iff₀ pC).mp (he.trans (min_le_right ..))
    linarith only [z]
  have hsup : 6*(supFactor L*E) ≤ 1/5 := by linarith only [ba E ⟨ep.le,ea⟩]
  have sm₁ : (modeConstant K+2*traceConstant K)*E+B*(2*S) ≤ 1/16 := by
    linarith only [bb E ⟨ep.le,eb⟩,hBK]
  have sm₃ : (2+6*L)*M*(supFactor L*E) ≤ S/2 := by linarith only [bf E ⟨ep.le,ef⟩]
  have sm₄ : (M/3+4*M*L/3)*(supFactor L*E)*(∫ z in 0..L, |ψ z|) ≤ 1/12 := by
    linarith only [bg E ⟨ep.le,eg⟩]
  have gap := U.endpoint_comparison G hp phase θb.1 θb.2 hT hTS cap hUE e₁ hsup sm₁
    (be E ⟨ep.le,ee⟩) hρ ψ cf.continuous init proj' sm₃ sm₄
  have f₀ : 0 ≤ U.energy T := sqrt_nonneg _
  have y₀ : 0 ≤ spatialL2 L (Y.y T) := sqrt_nonneg _
  have rate : ρ/4 ≤ Z*spatialL2 L (Y.y T) := calc
    _ ≤ Q*U.energy T := gap
    _ ≤ |Q| *(D*spatialL2 L (Y.y T)) := mul_le_mul (le_abs_self Q) ht f₀ (abs_nonneg _)
    _ ≤ _ := by dsimp [Z]; linarith only [y₀]
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (show 0 < 4*Z by positivity)]
  linarith only [rate]

end KdVFull.Rotating
