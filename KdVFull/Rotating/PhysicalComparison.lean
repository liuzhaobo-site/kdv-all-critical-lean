module
public import KdVFull.Rotating.PhysicalRate
public import KdVFull.Rotating.PhysicalEndpoints
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Real Set MeasureTheory KdV.Spectrum KdV.Estimates KdVFull.Lift
namespace KdVFull.Rotating
variable {L T S : ℝ} {k l : ℕ}

structure LaxCylinder (L T : ℝ) where
  length_pos : 0 < L
  source : KdV.Lift.CylinderSource L T
  field : KdV.Moment.ClassicalField L
  positive : ∀ s ∈ Icc 0 T, ∀ z ∈ Icc 0 L, 1/2 < field.val s z
  pair : ∀ s ∈ Icc 0 T, ∀ z ∈ Icc 0 L,
    field.dxx s z = -(source.y s z/6)*field.val s z ∧
    field.dt s z = (source.y₁ s z/6)*field.val s z-(1+2*(source.y s z/6))*field.dx s z
  right : ∀ s ∈ Icc 0 T, source.y s L = 0

namespace LaxCylinder
variable (C : LaxCylinder L T)

def slice (s : ℝ) (hs : s ∈ Icc 0 T) : LaxSliceData L T s :=
  ⟨C.length_pos,hs,C.source,C.field,C.positive s hs,C.pair s hs,C.right s hs⟩

def energy (s : ℝ) := spatialH2 L (fun z => C.field.val s z-1) (C.field.dx s) (C.field.dxx s)

theorem physical_monotone (G : FrequencyData L k l) (hp : 0 < G.p) {θ E : ℝ} {m : ℕ}
    (phase : G.a*L = 2*θ-m*(2*π)) (hθ : 0 ≤ θ) (hθ' : θ ≤ 2*π/3)
    (hTS : T ≤ S) (cap : 2*G.p*S ≤ π/6)
    (hE : ∀ s ∈ Icc 0 T, C.energy s ≤ E) (e₁ : E ≤ 1) (hsup : 6*(supFactor L*E) ≤ 1/5)
    (sm₁ : let K := sliceConstant G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
      (modeConstant K+2*traceConstant K)*E+bulkConstant L K*(2*S) ≤ 1/16)
    (sm₂ : traceConstant (sliceConstant G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹)*E ≤ S/32) :
    MonotoneOn (physicalMoment G (π/2-(G.p*S+θ)) (G.p*KdVFull.Spectrum.vandermonde G)⁻¹ S
      C.field.val) (Icc 0 T) := by
  let d := π/2-(G.p*S+θ)
  let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
  let K := sliceConstant G A
  have K₀ : 0 ≤ K := zero_le_one.trans (constant_bounds G A).1
  have c₀ : 0 ≤ bulkConstant L K := by have := C.length_pos; unfold bulkConstant; positivity
  let J := physicalMoment G d A S C.field.val
  have diff (s : ℝ) (hs : s ∈ Icc 0 T) : ∃ r : ℝ, 0 ≤ r ∧ HasDerivWithinAt J r (Icc 0 T) s := by
    let D := C.slice s hs
    have hS : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans hTS⟩
    obtain ⟨_,_,_,hk',hk₀,hk₁⟩ := weight_bounds hp hS cap hθ hθ'
    rw [(kappa_derivative S s hp).deriv] at hk'
    have hk : 0 ≤ kappa G.p S s := by linarith only [hk₀,hs.1,hs.2,hTS]
    have signs := wave_sandwich G hp hS phase hθ hθ' cap
    have hsm₁ : (modeConstant K+2*traceConstant K)*E+bulkConstant L K*kappa G.p S s ≤ 1/16 :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk₁ c₀)).trans sm₁
    have hsm₂ : traceConstant K*E ≤ kappa G.p S s/16 := by linarith only [sm₂,hk₀]
    have lower := D.physical_rate_lower G d A S E (hE s hs) e₁ hsup hk hk' signs hsm₁ hsm₂
    refine ⟨D.rate G d A S,?_,D.physical_derivative G d A S hp C.positive⟩
    exact (show 0 ≤ D.radius^2/8+kappa G.p S s*((D.h.v s 0)^2+(D.h.v s L)^2)/8 by positivity).trans lower
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
  · intro s hs
    exact (diff s hs).choose_spec.2.continuousWithinAt
  · intro s hs
    exact ((diff s (interior_subset hs)).choose_spec.2.mono interior_subset).differentiableWithinAt
  · intro s hs
    obtain ⟨r,hr,dr⟩ := diff s (interior_subset hs)
    rw [(dr.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    exact hr


/-- The endpoint coefficient only depends on the interval and the normalized
mode. It is multiplied by the terminal spatial H² bound of the anchored lift. -/
def terminalCoefficient (G : FrequencyData L k l) (A : ℝ) :=
  let M := endpointConstant G A
  (11*M+5*(M+M*(6*L))+M*(6*L)^2)*supFactor L*L

theorem endpoint_comparison (G : FrequencyData L k l) (hp : 0 < G.p) {θ E ρ : ℝ} {m : ℕ}
    (phase : G.a*L = 2*θ-m*(2*π)) (hθ : 0 ≤ θ) (hθ' : θ ≤ 2*π/3)
    (hT : 0 < T) (hTS : T ≤ S) (cap : 2*G.p*S ≤ π/6)
    (hE : ∀ s ∈ Icc 0 T, C.energy s ≤ E) (e₁ : E ≤ 1) (hsup : 6*(supFactor L*E) ≤ 1/5)
    (sm₁ : let K := sliceConstant G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
      (modeConstant K+2*traceConstant K)*E+bulkConstant L K*(2*S) ≤ 1/16)
    (sm₂ : traceConstant (sliceConstant G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹)*E ≤ S/32)
    (hr : 0 ≤ ρ) (ψ : ℝ → ℝ) (cψ : Continuous ψ)
    (y₀ : ∀ x ∈ Icc 0 L, C.source.y 0 x = ρ*ψ x)
    (proj : (∫ x in 0..L, wave G (π/2-(G.p*S+θ)) (G.p*KdVFull.Spectrum.vandermonde G)⁻¹ 0 0 x*ψ x) = 1)
    (sm₃ : let M := endpointConstant G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
      (2+6*L)*M*(supFactor L*E) ≤ S/2)
    (sm₄ : let M := endpointConstant G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
      (M/3+4*M*L/3)*(supFactor L*E)*(∫ z in 0..L, |ψ z|) ≤ 1/12) :
    ρ/4 ≤ terminalCoefficient G (G.p*KdVFull.Spectrum.vandermonde G)⁻¹ * C.energy T := by
  let d := π/2-(G.p*S+θ)
  let A := (G.p*KdVFull.Spectrum.vandermonde G)⁻¹
  let M := endpointConstant G A
  let J := physicalMoment G d A S C.field.val
  have t₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have tT : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have s₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hT.le.trans hTS⟩
  obtain ⟨_,_,mean,_,hk,_⟩ := weight_bounds hp s₀ cap hθ hθ'
  have hm : 0 ≤ ∫ z in 0..L, wave G d A 0 0 z := by
    simp_rw [show wave G d A 0 0 = KdVFull.Spectrum.phaseWeight G θ (G.p*(0+S)) from funext (wave_as_phase G θ S 0)]
    rw [(KdVFull.Spectrum.normalized_traces G θ _ m phase).2.2]
    unfold kappa at mean
    convert mean using 1
    ring
  have hk₀ : 0 ≤ kappa G.p S 0 := by linarith only [hk,hT,hTS]
  have hδ : supFactor L*E ≤ 1 := by linarith only [hsup]
  have hsmall : (2+6*L)*M*(supFactor L*E) ≤ kappa G.p S 0 := sm₃.trans hk
  have init := (C.slice 0 t₀).physical_projected_lower G d A S E (hE 0 t₀) hδ hk₀ hsmall hm
    (fun z => ρ*ψ z) (continuous_const.mul cψ) y₀
  have pr : (∫ x in 0..L, wave G d A 0 0 x*(ρ*ψ x)) = ρ := by
    simp_rw [show ∀ x, wave G d A 0 0 x*(ρ*ψ x)=ρ*(wave G d A 0 0 x*ψ x) from fun x => by ring]
    rw [intervalIntegral.integral_const_mul,proj,mul_one]
  have ab : (∫ x in 0..L, |ρ*ψ x|) = ρ*∫ x in 0..L, |ψ x| := by
    simp only [abs_mul,abs_of_nonneg hr,intervalIntegral.integral_const_mul]
  change (1/3)*(∫ x in 0..L, wave G d A 0 0 x*(ρ*ψ x))-
    (M/3+4*M*L/3)*(supFactor L*E)*(∫ z in 0..L, |ρ*ψ z|) ≤ J 0 at init
  rw [pr,ab] at init
  have lower : ρ/4 ≤ J 0 := by
    have sz : (M/3+4*M*L/3)*(supFactor L*E)*(∫ z in 0..L, |ψ z|) ≤ 1/12 := sm₄
    linarith only [init,mul_le_mul_of_nonneg_right sz hr]
  have mono := C.physical_monotone G hp phase hθ hθ' hTS cap hE e₁ hsup sm₁ sm₂
  have hL := C.length_pos
  have hs : 0 ≤ supFactor L := by unfold supFactor; positivity
  have hδT := (mul_le_mul_of_nonneg_left (hE T tT) hs).trans hδ
  have upper := (C.slice T tT).physical_upper G d A S (C.energy T) le_rfl hδT
  refine ((lower.trans (mono t₀ tT hT.le)).trans (le_abs_self (J T))).trans (upper.trans_eq ?_)
  dsimp only [terminalCoefficient]
  ring

end LaxCylinder
end KdVFull.Rotating
