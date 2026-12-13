module
public import KdVFull.Linear.ClassicalGenerators
public import KdV.Control.NguyenSolution
public import KdV.Control.NonlinearNeumann

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
open Set MeasureTheory KdV
namespace KdVFull.Linear

/-- Uniform linear energy solver for arbitrary real initial state, right
Neumann control and L¹-time / L²-space forcing, at every positive length. -/
theorem rough_forced_solver {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hT₁ : T ≤ 1) :
    ∃ F : LinearInput L T →L[ℝ] EnergyBanach hL.le hT.le,
      ‖F‖ ≤ 3*(2+Real.sqrt ((16+6*L)/3)) ∧ ∀ d, flattenProfile hT.le (F d).val.1 0 = d.1.1 ∧
        ForcedWeak L T d.1 d.2 (flattenProfile hT.le (F d).val.1) :=
  (classical_generators hL hT).boundedSolver hL hT hT₁

/-- Small real L² data have a Nguyen solution on every positive length.
Both the size threshold and energy bound are uniform in 0<T≤1. -/
theorem small_nguyen_exists {L : ℝ} (hL : 0 < L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {T : ℝ} (hT : 0 < T), T ≤ 1 →
      ∀ d : NeumannData L T, ‖d‖ ≤ δ →
      ∃ Y : EnergyBanach hL.le hT.le, ‖Y‖ ≤ C*‖d‖ ∧
        EnergySolution L T d.1 d.2 (flattenProfile hT.le Y.val.1) ∧
        NguyenSolution d (flattenProfile hT.le Y.val.1) := by
  let K := 3*(2+Real.sqrt ((16+6*L)/3))
  have hK : 0 < K := by dsimp [K]; positivity
  let M := K*Real.sqrt L
  have hM : 0 ≤ M := mul_nonneg hK.le (Real.sqrt_nonneg _)
  let r := 1/(4*(M+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have mr : M*r ≤ 1/4 := by
    change M*(1/(4*(M+1))) ≤ 1/4
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<4)]; field_simp; linarith
  refine ⟨r/(2*(K+1)),2*K,by positivity,by positivity,?_⟩
  intro T hT hT₁ d hd
  obtain ⟨F,hF,hw⟩ := rough_forced_solver hL hT hT₁
  let S := F.comp (ContinuousLinearMap.inr ℝ _ _)
  let H := EnergyBanach hL.le hT.le
  let B : H →L[ℝ] H →L[ℝ] H := ((-S).postcomp H).comp (energyProductCLM hL.le hT.le)
  have e (u v : H) : B u v = F (0,-energyProductCLM hL.le hT.le u v) := by
    change -(F (0,energyProductCLM hL.le hT.le u v)) = _
    rw [← map_neg]; simp
  have bound (y : LinearInput L T) : ‖F y‖ ≤ K*‖y‖ :=
    (F.le_opNorm y).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have bnd : ‖B‖ ≤ M := by
    apply B.opNorm_le_bound₂ hM
    intro u v
    rw [e]
    have z := bound (0,-energyProductCLM hL.le hT.le u v)
    simp only [Prod.norm_def,norm_zero,norm_neg,max_eq_right (norm_nonneg _)] at z
    calc
      _ ≤ _ := z
      _ ≤ K*(Real.sqrt L*‖u‖*‖v‖) := mul_le_mul_of_nonneg_left (energyProductCLM_bound hL.le hT.le u v) hK.le
      _ = _ := by dsimp [M]; ring
  let D := F (d,0)
  have data : ‖D‖ ≤ K*‖d‖ := by
    have hh := bound (d,0)
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at hh
    exact hh
  have small : ‖D‖ ≤ r/2 := by
    have hd' := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp hd
    nlinarith only [hd',data,norm_nonneg d]
  have br : ‖B‖*r ≤ 1/4 := (mul_le_mul_of_nonneg_right bnd hr.le).trans mr
  obtain ⟨Y,hy,eq⟩ := exists_quadratic_solution B D hr.le small br
  have z : (0:H) = 0+B 0 0 := by rw [map_zero,add_zero]
  have yb := stable_quadratic_solution B eq.symm z (by simpa only [norm_zero,add_zero] using
    ((mul_le_mul_of_nonneg_left hy (norm_nonneg B)).trans (br.trans (by norm_num : (1/4:ℝ) ≤ 1/2))))
  simp only [sub_zero] at yb
  let q := -(energyProductCLM hL.le hT.le Y Y)
  have yf : F (d,q) = Y := by
    rw [show (d,q) = (d,0)+(0,q) by rw [Prod.mk_add_mk,add_zero,zero_add], map_add,← e]
    exact eq
  have hyw := hw (d,q)
  rw [yf] at hyw
  have ey : EnergySolution L T d.1 d.2 (flattenProfile hT.le Y.val.1) := by
    refine ⟨(Y.val.1.continuous.comp continuous_projIcc).continuousOn,hyw.1,
      profile_memLp hT.le _,Y.val.2,Lp.memLp _,(energyPair_iff hL.le hT.le Y.val).mp Y.property,?_⟩
    exact (forcedWeak_neg_product hL.le hT.le d Y).mp hyw.2
  exact ⟨Y,by linarith only [yb,data],ey,ey.nguyen hL⟩

end KdVFull.Linear
