module
public import KdVFull.Spectrum.ObservationMollifier
public import KdVFull.Spectrum.ObservationLoopJet

@[expose] public section
noncomputable section
open Set MeasureTheory KdV KdVFull.Linear
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Spectrum

private theorem inner_average {L S : ℝ} {k : ℝ → ℝ} (ck : Continuous k)
    {y : ℝ → IntervalL2 L} (cy : Continuous y) (v : IntervalL2 L) (t : ℝ) :
    ⟪v,loopAverage S k y t⟫=∫ s,k (t-s)*⟪v,y s⟫ ∂intervalMeasure S := by
  have c : Continuous (fun s => k (t-s) • y s) := (ck.comp (continuous_const.sub continuous_id)).smul cy
  have i := (segment_memLp (T := S) 2 c).integrable (by norm_num)
  rw [← innerSL_apply_apply (𝕜 := ℝ),loopAverage,← (innerSL ℝ v).integral_comp_comm i]
  simp only [innerSL_apply_apply,real_inner_smul_right]

private theorem average_graph {L S : ℝ} (hL : 0<L) (hS : 0<S) {u : IntervalL2 S}
    {y : ℝ → IntervalL2 L} (cy : Continuous y) (y₀ : y 0=0) (yS : y S=0)
    (H : ForcedWeak L S (0,u) 0 y) {k : ℝ → ℝ} (ck : ContDiff ℝ ∞ k) (t : ℝ) :
    OperatorGraph L (loopAverage S k y t-loopAverage S k u t • shapeState L)
      (-loopAverage S (deriv k) y t-loopAverage S k u t • slopeState L) := by
  apply graph_of_port hL
  intro χ W
  let p := fun s => k (t-s)
  let q := fun s => deriv k (t-s)
  let A := fun s => ⟪W.state,y s⟫
  let C := fun s => ⟪testState χ,y s⟫
  have cp : ContDiff ℝ ∞ p := ck.comp (contDiff_const.sub contDiff_id)
  have cq : Continuous q := (contDiff_infty_iff_deriv.mp ck).2.continuous.comp (continuous_const.sub continuous_id)
  have dp (s : ℝ) : deriv p s= -q s := deriv_comp_const_sub ..
  have E := loop_port_test hL hS cy.continuousOn y₀ yS H W cp
  have iA : Integrable (fun s => p s*A s) (intervalMeasure S) :=
    (segment_memLp (T := S) 2 (cp.continuous.mul (continuous_const.inner cy))).integrable (by norm_num)
  have iC : Integrable (fun s => p s*C s) (intervalMeasure S) :=
    (segment_memLp (T := S) 2 (cp.continuous.mul (continuous_const.inner cy))).integrable (by norm_num)
  have iD : Integrable (fun s => q s*A s) (intervalMeasure S) :=
    (segment_memLp (T := S) 2 (cq.mul (continuous_const.inner cy))).integrable (by norm_num)
  have iU : Integrable (fun s => p s*u s) (intervalMeasure S) :=
    (segment_memLp (T := S) 2 cp.continuous).integrable_mul (Lp.memLp u)
  have i0 : Integrable (fun s => p s*u s*W.p L) (intervalMeasure S) := iU.mul_const _
  have E' : (∫ s,((p s*u s*W.p L+p s*A s)-p s*C s)-q s*A s ∂intervalMeasure S)=0 := by
    refine (integral_congr_ae ?_).trans E
    apply ae_of_all
    intro s
    dsimp only
    rw [dp]
    dsimp [A,C]
    ring
  rw [integral_sub (f := fun s => (p s*u s*W.p L+p s*A s)-p s*C s) (g := fun s => q s*A s) ((i0.add iA).sub iC) iD,
    integral_sub (f := fun s => p s*u s*W.p L+p s*A s) (g := fun s => p s*C s) (i0.add iA) iC,
    integral_add (f := fun s => p s*u s*W.p L) (g := fun s => p s*A s) i0 iA,
    integral_mul_const] at E'
  rw [inner_average (contDiff_infty_iff_deriv.mp ck).2.continuous cy,
    inner_average ck.continuous cy,inner_average ck.continuous cy]
  change (∫ s,q s*A s ∂intervalMeasure S)=(∫ s,p s*u s ∂intervalMeasure S)*W.p L+
    (∫ s,p s*A s ∂intervalMeasure S)-(∫ s,p s*C s ∂intervalMeasure S)
  linarith only [E']

/-- Every positive length and every positive time admit a nonzero return.
Its complete time jet lies in the physical inhomogeneous spatial graph,
and vanishes on common time collars at both ends. -/
theorem smooth_return_graph {L T : ℝ} (hL : 0<L) (hT : 0<T) : Nonempty (ReturnGraphJet L T) := by
  let S := T/3
  have hS : 0<S := by dsimp [S]; positivity
  obtain ⟨u,Y,y₀,H,yS,hn⟩ := short_weak_return hL hS
  let y := energyCurve Y
  have cy := energyCurve_continuous Y
  obtain ⟨b,rS,nz⟩ := return_mollifier hS cy hn
  let K := kernelJet (b.normed volume)
  have reg := kernelJet_regular (b.contDiff_normed (μ := volume)) (b.hasCompactSupport_normed (μ := volume))
  let z := fun n t => loopAverage S (K n) y (t-S)
  let g := fun n t => loopAverage S (K n) u (t-S)
  have dy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℝ → E) (hi : Integrable f (intervalMeasure S)) (n : ℕ) (t : ℝ) :
      HasDerivAt (fun s => loopAverage S (K n) f (s-S)) (loopAverage S (K (n+1)) f (t-S)) t := by
    rw [show K (n+1)=deriv (K n) by simp [K,kernelJet]]
    simpa only [Function.comp_def,id_eq,smul_eq_mul,one_smul,mul_one,one_mul,K] using
      (loopAverage_deriv (reg n).1 (reg n).2.1 hi (t-S)).scomp t ((hasDerivAt_id t).sub_const S)
  refine ⟨⟨z,g,dy y ((segment_memLp (T := S) 2 cy).integrable (by norm_num)),
    dy (⇑u) ((Lp.memLp u).integrable (by norm_num)),fun n t => average_graph hL hS cy y₀ yS H (reg n).1 (t-S),
    ⟨S/2,half_pos hS,?_⟩,?_⟩⟩
  · intro n t ht
    have zero (s : ℝ) (hs : s∈Ioo 0 S) : K n (t-S-s)=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hit := (reg n).2.2 hm
      rw [b.tsupport_normed_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hit
      rcases ht with ht|ht
      · linarith [hit.1,hs.1]
      · dsimp [S] at *; linarith [hit.2,hs.2]
    constructor <;> apply integral_eq_zero_of_ae <;>
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs <;>
      simp only [zero s hs,zero_smul,Pi.zero_apply]
  · refine ⟨S+S/4,⟨by positivity,by dsimp [S]; linarith⟩,?_⟩
    simpa only [z,add_sub_cancel_left,K,kernelJet] using nz

end KdVFull.Spectrum
