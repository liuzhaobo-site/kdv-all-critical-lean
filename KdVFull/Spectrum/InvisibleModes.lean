module
public import KdVFull.Spectrum.ReachableComplement
public import KdVFull.Spectrum.NormalizedMode
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
noncomputable section
open KdV KdV.Spectrum Set MeasureTheory Real
open scoped ContDiff Topology RealInnerProductSpace
namespace KdVFull.Spectrum

def rotatingWave {L k l} (F : FrequencyData L k l) (d : ℝ) : InvisibleWave L where
  val := modeJet 0 F.a F.b F.c F.p d
  smooth := mode_smooth _ _ _ _ _
  pde := mode_pde F.ha F.hb F.hc d
  ends t := by
    obtain ⟨a,b,c,e,_⟩ := boundary_jet F d t
    rw [(modeJet_x 0 _ _ _ _ _ _ _).deriv,(modeJet_x 0 _ _ _ _ _ _ _).deriv]
    exact ⟨a,b,c,e⟩

def modeState {L k l} (hL : 0 < L) (F : FrequencyData L k l) (d : ℝ) :=
  (rotatingWave F d).state hL.le 0

theorem modeState_ae {L k l} (hL : 0 < L) (F : FrequencyData L k l) (d : ℝ) :
    ⇑(modeState hL F d) =ᵐ[intervalMeasure L] modeJet 0 F.a F.b F.c F.p d 0 :=
  fieldState_ae hL.le _ (rotatingWave F d).smooth.continuous 0

theorem modeState_mem_unreachable {L k l} (hL : 0 < L) (F : FrequencyData L k l)
    {T : ℝ} (hT : 0 < T) (d : ℝ) : modeState hL F d ∈ unreachable hL.le hT.le := by
  let W := rotatingWave F (d+F.p*T)
  have he : W.state hL.le T = modeState hL F d := by
    apply Lp.ext
    filter_upwards [fieldState_ae hL.le _ W.smooth.continuous T,modeState_ae hL F d] with x hx hy
    refine hx.trans (Eq.trans ?_ hy.symm)
    change modeJet 0 _ _ _ _ _ T x = modeJet 0 _ _ _ _ _ 0 x
    simp only [modeJet,mix,jet,Nat.cast_zero,zero_mul,pow_zero,one_mul,mul_zero,sub_zero,add_zero]
    ring_nf
  exact he ▸ W.mem_unreachable hL hT

/-- A trace of any order of two smooth representatives is fixed by their
agreement as L² elements, even when evaluated at the left endpoint. -/
theorem smooth_trace_of_ae {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : f =ᵐ[intervalMeasure L] g)
    (j : ℕ) : iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  have h := interval_trace_unique hL he hf.continuous.continuousOn hg.continuous.continuousOn
  have h0 : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have nh : f =ᶠ[𝓝[Icc 0 L] 0] g := Filter.eventuallyEq_of_mem self_mem_nhdsWithin h
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) (hf.contDiffAt.of_le (by simp)) h0,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) (hg.contDiffAt.of_le (by simp)) h0]
  exact nh.iteratedDerivWithin_eq (h h0)

private theorem modeSmoothSlice {L k l} (F : FrequencyData L k l) (d : ℝ) :
    ContDiff ℝ ∞ (modeJet 0 F.a F.b F.c F.p d 0) := by
  change ContDiff ℝ ∞ (fun x => modeJet 0 F.a F.b F.c F.p d 0 x)
  simp only [modeJet,mix,jet]
  fun_prop

private theorem fifth_trace {L k l} (F : FrequencyData L k l) :
    iteratedDeriv 5 (modeJet 0 F.a F.b F.c F.p (π/2) 0) 0 = -F.p*vandermonde F := by
  have fifth {r : ℝ} (hr : r-r^3=F.p) : r^5 = r-F.p-F.p*r^2 := by
    linear_combination -(r^2+1)*hr
  rw [modeJet_iterated]
  simp only [modeJet,mix,jet,mul_zero,sub_zero,zero_add,Nat.cast_ofNat]
  rw [show π/2+5*(π/2) = π+2*π by ring,cos_add_two_pi,cos_pi,
    fifth F.ha,fifth F.hb,fifth F.hc]
  unfold vandermonde
  ring

/-- The two real phases generate an actual two-dimensional subspace at every
time. Their second and fifth endpoint jets distinguish the two coordinates. -/
theorem independent_mode_states {L k l} (hL : 0 < L) (F : FrequencyData L k l) :
    LinearIndependent ℝ ![modeState hL F (π/2), modeState hL F 0] := by
  let v := fun d => modeJet 0 F.a F.b F.c F.p d 0
  have j2 (d : ℝ) : iteratedDeriv 2 (v d) 0 = vandermonde F * cos d := by
    rw [show iteratedDeriv 2 (v d) = modeJet 2 F.a F.b F.c F.p d 0 from modeJet_iterated ..]
    exact (boundary_jet F d 0).2.2.2.2.1
  have nonzero (d : ℝ) (n : ℕ) (hd : iteratedDeriv n (v d) 0 ≠ 0) : modeState hL F d ≠ 0 := by
    intro he
    have hv := modeState_ae hL F d
    rw [he] at hv
    have eq := hv.symm.trans (Lp.coeFn_zero ℝ 2 (intervalMeasure L))
    have hj := smooth_trace_of_ae hL (modeSmoothSlice F d) (g := fun _ => 0) contDiff_const eq n
    exact hd (by simpa [v] using hj)
  rw [linearIndependent_fin2]
  change modeState hL F 0 ≠ 0 ∧ ∀ a : ℝ, a • modeState hL F 0 ≠ modeState hL F (π/2)
  refine ⟨nonzero 0 2 (by rw [j2,cos_zero,mul_one]; exact (vandermonde_pos F).ne'),?_⟩
  intro a he
  have eq : (fun x => a*v 0 x) =ᵐ[intervalMeasure L] v (π/2) := by
    filter_upwards [Lp.coeFn_smul a (modeState hL F 0),modeState_ae hL F 0,modeState_ae hL F (π/2)]
      with x hx hy hz
    rw [he] at hx
    change (modeState hL F (π/2)) x = a*(modeState hL F 0) x at hx
    exact (congrArg (a*·) hy).symm.trans (hx.symm.trans hz)
  have hj := smooth_trace_of_ae hL (contDiff_const.mul (modeSmoothSlice F 0)) (modeSmoothSlice F _) eq 2
  change iteratedDeriv 2 (fun x => a * v 0 x) 0 = iteratedDeriv 2 (v (π/2)) 0 at hj
  rw [iteratedDeriv_const_mul_field,j2,j2,cos_zero,cos_pi_div_two,mul_one,mul_zero] at hj
  have ha := (mul_eq_zero.mp hj).resolve_right (vandermonde_pos F).ne'
  rw [ha,zero_smul] at he
  have fifth_ne : iteratedDeriv 5 (v (π/2)) 0 ≠ 0 := by
    rw [show iteratedDeriv 5 (v (π/2)) 0 = _ from fifth_trace F]
    exact mul_ne_zero (neg_ne_zero.mpr F.hp) (vandermonde_pos F).ne'
  exact nonzero (π/2) 5 fifth_ne he.symm

theorem rotating_plane {L k l} (hL : 0 < L) (F : FrequencyData L k l) {T : ℝ} (hT : 0 < T) :
    ∃ V : Submodule ℝ (IntervalL2 L), V ≤ unreachable hL.le hT.le ∧ Module.finrank ℝ V = 2 := by
  let f : Fin 2 → IntervalL2 L := ![modeState hL F (π/2),modeState hL F 0]
  refine ⟨Submodule.span ℝ (range f),Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    fin_cases i <;> exact modeState_mem_unreachable hL F hT _
  · simpa using finrank_span_eq_card (independent_mode_states hL F)

end KdVFull.Spectrum
