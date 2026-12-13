module

public import KdV.Control.WeakLimit
public import KdV.Control.EnergyTimeRegularity
public import KdV.Operator.SobolevDomain
public import KdVFull.Spectrum.StrictModes

@[expose] public section
noncomputable section
open MeasureTheory Set KdV
open scoped ContDiff RealInnerProductSpace
namespace KdVFull.Spectrum

/-- The reachable set of the linear Neumann problem, with the equation and
the boundary input imposed by the energy weak formulation. -/
def linearReachable {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : Set (IntervalL2 L) :=
  {z | ∃ u : IntervalL2 T, ∃ Y : EnergyBanach hL hT,
    energyCurve Y 0 = 0 ∧ ForcedWeak L T (0,u) 0 (energyCurve Y) ∧ energyCurve Y T = z}

def unreachable {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : Submodule ℝ (IntervalL2 L) :=
  (Submodule.span ℝ (linearReachable hL hT))ᗮ

/-- Smooth adjoint solution with no boundary observation, including the
right derivative where the Neumann control acts. -/
structure InvisibleWave (L : ℝ) where
  val : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry val)
  pde : ∀ t x, deriv (fun s => val s x) t + deriv (val t) x + iteratedDeriv 3 (val t) x = 0
  ends : ∀ t, val t 0 = 0 ∧ val t L = 0 ∧ deriv (val t) 0 = 0 ∧ deriv (val t) L = 0

def InvisibleWave.state {L : ℝ} (W : InvisibleWave L) (hL : 0 ≤ L) :=
  fieldState hL W.val W.smooth.continuous

private def weighted {L : ℝ} (W : InvisibleWave L) (a : ℝ → ℝ) (z : ℝ × ℝ) :=
  a z.1 * W.val z.1 z.2

private theorem weighted_dx {L : ℝ} (W : InvisibleWave L) (hL : 0 < L) (a : ℝ → ℝ)
    (n : ℕ) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    dxField L n (weighted W a) t x = a t * iteratedDeriv n (W.val t) x := by
  have sc : ContDiff ℝ ∞ (W.val t) := W.smooth.comp (contDiff_const.prodMk contDiff_id)
  change iteratedDerivWithin n (fun s => a t * W.val t s) (Icc 0 L) x = _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
    (contDiffAt_const.mul (sc.contDiffAt.of_le (by simp))) hx,iteratedDeriv_const_mul_field]

private theorem weighted_test {L T : ℝ} (W : InvisibleWave L) (hL : 0 < L)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (haT : a T = 0) :
    AdjointTest L T (weighted W a) := by
  refine ⟨(((ha.comp contDiff_fst).mul W.smooth).of_le (by simp)).contDiffOn,
    fun x _ => by simp [weighted,haT],?_⟩
  intro t _
  obtain ⟨v0,vL,x0,_⟩ := W.ends t
  exact ⟨by simp [weighted,v0],by simp [weighted,vL],by
    rw [weighted_dx W hL a 1 t (left_mem_Icc.mpr hL.le),iteratedDeriv_one,x0,mul_zero]⟩

private theorem weighted_rate {L T : ℝ} (W : InvisibleWave L) (hL : 0 < L) (hT : 0 < T)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 L) :
    dtField T (weighted W a) t x + dxField L 1 (weighted W a) t x +
      dxField L 3 (weighted W a) t x = deriv a t * W.val t x := by
  have st : ContDiff ℝ ∞ (fun s => W.val s x) := W.smooth.comp (contDiff_id.prodMk contDiff_const)
  have dt := (((ha.differentiable (by simp) t).hasDerivAt.mul
    (st.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht))
  change derivWithin (fun s => a s * W.val s x) (Icc 0 T) t = _ at dt
  change derivWithin (fun s => a s * W.val s x) (Icc 0 T) t + _ + _ = _
  rw [dt,weighted_dx W hL a 1 t hx,weighted_dx W hL a 3 t hx,iteratedDeriv_one]
  linear_combination a t * W.pde t x

/-- Pairing with an invisible adjoint wave vanishes even at the terminal
time, for every continuous weak trajectory starting at zero and every
L² boundary control. No range theorem or uniqueness assumption is needed. -/
theorem weak_invisible_moment {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W : InvisibleWave L) {y : ℝ → IntervalL2 L} (hy : ContinuousOn y (Icc 0 T))
    {u : IntervalL2 T} (H : ForcedWeak L T (0,u) 0 y) :
    ∀ t ∈ Icc 0 T, ⟪W.state hL.le t,y t⟫ = 0 := by
  let m := fun t => ⟪W.state hL.le t,y t⟫
  have cm : ContinuousOn m (Icc 0 T) :=
    (fieldState_continuous hL.le W.val W.smooth.continuous).continuousOn.inner hy
  have hm : MemLp m 2 (intervalMeasure T) := continuousOn_interval_memLp cm
  have test (g : SmoothInput T) : (∫ t,g t*m t ∂intervalMeasure T) = 0 := by
    let a := fun t => ∫ s in T..t, g s
    have da (t : ℝ) : HasDerivAt a (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (g.contDiff.continuous.intervalIntegrable T t)
        g.contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter g.contDiff.continuous.continuousAt
    have de : deriv a = g := funext fun t => (da t).deriv
    have ca : ContDiff ℝ ∞ a := contDiff_infty_iff_deriv.mpr
      ⟨fun t => (da t).differentiableAt,de ▸ g.contDiff⟩
    have J := H (weighted W a) (weighted_test W hL ca (by simp [a]))
    have ini : (∫ x,(0 : IntervalL2 L) x*weighted W a (0,x) ∂intervalMeasure L) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
      change (0 : IntervalL2 L) x = 0 at hx
      exact mul_eq_zero.mpr (Or.inl hx)
    have bd : (∫ t,u t*dxField L 1 (weighted W a) t L ∂intervalMeasure T) = 0 := by
      apply integral_eq_zero_of_ae (ae_of_all _ _)
      intro t
      change u t * dxField L 1 (weighted W a) t L = 0
      rw [weighted_dx W hL a 1 t (right_mem_Icc.mpr hL.le),iteratedDeriv_one,(W.ends t).2.2.2]
      ring
    change (∫ x,(0 : IntervalL2 L) x*_ ∂intervalMeasure L) + (∫ t,u t*_ ∂intervalMeasure T) + _ = 0 at J
    rw [ini,bd,zero_add,zero_add] at J
    refine Eq.trans (integral_congr_ae ?_) J
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
      Lp.coeFn_zero (IntervalL2 L) 1 (intervalMeasure T)] with t ht hq
    change (0 : KdVForcing L T) t = 0 at hq
    have ip := intervalInner_eq (W.state hL.le t) (y t) (fieldState_ae hL.le _ W.smooth.continuous t)
    change ⟪W.state hL.le t,y t⟫ = _ at ip
    change g t * ⟪W.state hL.le t,y t⟫ = _
    rw [ip,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
      Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx hz
    change (0 : IntervalL2 L) x = 0 at hz
    rw [weighted_rate W hL hT ca (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx),de,hq,hz]
    ring
  have loc := (hm.locallyIntegrable (by norm_num : (1:ENNReal) ≤ 2)).locallyIntegrableOn (Ioo 0 T)
  have van := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc
    (fun g hg hc hs => test ⟨g,hg,hc,hs⟩)
  apply interval_trace_unique hT _ cm continuousOn_const
  filter_upwards [van,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hi
  exact ht hi

theorem InvisibleWave.mem_unreachable {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (W : InvisibleWave L) :
    W.state hL.le T ∈ unreachable hL.le hT.le := by
  have incl : Submodule.span ℝ (linearReachable hL.le hT.le) ≤
      LinearMap.ker (innerSL ℝ (W.state hL.le T)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,Y,_,hw,rfl⟩
    exact weak_invisible_moment hL hT W (energyCurve_continuous Y).continuousOn hw T (right_mem_Icc.mpr hT.le)
  intro z hz
  exact (real_inner_comm _ _).trans (incl hz)

end KdVFull.Spectrum
