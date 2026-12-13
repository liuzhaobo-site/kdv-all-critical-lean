module
public import KdVFull.Linear.WeakUniqueness
public import KdV.Control.SourceCausality

@[expose] public section
noncomputable section
open Set MeasureTheory KdV
open scoped RealInnerProductSpace ContDiff
namespace KdVFull.Linear

private theorem prefix_probe {L T r : ℝ} (hL : 0 < L) (hT : 0 < T) (hr : r ≤ T)
    {q : KdVForcing L T} {y : ℝ → IntervalL2 L} (hq : ⇑q =ᵐ[intervalMeasure r] 0)
    (hw : ForcedWeak L T 0 q y) {χ : SmoothInput L} (W : PositiveAdjoint χ) (a : SmoothInput r) :
    (∫ t, deriv a t*⟪W.state,y t⟫+a t*(⟪W.state,y t⟫-⟪testState χ,y t⟫) ∂intervalMeasure r)=0 := by
  have outside (t : ℝ) (ht : t ∉ Ioo 0 r) : a t=0 ∧ deriv a t=0 := by
    have hn : t ∉ tsupport a := fun h => ht (a.tsupport_subset h)
    exact ⟨image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn⟩
  have haT : a T = 0 := (outside T (fun h => (not_lt_of_ge hr) h.2)).1
  let φ := W.timeTest a
  have J := hw φ (W.test hL a.contDiff haT)
  change (∫ x,(0 : IntervalL2 L) x*φ (0,x) ∂intervalMeasure L)+
    (∫ t,(0 : IntervalL2 T) t*dxField L 1 φ t L ∂intervalMeasure T)+_=0 at J
  have h0 (S : ℝ) (g : ℝ → ℝ) : (∫ x, (0 : IntervalL2 S) x*g x ∂intervalMeasure S)=0 :=
    integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 (intervalMeasure S)).mono
      (fun x hx => by simp only [hx,Pi.zero_apply,zero_mul]))
  rw [h0,h0,zero_add,zero_add] at J
  let B := fun t => deriv a t*⟪W.state,y t⟫+a t*(⟪W.state,y t⟫-⟪testState χ,y t⟫)
  have B0 (t) (ht : t ∉ Ioo 0 r) : B t=0 := by simp [B,(outside t ht).1,(outside t ht).2]
  have e : (∫ t, B t ∂intervalMeasure r)=∫ t, B t ∂intervalMeasure T := by
    change (∫ t in Ioo 0 r, B t)=∫ t in Ioo 0 T, B t
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero B0,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => B0 t (fun h => ht (Ioo_subset_Ioo_right hr h)))]
  refine e.trans ((integral_congr_ae ?_).trans J)
  have hqT : ∀ᵐ t ∂intervalMeasure T, t ∈ Ioo 0 r → q t=0 :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hq)
  filter_upwards [hqT,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hq' ht
  refine (probe_value hL hT W y a a.contDiff ht).trans (integral_congr_ae ?_)
  have hs : ∀ᵐ x ∂intervalMeasure L, q t x*φ (t,x)=0 := by
    by_cases hin : t ∈ Ioo 0 r
    · rw [hq' hin]
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure L)] with x hx
      exact (congrArg (· * φ (t,x)) hx).trans (zero_mul _)
    · exact ae_of_all _ (fun x => by simp [φ,PositiveAdjoint.timeTest,(outside t hin).1])
  filter_upwards [hs] with x hx
  change _ = _+q t x*φ (t,x)
  rw [hx,add_zero]

/-- A forcing supported after r produces zero state on the closed prefix
[0,r]. Only an initial trace and the original weak formulation are assumed. -/
theorem zero_prefix {L T r : ℝ} (hL : 0 < L) (hT : 0 < T) (hr : r ∈ Icc 0 T)
    {q : KdVForcing L T} {y : ℝ → IntervalL2 L} (cy : ContinuousOn y (Icc 0 T))
    (y0 : y 0=0) (hq : ⇑q =ᵐ[intervalMeasure r] 0) (hw : ForcedWeak L T 0 q y) :
    EqOn y 0 (Icc 0 r) := by
  rcases hr.1.eq_or_lt with he|hp
  · subst r; simpa using y0
  let P := positiveFamily hL
  have cy' := cy.mono (Icc_subset_Icc_right hr.2 : Icc 0 r ⊆ Icc 0 T)
  apply zero_of_regularized hL hp P cy'
  intro t ht
  apply regularized_of_scalar P hL cy' ht
  intro χ W
  let A := fun s => ⟪W.state,y s⟫
  let B := fun s => ⟪W.state,y s⟫-⟪testState χ,y s⟫
  have cA : ContinuousOn A (Icc 0 r) := continuousOn_const.inner cy'
  have cB : ContinuousOn B (Icc 0 r) := cA.sub (continuousOn_const.inner cy')
  have dA : HasIntervalWeakDeriv r A B := by
    intro a
    have E := prefix_probe hL hT hr.2 hq hw W a
    change (∫ s, deriv a s*A s+a s*B s ∂intervalMeasure r)=0 at E
    rw [integral_add (f := fun s => deriv a s*A s) (g := fun s => a s*B s)
      ((smooth_memLp (testDerivative a)).integrable_mul (continuousOn_interval_memLp cA))
      ((smooth_memLp a).integrable_mul (continuousOn_interval_memLp cB))] at E
    linarith
  have z : A 0=0 := by simp [A,y0]
  simpa only [z,sub_zero] using weakDeriv_trace_fundamental hp cA (continuousOn_interval_memLp cB) dA t ht

theorem source_prefix_eq {L T r : ℝ} {hL : 0 < L} {hT : 0 < T}
    (F : LinearNeumannResponse hL.le hT.le) (hr : r ∈ Icc 0 T)
    {q p : KdVForcing L T} (hqp : ⇑q =ᵐ[intervalMeasure r] ⇑p) :
    EqOn (flattenProfile hT.le (F.source q).val.1) (flattenProfile hT.le (F.source p).val.1) (Icc 0 r) ∧
    beforeTime r (energyGradient hL.le hT.le (F.source q)) =
      beforeTime r (energyGradient hL.le hT.le (F.source p)) := by
  let Y := F.source (q-p)
  have H := (F.represents 0 (q-p) Y).mp (by simp [Y])
  have hy : ContinuousOn (flattenProfile hT.le Y.val.1) (Icc 0 T) :=
    (Y.val.1.continuous.comp continuous_projIcc).continuousOn
  have hs : ⇑(q-p) =ᵐ[intervalMeasure r] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (Lp.coeFn_sub q p),hqp] with t ht he
    change (q-p) t = 0
    simpa only [Pi.sub_apply,he,sub_self] using ht
  have hz := zero_prefix hL hT hr hy H.1 hs H.2
  have hyz : Y = F.source q-F.source p := map_sub .. 
  constructor
  · intro t ht
    have he := hz ht
    rw [hyz] at he
    exact sub_eq_zero.mp he
  have hg : ∀ᵐ t ∂intervalMeasure T, t ∈ Ioo 0 r → Y.val.2 t = 0 := by
    filter_upwards [(energyPair_iff hL.le hT.le Y.val).mp Y.property] with t ht hti
    have he := hz (Ioo_subset_Icc_self hti)
    change flattenProfile hT.le Y.val.1 t = 0 at he
    rw [he] at ht
    exact ht.gradient_unique hL ((dirichletSlice_iff hL.le 0 0).mpr (by simp))
  have htr : beforeTime r (energyGradient hL.le hT.le Y) = 0 := by
    apply Lp.ext
    filter_upwards [beforeTime_ae r (energyGradient hL.le hT.le Y),
      Lp.coeFn_zero (IntervalL2 L) 2 (intervalMeasure T),hg] with t ht hzero hgt
    rw [ht,hzero]
    by_cases hti : t ∈ Ioo 0 r
    · rw [indicator_of_mem hti]; exact hgt hti
    · exact indicator_of_notMem hti _
  rw [hyz,map_sub,sub_eq_add_neg,beforeTime_add,beforeTime_neg,← sub_eq_add_neg,sub_eq_zero] at htr
  exact htr

theorem response_causal {L T : ℝ} {hL : 0 < L} {hT : 0 < T}
    (F : LinearNeumannResponse hL.le hT.le) : F.Causal := by
  intro r hr q
  refine (source_prefix_eq (hL := hL) (hT := hT) (q := q) (p := beforeTime r q) F hr ?_).2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) (beforeTime_ae r q),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hti
  exact (ht.trans (indicator_of_mem hti _)).symm


end KdVFull.Linear
