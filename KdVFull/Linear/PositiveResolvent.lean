module
public import KdVFull.Linear.GraphDissipation
public import KdVFull.Linear.ShiftedShooting
public import KdV.Operator.SobolevDomain

@[expose] public section
noncomputable section
namespace KdVFull.Linear
open Set Filter MeasureTheory intervalIntegral KdV
open scoped RealInnerProductSpace

private theorem jet_graph {L σ : ℝ} (hL : 0 < L) {b : IntervalL2 L}
    {f : ℝ → ℝ} (S : ShootingJet L σ f) (hf : ⇑b =ᵐ[intervalMeasure L] f) (h0 : S.v 0 = 0) :
    ∃ x : IntervalL2 L, OperatorGraph L x (b-σ • x) ∧ ⇑x =ᵐ[intervalMeasure L] S.v := by
  have cv : ContinuousOn S.v (Icc 0 L) := fun t ht => (S.dv t ht).continuousWithinAt
  have cp : ContinuousOn S.p (Icc 0 L) := fun t ht => (S.dp t ht).continuousWithinAt
  have mv := continuousOn_interval_memLp cv
  have mf := (memLp_congr_ae hf).mp (Lp.memLp b)
  let x := mv.toLp _
  have hx : ⇑x =ᵐ[intervalMeasure L] S.v := mv.coeFn_toLp
  refine ⟨x,⟨S.v,S.p,S.q,fun t => f t-S.p t-σ*S.v t,
    (mf.sub (continuousOn_interval_memLp cp)).sub (mv.const_mul σ),hx,?_,h0,S.vL,S.pL,
    fun t ht => ⟨continuous_jet_primitive hL S.dv cp ht,continuous_jet_primitive hL S.dp S.cq ht,
      S.dq t ht⟩⟩,hx⟩
  filter_upwards [Lp.coeFn_sub b (σ • x), Lp.coeFn_smul σ x, hx, hf] with t ht hs hx' hf'
  change (b-σ • x) t = _
  change (b-σ • x) t = b t-(σ • x) t at ht
  change (σ • x) t = σ*x t at hs
  rw [ht,hs,hx',hf']; ring

private theorem jet_zero_deriv {L : ℝ} (hL : 0 < L) {v p : ℝ → ℝ}
    (dv : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (p x) (Icc 0 L) x)
    (hv : EqOn v (fun _ => 0) (Icc 0 L)) : EqOn p (fun _ => 0) (Icc 0 L) := by
  intro x hx
  have h := (dv x hx).derivWithin (uniqueDiffOn_Icc hL x hx)
  rw [derivWithin_congr hv (hv hx)] at h
  change derivWithin (Function.const ℝ (0:ℝ)) (Icc 0 L) x = p x at h
  rw [derivWithin_const] at h
  exact h.symm

private theorem jet_adjust {L σ : ℝ} (_hL : 0 < L) {f : ℝ → ℝ}
    (mf : MemLp f 2 (intervalMeasure L)) (S : ShootingJet L σ f)
    (H : ShootingJet L σ (fun _ => 0)) (c : ℝ) :
    ∃ U : ShootingJet L σ f, U.v 0 = S.v 0+c*H.v 0 := by
  let v := fun t => S.v t+c*H.v t
  let p := fun t => S.p t+c*H.p t
  let q := fun t => S.q t+c*H.q t
  have vD (t ht) : HasDerivWithinAt v (p t) (Icc 0 L) t :=
    (S.dv t ht).add ((H.dv t ht).const_mul c)
  have pD (t ht) : HasDerivWithinAt p (q t) (Icc 0 L) t :=
    (S.dp t ht).add ((H.dp t ht).const_mul c)
  refine ⟨⟨v,p,q,S.cq.add (continuousOn_const.mul H.cq),vD,pD,?_,
    by simp [v,S.vL,H.vL],by simp [p,S.pL,H.pL]⟩,rfl⟩
  intro t ht
  have iv {u : ℝ → ℝ} (hu : MemLp u 2 (intervalMeasure L)) : IntervalIntegrable u volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    have hi : IntegrableOn u (Ioo 0 L) volume := hu.integrable (by norm_num)
    exact hi.mono_set (Ioo_subset_Ioo_right ht.2)
  have mv (J : ShootingJet L σ f) := continuousOn_interval_memLp (show ContinuousOn J.v (Icc 0 L)
    from fun x hx => (J.dv x hx).continuousWithinAt)
  have mp (J : ShootingJet L σ f) := continuousOn_interval_memLp (show ContinuousOn J.p (Icc 0 L)
    from fun x hx => (J.dp x hx).continuousWithinAt)
  have iS : IntervalIntegrable (fun x => f x-S.p x-σ*S.v x) volume 0 t := iv ((mf.sub (mp S)).sub ((mv S).const_mul σ))
  have cH := (show ContinuousOn (fun x => 0-H.p x-σ*H.v x) (Icc 0 L) from
    (continuousOn_const.sub (fun x hx => (H.dp x hx).continuousWithinAt)).sub
      (continuousOn_const.mul fun x hx => (H.dv x hx).continuousWithinAt))
  have iH := iv (continuousOn_interval_memLp cH)
  have e := integral_congr (μ := volume) (a := 0) (b := t)
    (f := fun x => f x-p x-σ*v x)
    (g := fun x => (f x-S.p x-σ*S.v x)+c*(0-H.p x-σ*H.v x)) (fun _ _ => by dsimp [p,v]; ring)
  rw [e,integral_add iS (iH.const_mul c),intervalIntegral.integral_const_mul,← S.dq t ht,← H.dq t ht]
  dsimp [q]; ring

/-- The physical three-boundary jet for a specified representative of any
square-integrable spatial forcing. -/
theorem shooting_boundary_exists {L σ : ℝ} (hL : 0 < L) (hs : 0 < σ) {f : ℝ → ℝ}
    (mf : MemLp f 2 (intervalMeasure L)) : ∃ S : ShootingJet L σ f, S.v 0 = 0 := by
  obtain ⟨H,hH⟩ := shooting_exists hL σ (f := fun _ => 0) MemLp.zero 1
  have nonzero : H.v 0 ≠ 0 := by
    intro h0
    obtain ⟨x,hx,ex⟩ := jet_graph hL H (b := 0) (Lp.coeFn_zero ℝ 2 _) h0
    have h := graph_accretive hL hx
    rw [zero_sub,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
    have hn : ‖x‖ = 0 := by by_contra hz; nlinarith [mul_pos hs (sq_pos_of_ne_zero hz)]
    have x0 := norm_eq_zero.mp hn
    rw [x0] at ex
    have vv := interval_trace_unique hL (ex.symm.trans (Lp.coeFn_zero ℝ 2 _))
      (fun t ht => (H.dv t ht).continuousWithinAt) continuousOn_const
    have qq := jet_zero_deriv hL H.dp (jet_zero_deriv hL H.dv vv)
    have := qq (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)
    change H.q L = 0 at this
    linarith
  obtain ⟨S,_⟩ := shooting_exists hL σ mf 0
  obtain ⟨U,u0⟩ := jet_adjust hL mf S H (-(S.v 0/H.v 0))
  have z : U.v 0 = 0 := by rw [u0]; field_simp; ring
  exact ⟨U,z⟩

/-- Every strictly positive real shift of the physical spatial graph is onto
on every positive interval length, also for arbitrary L² right-hand sides. -/
theorem positive_shift_surjective {L σ : ℝ} (hL : 0 < L) (hs : 0 < σ) (b : IntervalL2 L) :
    ∃ x : IntervalL2 L, OperatorGraph L x (b-σ • x) := by
  obtain ⟨U,z⟩ := shooting_boundary_exists hL hs (Lp.memLp b)
  obtain ⟨x,hx,_⟩ := jet_graph hL U (Filter.EventuallyEq.rfl) z
  exact ⟨x,hx⟩

/-- Equality for two states with the same shifted spatial forcing. -/
theorem positive_shift_unique {L σ : ℝ} (hL : 0 < L) (hs : 0 < σ)
    {b x y : IntervalL2 L} (hx : OperatorGraph L x (b-σ • x)) (hy : OperatorGraph L y (b-σ • y)) :
    x = y := by
  have h := shifted_estimate hL hs hx hy
  simp only [add_sub_cancel,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right h hs) (norm_nonneg _)))

/-- A bounded linear positive resolvent of the actual differential graph,
with its sharp Hilbert norm bound and both directions of graph recovery. -/
theorem positive_resolvent {L σ : ℝ} (hL : 0 < L) (hs : 0 < σ) :
    ∃ R : IntervalL2 L →L[ℝ] IntervalL2 L,
      (∀ x f, OperatorGraph L x f ↔ x = R (σ • x+f)) ∧ ‖R‖ ≤ σ⁻¹ := by
  choose U hU using positive_shift_surjective hL hs
  have add (b c) : U (b+c) = U b+U c := by
    apply positive_shift_unique hL hs (hU _)
    have e : (b+c)-σ • (U b+U c) = (b-σ • U b)+(c-σ • U c) := by rw [smul_add]; abel
    rw [e]
    simpa using operatorGraph_combine hL (hU b) (hU c) 1 1
  have smul (r : ℝ) (b) : U (r • b) = r • U b := by
    apply positive_shift_unique hL hs (hU _)
    have e : r • b-σ • (r • U b) = r • (b-σ • U b) := by rw [smul_sub,smul_comm σ r]
    rw [e]
    simpa using operatorGraph_combine hL (hU b) (hU b) r 0
  let F : IntervalL2 L →ₗ[ℝ] IntervalL2 L := ⟨⟨U,add⟩,smul⟩
  have bound (x : IntervalL2 L) : ‖F x‖ ≤ σ⁻¹*‖x‖ := by
    have hy := hU 0
    change OperatorGraph L (F 0) (0-σ • F 0) at hy
    simp only [map_zero,smul_zero,sub_zero] at hy
    have h := shifted_estimate hL hs (hU x) hy
    simp only [sub_zero,add_sub_cancel,smul_zero,add_zero] at h
    simpa [div_eq_inv_mul] using (le_div_iff₀ hs).mpr ((mul_comm _ σ) ▸ h)
  let R := F.mkContinuous σ⁻¹ bound
  refine ⟨R,?_,R.opNorm_le_bound (inv_nonneg.mpr hs.le) bound⟩
  intro x f
  constructor
  · intro H
    apply positive_shift_unique hL hs (b := σ • x+f) _ (hU _)
    simpa using H
  · intro E
    have H := hU (σ • x+f)
    change OperatorGraph L (R _) (_-σ • R _) at H
    simpa only [← E,add_sub_cancel_left] using H

/-- Maximal accretivity in the normalization I+rA used by the KdV
semigroup estimates. The quantifier over length is unrestricted. -/
theorem physical_maximal_accretive {L : ℝ} (hL : 0 < L) :
    (∀ {x y f g : IntervalL2 L}, OperatorGraph L x f → OperatorGraph L y g →
      0 ≤ ⟪f-g,x-y⟫) ∧
    (∀ r : ℝ, 0 < r → ∀ b : IntervalL2 L, ∃ x f, OperatorGraph L x f ∧ b=x+r • f) := by
  constructor
  · intro x y f g hx hy
    apply graph_accretive hL
    simpa [sub_eq_add_neg] using operatorGraph_combine hL hx hy 1 (-1)
  · intro r hr b
    obtain ⟨x,hx⟩ := positive_shift_surjective hL (inv_pos.mpr hr) (r⁻¹ • b)
    refine ⟨x,_,hx,?_⟩
    rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,one_smul]
    abel

end KdVFull.Linear
