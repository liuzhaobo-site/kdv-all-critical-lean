module
public import KdV.Operator.Accretive
public import KdV.Operator.SingleValued
public import KdV.Operator.WeakDerivative

@[expose] public section
namespace KdVFull.Linear
open Set Filter MeasureTheory intervalIntegral KdV
open scoped Topology RealInnerProductSpace

private theorem intervalInt {L : ℝ} (hL : 0 < L) {d : ℝ → ℝ}
    (hd : MemLp d 2 (intervalMeasure L)) : IntervalIntegrable d volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
  exact hd.integrable (by norm_num)

theorem graph_primitive_regular {L : ℝ} (hL : 0 < L) {v d : ℝ → ℝ}
    (md : MemLp d 2 (intervalMeasure L)) (rep : ∀ t ∈ Icc 0 L, v t-v 0 = ∫ x in 0..t, d x) :
    AbsolutelyContinuousOnInterval v 0 L ∧ (∀ᵐ x, x ∈ uIcc 0 L → HasDerivAt v (d x) x) := by
  have eq : EqOn (weakPrimitive (v 0) d) v (uIcc 0 L) := by
    intro x hx
    change v 0+(∫ s in 0..x, d s) = v x
    linarith only [rep x (uIcc_of_le hL.le ▸ hx)]
  refine ⟨(weakPrimitive_ac hL md (v 0)).congr eq,?_⟩
  filter_upwards [(intervalInt hL md).ae_hasDerivAt_integral,volume.ae_ne (0:ℝ),volume.ae_ne L] with x hd h0 h1 hx
  have hi : x ∈ Icc 0 L := uIcc_of_le hL.le ▸ hx
  have hoop : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hi.1 h0.symm,lt_of_le_of_ne hi.2 h1⟩
  have hl : v =ᶠ[𝓝 x] weakPrimitive (v 0) d :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hoop) (fun s hs => (eq (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hs)).symm)
  exact ((hd hx 0 (by simp)).const_add (v 0)).congr_of_eventuallyEq hl

/-- Accretivity of the physical H³ graph, including lengths where the
unshifted differential operator has nontrivial kernel. -/
theorem graph_accretive {L : ℝ} (hL : 0 < L) {x f : IntervalL2 L} (H : OperatorGraph L x f) :
    0 ≤ ⟪f,x⟫ := by
  obtain ⟨v,p,q,d,hd,hx,hf,v0,vL,pL,h⟩ := H
  have mq := (graph_primitive_regular hL hd (fun t ht => (h t ht).2.2)).1
  have cq : ContinuousOn q (Icc 0 L) := uIcc_of_le hL.le ▸ mq.continuousOn
  have qp := continuousOn_interval_memLp cq
  obtain ⟨mp,dp⟩ := graph_primitive_regular hL qp (fun t ht => (h t ht).2.1)
  have cp : ContinuousOn p (Icc 0 L) := uIcc_of_le hL.le ▸ mp.continuousOn
  obtain ⟨mv,dv⟩ := graph_primitive_regular hL (continuousOn_interval_memLp cp) (fun t ht => (h t ht).1)
  have dq := (graph_primitive_regular hL hd (fun t ht => (h t ht).2.2)).2
  let E := fun t => v t*v t*(1/2)+q t*v t-p t*p t*(1/2)
  have half : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1/2 : ℝ)) 0 L :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval E 0 L :=
    (((mv.fun_mul mv).fun_mul half).add (mq.fun_mul mv)).sub ((mp.fun_mul mp).fun_mul half)
  have dE : ∀ᵐ x, x ∈ uIcc 0 L → HasDerivAt E ((p x+d x)*v x) x := by
    filter_upwards [dv,dp,dq] with x hv hp hq hx'
    have a := hv hx'
    have b := hp hx'
    have c := hq hx'
    convert ((((a.mul a).mul_const (1/2)).add (c.mul a)).sub ((b.mul b).mul_const (1/2))) using 1
    ring
  have ee := ac_primitive hL.le ac dE (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)
  simp only [E,vL,v0,pL,mul_zero,zero_mul,add_zero,zero_sub] at ee
  have inner : ⟪f,x⟫ = ∫ s in 0..L, (p s+d s)*v s := by
    rw [L2.inner_def,integral_of_le hL.le,integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hx,hf] with s hs hf'
    simp [hs,hf',mul_comm]
  rw [inner]
  nlinarith only [ee,sq_nonneg (p 0)]

/-- The unshifted graph can have a kernel, while the equation b=σx+Ax
has at most one state and satisfies the sharp dissipative bound. -/
theorem shifted_estimate {L σ : ℝ} (hL : 0 < L) (_hs : 0 < σ)
    {x f y g : IntervalL2 L} (hx : OperatorGraph L x f) (hy : OperatorGraph L y g) :
    σ*‖x-y‖ ≤ ‖(σ • x+f)-(σ • y+g)‖ := by
  have hg : OperatorGraph L (x-y) (f-g) := by simpa [sub_eq_add_neg] using operatorGraph_combine hL hx hy 1 (-1)
  have h := graph_accretive hL hg
  have e : (σ • x+f)-(σ • y+g) = σ • (x-y)+(f-g) := by rw [smul_sub]; abel
  rw [e]
  have cs := real_inner_le_norm (σ • (x-y)+(f-g)) (x-y)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at cs
  rcases (norm_nonneg (x-y)).eq_or_lt with h0|hp
  · rw [← h0,mul_zero]; exact norm_nonneg _
  · apply le_of_mul_le_mul_right _ hp
    nlinarith only [cs,h]

end KdVFull.Linear
