module
public import KdVFull.Spectrum.UnobservableGenerator
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section
open Set Filter MeasureTheory intervalIntegral KdV Module
open scoped RealInnerProductSpace
namespace KdVFull.Spectrum

theorem conservative_diagonal {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : conservativeStates hL hT) :
    ⟪conservativeGenerator hL hT x,x⟫=0 := by
  let R := Linear.positiveFamily hL
  let f := (conservativeGenerator hL hT x).val
  have dx := (R.generator_iff hL x.val f).mp (conservativeGenerator_graph hL hT x)
  have d := dx.norm_sq
  have dc : HasDerivWithinAt (fun t => ‖R.homogeneous t x.val‖^2) 0 (Icc (0:ℝ) 1) 0 := by
    apply (hasDerivAt_const (0:ℝ) (‖x.val‖^2)).hasDerivWithinAt.congr_of_mem _ (left_mem_Icc.mpr zero_le_one)
    intro t ht
    rw [show ‖R.homogeneous t x.val‖=‖x.val‖ from conservativeStates_permanent hL hT _ x.property ht.1]
  have un := uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
  have e := d.derivWithin un |>.symm.trans (dc.derivWithin un)
  rw [R.homogeneous_zero hL,inner_neg_right,real_inner_comm f x.val] at e
  change ⟪f,x.val⟫=0
  linarith

theorem conservative_skew {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x y : conservativeStates hL hT) :
    ⟪conservativeGenerator hL hT x,y⟫ = -⟪x,conservativeGenerator hL hT y⟫ := by
  have e := conservative_diagonal hL hT (x+y)
  simp only [map_add,inner_add_left,inner_add_right,conservative_diagonal] at e
  rw [real_inner_comm x (conservativeGenerator hL hT y)] at e
  linarith

structure InvisibleJet {L : ℝ} (x f : IntervalL2 L) where
  v : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  d : ℝ → ℝ
  md : MemLp d 2 (intervalMeasure L)
  xv : ⇑x =ᵐ[intervalMeasure L] v
  fd : ∀ᵐ s ∂intervalMeasure L, f s=p s+d s
  cv : ContinuousOn v (Icc 0 L)
  cp : ContinuousOn p (Icc 0 L)
  cq : ContinuousOn q (Icc 0 L)
  left : v 0=0 ∧ p 0=0
  right : v L=0 ∧ p L=0
  primitives : ∀ s ∈ Icc 0 L, v s-v 0=∫ z in (0:ℝ)..s, p z
  first : ∀ s ∈ Icc 0 L, p s-p 0=∫ z in (0:ℝ)..s, q z
  second : ∀ s ∈ Icc 0 L, q s-q 0=∫ z in (0:ℝ)..s, d z

/-- Zero dissipation forces the fourth physical boundary condition, the
left Neumann trace, on every invisible generator state. -/
theorem invisibleJet_exists {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x : conservativeStates hL hT) :
    Nonempty (InvisibleJet x.val (conservativeGenerator hL hT x).val) := by
  let f := (conservativeGenerator hL hT x).val
  obtain ⟨v,p,q,d,hd,hx,hf,v0,vL,pL,h⟩ := conservativeGenerator_graph hL hT x
  obtain ⟨mq,dq⟩ := Linear.graph_primitive_regular hL hd (fun t ht => (h t ht).2.2)
  have cq : ContinuousOn q (Icc 0 L) := uIcc_of_le hL.le ▸ mq.continuousOn
  obtain ⟨mp,dp⟩ := Linear.graph_primitive_regular hL (continuousOn_interval_memLp cq) (fun t ht => (h t ht).2.1)
  have cp : ContinuousOn p (Icc 0 L) := uIcc_of_le hL.le ▸ mp.continuousOn
  obtain ⟨mv,dv⟩ := Linear.graph_primitive_regular hL (continuousOn_interval_memLp cp) (fun t ht => (h t ht).1)
  have cv : ContinuousOn v (Icc 0 L) := uIcc_of_le hL.le ▸ mv.continuousOn
  let E := fun t => v t*v t*(1/2)+q t*v t-p t*p t*(1/2)
  have half : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1/2 : ℝ)) 0 L := contDiffOn_const.absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval E 0 L :=
    (((mv.fun_mul mv).fun_mul half).add (mq.fun_mul mv)).sub ((mp.fun_mul mp).fun_mul half)
  have dE : ∀ᵐ t, t ∈ uIcc 0 L → HasDerivAt E ((p t+d t)*v t) t := by
    filter_upwards [dv,dp,dq] with t hv hp hq hm
    convert (((((hv hm).mul (hv hm)).mul_const (1/2)).add ((hq hm).mul (hv hm))).sub
      (((hp hm).mul (hp hm)).mul_const (1/2))) using 1
    ring
  have ee := ac_primitive hL.le ac dE (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)
  simp only [E,vL,v0,pL,mul_zero,zero_mul,add_zero,zero_sub] at ee
  have e : ⟪f,x.val⟫ = ∫ s in 0..L, (p s+d s)*v s := physical_inner hL hf hx
  have z : ⟪f,x.val⟫=0 := conservative_diagonal hL hT x
  exact ⟨⟨v,p,q,d,hd,hx,hf,cv,cp,cq,⟨v0,by nlinarith [e,z,ee]⟩,⟨vL,pL⟩,
    fun t ht => (h t ht).1,fun t ht => (h t ht).2.1,fun t ht => (h t ht).2.2⟩⟩

end KdVFull.Spectrum
