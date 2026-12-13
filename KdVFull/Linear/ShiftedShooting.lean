module
public import KdV.Lift.CauchySystems
public import KdV.Operator.WeakDerivative

@[expose] public section
noncomputable section
namespace KdVFull.Linear
open Set MeasureTheory intervalIntegral KdV

/-- A right-anchored jet for v'''+v'+σv=f with arbitrary L² forcing.
Two derivatives are classical on the interval and the third is in L². -/
structure ShootingJet (L σ : ℝ) (f : ℝ → ℝ) where
  v : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  cq : ContinuousOn q (Icc 0 L)
  dv : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (p x) (Icc 0 L) x
  dp : ∀ x ∈ Icc 0 L, HasDerivWithinAt p (q x) (Icc 0 L) x
  dq : ∀ b ∈ Icc 0 L, q b-q 0 = ∫ x in 0..b, f x-p x-σ*v x
  vL : v L = 0
  pL : p L = 0

private abbrev Triple := ℝ × ℝ × ℝ

private def system (σ : ℝ) : Triple →L[ℝ] Triple :=
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let tail := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp tail
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp tail
  π₂.prod (π₃.prod ((-π₂) - σ • π₁))

theorem continuous_jet_primitive {L : ℝ} (_hL : 0 < L) {v p : ℝ → ℝ}
    (dv : ∀ x ∈ Icc 0 L, HasDerivWithinAt v (p x) (Icc 0 L) x)
    (cp : ContinuousOn p (Icc 0 L)) {b : ℝ} (hb : b ∈ Icc 0 L) :
    v b-v 0 = ∫ x in 0..b, p x := by
  apply Eq.symm
  have sub : Icc 0 b ⊆ Icc 0 L := Icc_subset_Icc_right hb.2
  exact integral_eq_sub_of_hasDerivAt_of_le hb.1 (fun x hx => (dv x (sub hx)).continuousWithinAt.mono sub)
    (fun x hx => (dv x ⟨hx.1.le,(hx.2.trans_le hb.2).le⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le hb.2)))
    ((uIcc_of_le hb.1 ▸ cp.mono sub).intervalIntegrable)

/-- Existence of the right shooting family follows by removing the
primitive of f from q. The resulting affine three-dimensional system has
continuous coefficients, including when 1−cos L=0. -/
theorem shooting_exists {L : ℝ} (hL : 0 < L) (σ : ℝ) {f : ℝ → ℝ}
    (mf : MemLp f 2 (intervalMeasure L)) (k : ℝ) :
    ∃ S : ShootingJet L σ f, S.q L = k := by
  let F := fun x => ∫ z in 0..x, f z
  have fi : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]; exact mf.integrable (by norm_num)
  have cF : ContinuousOn F (Icc 0 L) := uIcc_of_le hL.le ▸
    (fi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  let source := fun x => ((0:ℝ),F x,(0:ℝ))
  obtain ⟨z,zL,dz⟩ := KdV.Lift.affine_segment hL.le (fun _ => system σ) source continuousOn_const
    (continuousOn_const.prodMk (cF.prodMk continuousOn_const)) ((0:ℝ),0,k-F L) L (Or.inr rfl)
  let v := fun x => (z x).1
  let p := fun x => (z x).2.1
  let s := fun x => (z x).2.2
  let q := fun x => s x+F x
  have d (x : ℝ) (hx : x ∈ Icc 0 L) :
      HasDerivWithinAt v (p x) (Icc 0 L) x ∧ HasDerivWithinAt p (q x) (Icc 0 L) x ∧
      HasDerivWithinAt s (-p x-σ*v x) (Icc 0 L) x := by
    have D := dz x hx
    have D₁ := (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).hasFDerivAt.comp_hasDerivWithinAt x D
    have D₂ := (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).hasFDerivAt.comp_hasDerivWithinAt x D
    have D₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x D₂
    have D₄ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x D₂
    exact ⟨by simpa [v,p,system,source,Function.comp_def] using D₁,
      by simpa [p,q,s,system,source,Function.comp_def] using D₃,
      by simpa [s,p,v,system,source,Function.comp_def] using D₄⟩
  have cz : ContinuousOn z (Icc 0 L) := fun x hx => (dz x hx).continuousWithinAt
  have cv : ContinuousOn v (Icc 0 L) := cz.fst
  have cp : ContinuousOn p (Icc 0 L) := cz.snd.fst
  have cq : ContinuousOn q (Icc 0 L) := cz.snd.snd.add cF
  refine ⟨⟨v,p,q,cq,fun x hx => (d x hx).1,fun x hx => (d x hx).2.1,?_,
    by simp [v,zL],by simp [p,zL]⟩,by simp [q,s,zL]⟩
  intro b hb
  have sub : Icc 0 b ⊆ Icc 0 L := Icc_subset_Icc_right hb.2
  have IQ := continuous_jet_primitive hL (fun x hx => (d x hx).2.2)
    (cp.neg.sub (continuousOn_const.mul cv)) hb
  have hi : IntervalIntegrable f volume 0 b := by
    apply fi.mono_set
    rw [uIcc_of_le hb.1,uIcc_of_le hL.le]; exact sub
  have ic : IntervalIntegrable (fun x => -p x-σ*v x) volume 0 b := (uIcc_of_le hb.1 ▸ (cp.neg.sub (continuousOn_const.mul cv)).mono sub).intervalIntegrable
  have add := integral_add (f := f) (g := fun x => -p x-σ*v x) hi ic
  have eq := integral_congr (μ := volume) (a := 0) (b := b) (f := fun x => f x-p x-σ*v x)
    (g := fun x => f x+(-p x-σ*v x)) (fun _ _ => by ring)
  simp only [q,F,intervalIntegral.integral_same,add_zero]
  rw [eq,add]
  linarith only [IQ]

end KdVFull.Linear
