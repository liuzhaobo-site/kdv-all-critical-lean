module
public import KdVFull.Static.DirichletProduct

@[expose] public section
noncomputable section
open KdV Set MeasureTheory
open scoped RealInnerProductSpace
namespace KdVFull.Static

/-- A single AC product handles the spatial integration by parts. Its two
boundary terms vanish for a homogeneous Dirichlet potential. -/
theorem dirichletFluxDivergence {L : ℝ} (hL : 0<L) (j : ℕ) {a p : IntervalL2 L}
    (hs : DirichletSlice L a p) :
    let q := orderedProductSecond hL j a a
    let v := primitiveCLM hL.le q
    ∫ x, p x*q x-(3*(a x)^2+4*orderedValue hL a j*a x)*v x ∂intervalMeasure L = 0 := by
  let e := orderedValue hL a j
  let q := orderedProductSecond hL j a a
  let v := primitiveCLM hL.le q
  obtain ⟨P,_⟩ := (orderedState_spec hL a j).2.2
  let A := weakPrimitive 0 p
  have aA : AbsolutelyContinuousOnInterval A 0 L := weakPrimitive_ac hL (Lp.memLp p) 0
  have A0 : A 0 = 0 := by simp [A,weakPrimitive]
  have AL : A L = 0 := by simpa [A,weakPrimitive] using hs.2
  have aeq : ⇑a =ᵐ[intervalMeasure L] A := hs.1.mono (fun x hx => by simpa [A,weakPrimitive] using hx)
  have pD : ∀ᵐ x ∂intervalMeasure L, HasDerivAt A (p x) x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    have i : IntervalIntegrable (⇑p) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
      exact (Lp.memLp p).integrable (by norm_num)
    filter_upwards [i.ae_hasDerivAt_integral] with x hx hi
    exact (hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hi) 0 left_mem_uIcc).const_add 0
  let H := fun x => 2*(A x*(P.slope x*P.slope x)) -
    (A x*A x + 2*e*A x)*(P.value x*P.value x)
  have hAC : AbsolutelyContinuousOnInterval H 0 L :=
    ((aA.fun_mul (P.slopeAC.fun_mul P.slopeAC)).const_mul 2).sub
      (((aA.fun_mul aA).add (aA.const_mul (2*e))).fun_mul (P.valueAC.fun_mul P.valueAC))
  have dh : ∀ᵐ x ∂intervalMeasure L, deriv H x =
      p x*q x-(3*(a x)^2+4*e*a x)*v x := by
    filter_upwards [aeq,pD,P.equation,orderedProductSecond_ae hL j a a P P,
      (orderedProduct_primitives hL j a a P P).2.1] with x ha hd hS hQ hV
    let ds := P.derivative x
    have lhs := ((((hd.mul (hS.mul hS)).const_mul 2).sub (((hd.mul hd).add
      (hd.const_mul (2*e))).mul (ds.mul ds)))).deriv
    have eq := hQ.unique ((hS.mul ds).add (ds.mul hS))
    change q x = _ at eq
    change deriv H x = _ at lhs
    change v x = _ at hV
    rw [lhs,eq,hV,←ha]
    simp only [Pi.mul_apply,Pi.add_apply,←ha]
    dsimp [e]
    ring
  have he := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hL.le,integral_Ioc_eq_integral_Ioo] at he
  change (∫ x, deriv H x ∂intervalMeasure L) = H L-H 0 at he
  change (∫ x, p x*q x-(3*(a x)^2+4*e*a x)*v x ∂intervalMeasure L) = 0
  rw [←integral_congr_ae dh]
  simpa [H,A0,AL] using he

end KdVFull.Static
