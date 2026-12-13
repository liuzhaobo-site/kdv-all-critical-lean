module
public import KdVFull.Rotating.MomentEvolution
public import KdVFull.Rotating.Absorption
public import KdVFull.Rotating.Remainder

@[expose] public section
open Set MeasureTheory
namespace KdVFull.Rotating
noncomputable section

/-- Coercivity of the exact right-hand side from reduce_moment_rate. The
four remainder estimates correspond to the independent bounds in Remainder. -/
theorem rate_lower_bound {L t κ κ' ε r Cm Cw Ce : ℝ} (hL : 0 ≤ L)
    (hk : 0 ≤ κ) (hkp : 1/2 ≤ κ') (H N h b P : Slice L t) (q w wx wxxx fx : ℝ → ℝ)
    (cw : Continuous w) (cw₁ : Continuous wx) (cw₃ : Continuous wxxx) (cq : Continuous q)
    (hpos : ∀ z ∈ Icc 0 L, 0 ≤ w z ∧ |h.v t z| ≤ 1/5 ∧
      b.v t z = (h.v t z)^2 / (2*(1+h.v t z)))
    (hs : H.v t L ≤ κ ∧ κ ≤ H.v t 0)
    (hE : (∫ z in 0..L, (h.v t z)^2) = r^2)
    (sm₁ : (Cm+2*Ce)*ε+Cw*κ ≤ 1/16) (sm₂ : Ce*ε ≤ κ/16)
    (hm : |∫ z in 0..L, H.xx z*(P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z)+
      N.v t z*h.v t L*b.v t z| ≤ Cm*ε*r^2)
    (hw : |κ*(∫ z in 0..L, (wx z+wxxx z)*(P.v t z)^2-3*wx z*(h.v t z)^2+
      2*w z*P.v t z*(h.v t L+q z*(1+h.v t z)))| ≤ Cw*κ*r^2+κ*(h.v t L)^2/8)
    (he : ∀ z, z = 0 ∨ z = L →
       |(-N.xx z)*P.v t z*b.v t z-H.xx z*(h.v t z*b.v t z+P.v t z*b.x z)| ≤
       Ce*ε*(r^2+(h.v t z)^2)) :
    r^2/8+κ*((h.v t 0)^2+(h.v t L)^2)/8 ≤
    (∫ z in 0..L, momentBulk H N h b P q w wx wxxx κ κ' z) +
      (momentTrace H N h b P fx κ L - momentTrace H N h b P fx κ 0) + κ*(h.v t L)^2 := by
  let U := ∫ z in 0..L, b.v t z
  let W := ∫ z in 0..L, w z*(P.v t z)^2
  let M := fun z => H.xx z*(P.v t z*q z*(1+b.v t z)+3*h.v t z*b.x z)+N.v t z*h.v t L*b.v t z
  let V := fun z => (wx z+wxxx z)*(P.v t z)^2-3*wx z*(h.v t z)^2+
      2*w z*P.v t z*(h.v t L+q z*(1+h.v t z))
  let B := fun z => -N.xx z*P.v t z*b.v t z-H.xx z*(h.v t z*b.v t z+P.v t z*b.x z)
  let R := (∫ z in 0..L, M z) + κ*(∫ z in 0..L, V z) + B L - B 0
  have cb := (b.cv t).continuousOn (s := uIcc 0 L)
  have ch := (h.cv t).continuousOn (s := uIcc 0 L)
  have cp := (P.cv t).continuousOn (s := uIcc 0 L)
  have cN := (N.cv t).continuousOn (s := uIcc 0 L)
  have cM : ContinuousOn M (uIcc 0 L) :=
    (H.cxx.mul (((cp.mul cq.continuousOn).mul (continuousOn_const.add cb)).add
      ((continuousOn_const.mul ch).mul b.cx))).add ((cN.mul continuousOn_const).mul cb)
  have cV : ContinuousOn V (uIcc 0 L) :=
    ((((cw₁.add cw₃).continuousOn.mul (cp.pow 2)).sub
      ((continuousOn_const.mul cw₁.continuousOn).mul (ch.pow 2))).add
      (((continuousOn_const.mul cw.continuousOn).mul cp).mul
        (continuousOn_const.add (cq.continuousOn.mul (continuousOn_const.add ch)))))
  have iW : IntervalIntegrable (fun z => w z*(P.v t z)^2) volume 0 L :=
    (cw.continuousOn.mul (cp.pow 2)).intervalIntegrable
  have eqbulk : (∫ z in 0..L, momentBulk H N h b P q w wx wxxx κ κ' z) =
      κ'*(U+W)+(∫ z in 0..L, M z)+κ*(∫ z in 0..L, V z) := by
    dsimp only [U,W]
    rw [← intervalIntegral.integral_add cb.intervalIntegrable iW,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
        ((cb.intervalIntegrable.add iW).const_mul κ') cM.intervalIntegrable,
      ← intervalIntegral.integral_add (((cb.intervalIntegrable.add iW).const_mul κ').add
        cM.intervalIntegrable) (cV.intervalIntegrable.const_mul κ)]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp [M,V,momentBulk]
    ring
  have hU : 3/8*r^2 ≤ U := by
    rw [← hE,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hL (((ch.pow 2).intervalIntegrable).const_mul _) cb.intervalIntegrable
    intro z hz
    rw [(hpos z hz).2.2]
    exact (density_comparison _ (hpos z hz).2.1).1
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hL
    (fun z hz => mul_nonneg (hpos z hz).1 (sq_nonneg _))
  have h0 := hpos 0 ⟨le_rfl,hL⟩
  have h1 := hpos L ⟨hL,le_rfl⟩
  have b₀ := (density_comparison _ h0.2.1).1
  have bL := (density_comparison _ h1.2.1).2
  rw [← h0.2.2] at b₀
  rw [← h1.2.2] at bL
  change |∫ z in 0..L, M z| ≤ _ at hm
  change |κ*(∫ z in 0..L, V z)| ≤ _ at hw
  have hR : |R| ≤ r^2/16+κ*((h.v t 0)^2+(h.v t L)^2)/16+κ*(h.v t L)^2/8 := by
    dsimp only [R]
    refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      ((add_le_add (add_le_add (abs_add_le ..) le_rfl) le_rfl).trans ?_))
    have e₀ := he 0 (.inl rfl)
    have eL := he L (.inr rfl)
    change |B 0| ≤ _ at e₀
    change |B L| ≤ _ at eL
    nlinarith only [hm,hw,e₀,eL,mul_le_mul_of_nonneg_right sm₁ (sq_nonneg r),
      mul_le_mul_of_nonneg_right sm₂ (add_nonneg (sq_nonneg (h.v t 0)) (sq_nonneg (h.v t L)))]
  have hG := gradient_boundary_nonnegative κ (H.v t 0) (H.v t L) (fx 0) (fx L) hs.2 hs.1
  have result := moment_absorption hk hkp (sq_nonneg r) (sq_nonneg (h.v t 0))
    (sq_nonneg (h.v t L)) hW hG hU b₀ bL hR
  rw [eqbulk]
  dsimp [R,B] at result
  dsimp only [momentTrace]
  linarith only [result]

end
end KdVFull.Rotating
