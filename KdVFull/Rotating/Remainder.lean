module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory
namespace KdVFull.Rotating

/-- Integral comparison used for both bulk remainders. -/
theorem integral_majorant {L A B D : ℝ} (hL : 0 ≤ L) {g q h : ℝ → ℝ}
    (cg : Continuous g) (cq : Continuous q) (ch : Continuous h)
    (hle : ∀ x ∈ Icc 0 L, |g x| ≤ A*q x+B*(h x)^2+D) :
    |∫ x in 0..L, g x| ≤ A*(∫ x in 0..L, q x)+B*(∫ x in 0..L, (h x)^2)+D*L := by
  have c₁ := (cq.intervalIntegrable (μ := volume) 0 L).const_mul A
  have c₂ : IntervalIntegrable (fun x => B*(h x)^2) volume 0 L :=
    ((ch.pow 2).intervalIntegrable (μ := volume) 0 L).const_mul B
  refine (intervalIntegral.abs_integral_le_integral_abs hL).trans ?_
  have bound := intervalIntegral.integral_mono_on hL (cg.abs.intervalIntegrable 0 L)
    ((c₁.add c₂).add (intervalIntegrable_const (c := D))) hle
  rw [intervalIntegral.integral_add (c₁.add c₂) intervalIntegrable_const,
    intervalIntegral.integral_add c₁ c₂] at bound
  simpa only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_comm L D,Pi.pow_apply] using bound

/-- The contribution of Hₓₓ(Pq(1+b)+3hbₓ)−Hₓh(L)b is O(ε∥h∥₂²).
The q input is an L¹ bound; there is no pointwise smallness assumption on q. -/
theorem mode_bulk_bound {L K ε r : ℝ} (hL : 0 ≤ L) (hk : 0 ≤ K)
    (he : 0 ≤ ε) (hr : 0 ≤ r) {H₁ H₂ P q h b bx : ℝ → ℝ}
    (cs : Continuous (fun x => H₂ x*(P x*q x*(1+b x)+3*h x*bx x)-H₁ x*h L*b x))
    (cq : Continuous q) (ch : Continuous h)
    (hs : ∀ x ∈ Icc 0 L, |H₁ x| ≤ K ∧ |H₂ x| ≤ K ∧ |P x| ≤ K*r ∧
      0 ≤ q x ∧ |b x| ≤ 1 ∧ |b x| ≤ K*(h x)^2 ∧ |bx x| ≤ K*ε*|h x|)
    (hend : |h L| ≤ K*ε) (hq : (∫ x in 0..L, q x) ≤ K*ε*r)
    (hE : (∫ x in 0..L, (h x)^2) = r^2) :
    |∫ x in 0..L, H₂ x*(P x*q x*(1+b x)+3*h x*bx x)-H₁ x*h L*b x| ≤
      (3*K^3+3*K^2)*ε*r^2 := by
  have pw (x) (hx : x ∈ Icc 0 L) :
      |H₂ x*(P x*q x*(1+b x)+3*h x*bx x)-H₁ x*h L*b x| ≤
      (2*K^2*r)*q x + ((3*K^2+K^3)*ε)*(h x)^2 + 0 := by
    obtain ⟨h₁,h₂,hp,hqx,hb₁,hb,hbx⟩ := hs x hx
    have hsum : |1+b x| ≤ 2 := (abs_add_le ..).trans (by simpa using (by linarith : 1+|b x| ≤ 2))
    have hs' := abs_add_le (P x*q x*(1+b x)) (3*h x*bx x)
    norm_num [abs_mul,abs_of_nonneg hqx] at hs'
    have hinner : |P x*q x*(1+b x)+3*h x*bx x| ≤ (K*r)*q x*2+3*|h x| *(K*ε*|h x|) := by
      apply hs'.trans
      gcongr
    refine (abs_sub ..).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ K*((K*r)*q x*2+3*|h x| *(K*ε*|h x|)) + K*(K*ε)*(K*(h x)^2) := by gcongr
      _ = _ := by ring_nf; rw [sq_abs]; ring
  have hm := integral_majorant hL cs cq ch pw
  rw [hE] at hm
  calc
    _ ≤ _ := hm
    _ ≤ (2*K^2*r)*(K*ε*r)+((3*K^2+K^3)*ε)*r^2+0*L := by gcongr
    _ = _ := by ring

/-- The boundary Young inequality used for the primitive source h(L). -/
theorem right_source_absorption {κ B r v : ℝ} (hk : 0 ≤ κ) :
    2*κ*B*r*|v| ≤ κ*v^2/8 + 8*κ*B^2*r^2 := by
  nlinarith [mul_nonneg hk (sq_nonneg (8*B*r-|v|)), sq_abs v,
    show κ*|v|^2 = κ*v^2 by rw [sq_abs]]

/-- A single endpoint value of HₓₓₓPb−Hₓₓ(Pb)ₓ. The estimate also applies
at the right endpoint, where the primitive itself vanishes. -/
theorem boundary_remainder_bound {H₂ H₃ P h b bx K ε r : ℝ}
    (hK : 0 ≤ K) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (h₂ : |H₂| ≤ K) (h₃ : |H₃| ≤ K) (hp : |P| ≤ K*r)
    (hb : |b| ≤ K*ε*|h|) (hx : |bx| ≤ K*ε*|h|) :
    |H₃*P*b-H₂*(h*b+P*bx)| ≤ (K^2+K^3)*ε*(r^2+h^2) := by
  have hc : |h*b+P*bx| ≤ |h| *(K*ε*|h|)+(K*r)*(K*ε*|h|) := by
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    gcongr
  have hcross : 2*r*|h| ≤ r^2+h^2 := by nlinarith [sq_nonneg (r-|h|),sq_abs h]
  refine (abs_sub ..).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ K*(K*r)*(K*ε*|h|)+K*(|h| *(K*ε*|h|)+(K*r)*(K*ε*|h|)) := by gcongr
    _ = K^3*ε*(2*r*|h|)+K^2*ε*h^2 := by ring_nf; rw [sq_abs]
    _ ≤ K^3*ε*(r^2+h^2)+K^2*ε*(r^2+h^2) := by gcongr; nlinarith [sq_nonneg r]
    _ = _ := by ring

/-- The cubic-weight bulk remainder, including the right-endpoint source, is
controlled by O(κ r²)+κ h(L)²/8. Here r² is the actual integral of h². -/
theorem weight_bulk_bound {L K κ r : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hk : 0 ≤ κ) (hr : 0 ≤ r) {w w₁ w₃ P q h : ℝ → ℝ}
    (cs : Continuous (fun x => (w₁ x+w₃ x)*(P x)^2-3*w₁ x*(h x)^2+
       2*w x*P x*(h L+q x*(1+h x))))
    (cq : Continuous q) (ch : Continuous h)
    (hs : ∀ x ∈ Icc 0 L, |w x| ≤ 1 ∧ |w₁ x| ≤ K ∧ |w₁ x+w₃ x| ≤ K ∧
      |P x| ≤ K*r ∧ 0 ≤ q x ∧ |h x| ≤ 1)
    (hq : (∫ x in 0..L, q x) ≤ K*r)
    (hE : (∫ x in 0..L, (h x)^2) = r^2) :
    |κ*(∫ x in 0..L, (w₁ x+w₃ x)*(P x)^2-3*w₁ x*(h x)^2+
       2*w x*P x*(h L+q x*(1+h x)))| ≤
      (4*K^2+3*K+L*K^3+8*(L*K)^2)*κ*r^2 + κ*(h L)^2/8 := by
  have pw (x) (hx : x ∈ Icc 0 L) :
      |(w₁ x+w₃ x)*(P x)^2-3*w₁ x*(h x)^2+2*w x*P x*(h L+q x*(1+h x))| ≤
      (4*K*r)*q x+(3*K)*(h x)^2+(K*(K*r)^2+2*K*r*|h L|) := by
    obtain ⟨hw,hw₁,hw₃,hp,hqx,hh⟩ := hs x hx
    have hadd : |1+h x| ≤ 2 := (abs_add_le ..).trans (by simpa using (by linarith : 1+|h x| ≤ 2))
    have hsrc : |h L+q x*(1+h x)| ≤ |h L|+q x*2 := by
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg hqx]
      gcongr
    refine (abs_add_le ..).trans ((add_le_add (abs_sub ..) (le_refl _)).trans ?_)
    norm_num [abs_mul,abs_pow,sq_abs]
    have hP2 : (P x)^2 ≤ (K*r)^2 :=
      sq_le_sq' (by linarith [neg_le_abs (P x)]) (by linarith [le_abs_self (P x)])
    calc
      _ ≤ K*(K*r)^2+3*K*(h x)^2+2*1*(K*r)*(|h L|+q x*2) := by gcongr
      _ = _ := by ring
  have hm := integral_majorant hL cs cq ch pw
  rw [hE] at hm
  have hm' := hm.trans (show _ ≤ (4*K*r)*(K*r)+(3*K)*r^2+(K*(K*r)^2+2*K*r*|h L|)*L by gcongr)
  rw [abs_mul,abs_of_nonneg hk]
  have hy := @right_source_absorption κ (L*K) r (h L) hk
  nlinarith [mul_le_mul_of_nonneg_left hm' hk]

end KdVFull.Rotating
