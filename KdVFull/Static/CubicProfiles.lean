module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Set
open scoped ContDiff

namespace KdVFull.Static.CubicProfiles

/-- Smooth complex profiles on the real line. The differential equations below
are imposed only on the open spatial interval. -/
def profiles : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' c := show ContDiff ℝ ∞ (fun _ : ℝ => c) from contDiff_const
  zero_mem' := show ContDiff ℝ ∞ (fun _ : ℝ => (0:ℂ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : ℝ => (1:ℂ)) from contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  mul_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.mul hg

abbrev S := ↥profiles
def D (f : S) : S := ⟨deriv f.val, (contDiff_infty_iff_deriv.mp f.property).2⟩
def C (c : ℂ) : S := algebraMap ℂ profiles c
def eval (x : ℝ) : S →+* ℂ := (Pi.evalRingHom (fun _ : ℝ => ℂ) x).comp profiles.val.toRingHom
def K (f : S) := D f + D (D (D f))
def W (f g : S) := f*D g-D f*g
def U (ell : ℂ) (w y : S) := C ((3*ell)⁻¹)*W w y
def V (ell : ℂ) (w y z : S) := C ((6*ell)⁻¹)*(W w z+W (U ell w y) y)

theorem eval_const (x : ℝ) (c : ℂ) : eval x (C c) = c := rfl

theorem D_add (f g : S) : D (f+g) = D f + D g := by
  ext x
  exact deriv_add ((contDiff_infty_iff_deriv.mp f.property).1 x)
    ((contDiff_infty_iff_deriv.mp g.property).1 x)

theorem D_sub (f g : S) : D (f-g) = D f - D g := by
  ext x
  exact deriv_sub ((contDiff_infty_iff_deriv.mp f.property).1 x)
    ((contDiff_infty_iff_deriv.mp g.property).1 x)

theorem D_mul (f g : S) : D (f*g) = D f*g + f*D g := by
  ext x
  exact deriv_mul ((contDiff_infty_iff_deriv.mp f.property).1 x)
    ((contDiff_infty_iff_deriv.mp g.property).1 x)

theorem D_const (c : ℂ) : D (C c) = 0 := by
  ext x
  exact deriv_const x c

theorem KWr (f g : S) :
    K (W f g) = W (K f) g + W f (K g) + 3*(D f*K g-K f*D g) := by
  simp only [K,W,D_add,D_sub,D_mul]
  ring

theorem DWr (f g : S) : D (W f g) = f*D (D g)-D (D f)*g := by
  simp only [W,D_sub,D_mul]
  ring

theorem Dscale (c : ℂ) (f : S) : D (C c*f) = C c*D f := by simp [D_mul,D_const]
theorem Kscale (c : ℂ) (f : S) : K (C c*f) = C c*K f := by simp only [K,Dscale]; ring
theorem Kadd (f g : S) : K (f+g) = K f+K g := by simp only [K,D_add]; ring
theorem Ksub (f g : S) : K (f-g) = K f-K g := by simp only [K,D_sub]; ring

/-- Two profiles that agree on an open interval have identical spatial
derivatives there. -/
theorem localD {s : Set ℝ} (hs : IsOpen s) {f g : S}
    (h : ∀ x ∈ s, eval x f = eval x g) {x : ℝ} (hx : x ∈ s) :
    eval x (D f) = eval x (D g) := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hs.mem_nhds hx] with t ht
  exact h t ht

theorem dU (ell : ℂ) (w y : S) :
    D (U ell w y) = C ((3*ell)⁻¹)*(w*D (D y)-D (D w)*y) := by rw [U,Dscale,DWr]

/-- First inhomogeneous profile equation, pointwise on the original open set. -/
theorem uEquation {s : Set ℝ} (hs : IsOpen s) {ell : ℂ} (hn : ell ≠ 0) {w y : S}
    (hw : ∀ x ∈ s, eval x (K w) = 0)
    (hy : ∀ x ∈ s, eval x (K y) = -ell * eval x y)
    (x : ℝ) (hx : x ∈ s) :
    eval x (K (U ell w y)) = -ell*eval x (U ell w y)-eval x y*eval x (D w) := by
  have hkw := localD hs (f := K w) (g := C 0) (fun t ht => hw t ht) hx
  have hky := localD hs (f := K y) (g := C (-ell)*y)
    (fun t ht => by simpa only [map_mul,eval_const] using hy t ht) hx
  rw [D_const,map_zero] at hkw
  rw [Dscale,map_mul,eval_const] at hky
  simp only [U,Kscale,KWr]
  simp only [W,map_mul,map_sub,map_add,map_ofNat,eval_const,
    hw x hx,hy x hx,hkw,hky]
  field_simp [hn]
  ring

/-- Second inhomogeneous profile equation. Only the static mode and the
two differential equations for y,z are inputs. -/
theorem vEquation {s : Set ℝ} (hs : IsOpen s) {ell : ℂ} (hn : ell ≠ 0) {w y z : S}
    (hw : ∀ x ∈ s, eval x (K w) = 0) (hy : ∀ x ∈ s, eval x (K y) = -ell * eval x y)
    (hz : ∀ x ∈ s, eval x (K z) = -(2*ell)*eval x z-eval x y*eval x (D y))
    (x : ℝ) (hx : x ∈ s) :
    eval x (K (V ell w y z)) =
      -(2*ell)*eval x (V ell w y z)-eval x z*eval x (D w)-eval x y*eval x (D (U ell w y)) := by
  have hu := uEquation hs hn hw hy
  have hkw := localD hs (f := K w) (g := C 0) (fun t ht => hw t ht) hx
  have hky := localD hs (f := K y) (g := C (-ell)*y)
    (fun t ht => by simpa only [map_mul,eval_const] using hy t ht) hx
  have hkz := localD hs (f := K z) (g := C (-(2*ell))*z - y*D y)
    (fun t ht => by simpa only [map_mul,map_sub,eval_const] using hz t ht) hx
  have hku := localD hs (f := K (U ell w y)) (g := C (-ell)*U ell w y -y*D w)
    (fun t ht => by simpa only [map_mul,map_sub,eval_const] using hu t ht) hx
  rw [D_const,map_zero] at hkw
  rw [Dscale,map_mul,eval_const] at hky
  simp only [D_sub,D_mul,D_const,map_zero,map_mul,map_sub,map_add,eval_const] at hkz hku
  simp only [V,Kscale,Kadd,KWr]
  simp only [W,map_mul,map_sub,map_add,map_ofNat,eval_const,
    hw x hx,hy x hx,hz x hx,hu x hx,hkw,hky,hkz,hku]
  simp only [dU]
  simp only [U,W,map_mul,map_sub,eval_const]
  field_simp [hn]
  ring

/-- Boundary jets of both constructed functions at each common Dirichlet point.
The fixed static profile has its first derivative zero there as well. -/
theorem endpoint {ell : ℂ} {w y z : S} {x : ℝ}
    (hw : eval x w = 0) (hdw : eval x (D w) = 0) (hy : eval x y = 0) (hz : eval x z = 0) :
    eval x (U ell w y) = 0 ∧ eval x (D (U ell w y)) = 0 ∧
    eval x (V ell w y z) = 0 ∧ eval x (D (V ell w y z)) = 0 := by
  simp [U,V,D_add,W,map_mul,map_sub,map_add,hw,hdw,hy,hz,D_sub,D_mul,D_const]

/-- Boundary domain used in (2.54), (2.65), and (2.73) of Coron–Crépeau. -/
def boundary (L : ℝ) (f : S) : Prop :=
  eval 0 f = 0 ∧ eval L f = 0 ∧ eval 0 (D f) = eval L (D f)

/-- Uniqueness input associated to a parameter outside the spectrum of
the periodic-slope Dirichlet operator. Profiles are identified on [0,L]. -/
def uniqueBVP (L : ℝ) (ell : ℂ) : Prop :=
  ∀ f g : S, boundary L f → boundary L g →
    (∀ x ∈ Ioo 0 L, eval x (K f)+ell*eval x f = eval x (K g)+ell*eval x g) →
    EqOn f.val g.val (Icc 0 L)

/-- The homogeneous-kernel criterion suffices for uniqueness for every forcing.
It only tests the periodic-slope Dirichlet domain at the given parameter. -/
theorem uniqueOfTrivialKernel {L : ℝ} {ell : ℂ}
    (hinj : ∀ f : S, boundary L f →
      (∀ x ∈ Ioo 0 L, eval x (K f) + ell*eval x f = 0) →
      ∀ x ∈ Icc 0 L, eval x f = 0) : uniqueBVP L ell := by
  intro f g bf bg he x hx
  obtain ⟨f0,fL,fd⟩ := bf
  obtain ⟨g0,gL,gd⟩ := bg
  have bfg : boundary L (f-g) := by simp [boundary,D_sub,map_sub,f0,fL,g0,gL,fd,gd]
  have he0 : ∀ t ∈ Ioo 0 L, eval t (K (f-g)) + ell*eval t (f-g) = 0 := by
    intro t ht
    rw [Ksub,map_sub,map_sub]
    linear_combination he t ht
  have h := hinj (f-g) bfg he0 x hx
  change eval x f = eval x g
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

theorem derivativeAgrees {L : ℝ} (hL : 0 < L) {f g : S} (he : EqOn f.val g.val (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) : eval x (D f) = eval x (D g) := by
  have hset := uniqueDiffOn_Icc hL x hx
  have hf := ((contDiff_infty_iff_deriv.mp f.property).1 x).derivWithin hset
  have hg := ((contDiff_infty_iff_deriv.mp g.property).1 x).derivWithin hset
  exact hf.symm.trans ((derivWithin_congr he (he hx)).trans hg)

/-- Identification with the three cited inhomogeneous BVPs and the terminal
slope difference in Lemma 11. The two resolvent uniqueness statements and
the original BVP data are explicit premises. -/
theorem lemma11Endpoint {L : ℝ} (hL : 0 < L) {ell : ℂ} (hn : ell ≠ 0)
    {w y z phi psi delta : S}
    (hw : ∀ x ∈ Ioo 0 L, eval x (K w) = 0)
    (hy : ∀ x ∈ Ioo 0 L, eval x (K y) = -ell * eval x y)
    (hz : ∀ x ∈ Ioo 0 L, eval x (K z) = -(2*ell)*eval x z-eval x y*eval x (D y))
    (atZero : eval 0 w = 0 ∧ eval 0 (D w) = 0 ∧ eval 0 y = 0 ∧ eval 0 z = 0)
    (atL : eval L w = 0 ∧ eval L (D w) = 0 ∧ eval L y = 0 ∧ eval L z = 0)
    (hphi : ∀ x ∈ Ioo 0 L, eval x (K phi)+ell*eval x phi = eval x y*eval x (D w))
    (hpsi : ∀ x ∈ Ioo 0 L, eval x (K psi)+(2*ell)*eval x psi = eval x z*eval x (D w))
    (hdelta : ∀ x ∈ Ioo 0 L, eval x (K delta)+(2*ell)*eval x delta = eval x y*eval x (D phi))
    (bphi : boundary L phi) (bpsi : boundary L psi) (bdelta : boundary L delta)
    (unique1 : uniqueBVP L ell) (unique2 : uniqueBVP L (2*ell)) :
    EqOn (U ell w y).val (C (-1)*phi).val (Icc 0 L) ∧
    EqOn (V ell w y z).val (delta-psi).val (Icc 0 L) ∧
    eval L (D delta)-eval L (D psi) = 0 := by
  obtain ⟨w0,dw0,y0,z0⟩ := atZero
  obtain ⟨wL,dwL,yL,zL⟩ := atL
  obtain ⟨u0,du0,v0,dv0⟩ := endpoint (ell := ell) w0 dw0 y0 z0
  obtain ⟨uL,duL,vL,dvL⟩ := endpoint (ell := ell) wL dwL yL zL
  have hu : EqOn (U ell w y).val (C (-1)*phi).val (Icc 0 L) := by
    apply unique1 _ _ ⟨u0,uL,du0.trans duL.symm⟩
    · obtain ⟨h0,h1,h2⟩ := bphi
      simp [boundary,Dscale,map_mul,eval_const,h0,h1,h2]
    · intro x hx
      rw [Kscale,map_mul,map_mul,eval_const, uEquation isOpen_Ioo hn hw hy x hx]
      linear_combination hphi x hx
  have hv : EqOn (V ell w y z).val (delta-psi).val (Icc 0 L) := by
    apply unique2 _ _ ⟨v0,vL,dv0.trans dvL.symm⟩
    · obtain ⟨a,b,c⟩ := bpsi
      obtain ⟨d,e,f⟩ := bdelta
      simp [boundary,D_sub,map_sub,a,b,c,d,e,f]
    · intro x hx
      have hdu := derivativeAgrees hL hu (Ioo_subset_Icc_self hx)
      rw [Dscale,map_mul,eval_const] at hdu
      rw [Ksub,map_sub,map_sub,vEquation isOpen_Ioo hn hw hy hz x hx,hdu]
      linear_combination hpsi x hx - hdelta x hx
  refine ⟨hu,hv,?_⟩
  have dh := derivativeAgrees hL hv (right_mem_Icc.mpr hL.le)
  simpa [D_sub,map_sub,dvL] using dh.symm

def cosProfile : S :=
  ⟨fun x => (Real.cos x : ℂ), by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ Real.cos)
    exact Complex.ofRealCLM.contDiff.comp Real.contDiff_cos⟩
def sinProfile : S :=
  ⟨fun x => (Real.sin x : ℂ), by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ Real.sin)
    exact Complex.ofRealCLM.contDiff.comp Real.contDiff_sin⟩
def staticProfile : S := C 1-cosProfile

theorem evalSin (x : ℝ) : eval x sinProfile = (Real.sin x : ℂ) := rfl

theorem derivativeCos : D cosProfile = C (-1)*sinProfile := by
  ext x
  change deriv (fun t : ℝ => (Real.cos t : ℂ)) x = (-1:ℂ)*Real.sin x
  simpa using (Real.hasDerivAt_cos x).ofReal_comp.deriv

theorem derivativeSin : D sinProfile = cosProfile := by
  ext x
  exact (Real.hasDerivAt_sin x).ofReal_comp.deriv

theorem derivativeStatic : D staticProfile = sinProfile := by
  rw [staticProfile,D_sub,D_const,derivativeCos]
  ext x
  change (0:ℂ)-(-1)*Real.sin x = Real.sin x
  ring

theorem staticEquation : K staticProfile = 0 := by
  rw [K,derivativeStatic,derivativeSin,derivativeCos]
  ext x
  change (Real.sin x : ℂ) + (-1)*Real.sin x = 0
  ring

/-- For every free critical length 2πn, both traces of the static wave
vanish. This supplies the fixed-profile data in `lemma11Endpoint`. -/
theorem staticEndpoints (n : ℕ) :
    eval 0 staticProfile = 0 ∧ eval 0 (D staticProfile) = 0 ∧
    eval (2*Real.pi*n) staticProfile = 0 ∧ eval (2*Real.pi*n) (D staticProfile) = 0 := by
  rw [derivativeStatic]
  change 1-(Real.cos 0 : ℂ) = 0 ∧ (Real.sin 0 : ℂ) = 0 ∧
    1-(Real.cos (2*Real.pi*n) : ℂ) = 0 ∧ (Real.sin (2*Real.pi*n) : ℂ) = 0
  have hs : Real.sin (n*(2*Real.pi)) = 0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 n
  rw [mul_comm (2*Real.pi) (n:ℝ), Real.cos_nat_mul_two_pi, hs, Real.cos_zero, Real.sin_zero]
  simp

/-- Critical-length specialization of the comparison with CC04 Lemma 11.
The forcing weights are literally sin(x). Only the two homogeneous-kernel
conditions and the five named classical boundary-value profiles are required. -/
theorem endpointDifferenceAtCriticalLength (n : ℕ) (hn : 0 < n) {ell : ℂ} (hnz : ell ≠ 0)
    {L : ℝ} (hL : L = 2*Real.pi*n) (y z phi psi delta : S)
    (hy : ∀ x ∈ Ioo 0 L, eval x (K y) = -ell * eval x y)
    (hz : ∀ x ∈ Ioo 0 L, eval x (K z) = -(2*ell)*eval x z-eval x y*eval x (D y))
    (yz0 : eval 0 y = 0 ∧ eval 0 z = 0) (yzL : eval L y = 0 ∧ eval L z = 0)
    (hphi : ∀ x ∈ Ioo 0 L, eval x (K phi)+ell*eval x phi = eval x y*(Real.sin x:ℂ))
    (hpsi : ∀ x ∈ Ioo 0 L, eval x (K psi)+(2*ell)*eval x psi = eval x z*(Real.sin x:ℂ))
    (hdelta : ∀ x ∈ Ioo 0 L, eval x (K delta)+(2*ell)*eval x delta = eval x y*eval x (D phi))
    (bphi : boundary L phi) (bpsi : boundary L psi) (bdelta : boundary L delta)
    (hinj : ∀ k ∈ ({ell, 2*ell} : Set ℂ), ∀ f : S, boundary L f →
      (∀ x ∈ Ioo 0 L, eval x (K f)+k*eval x f = 0) → ∀ x ∈ Icc 0 L, eval x f = 0) :
    deriv delta.val L - deriv psi.val L = 0 := by
  subst L
  obtain ⟨w0,dw0,wL,dwL⟩ := staticEndpoints n
  have hpos : 0 < 2*Real.pi*(n:ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Nat.cast_pos.mpr hn)
  have h := lemma11Endpoint (w := staticProfile) hpos hnz
    (by intros; rw [staticEquation,map_zero]) hy hz
    ⟨w0,dw0,yz0⟩ ⟨wL,dwL,yzL⟩
    (by simpa only [derivativeStatic,evalSin] using hphi)
    (by simpa only [derivativeStatic,evalSin] using hpsi)
    hdelta bphi bpsi bdelta
    (uniqueOfTrivialKernel (hinj ell (by simp))) (uniqueOfTrivialKernel (hinj (2*ell) (by simp)))
  exact h.2.2

end KdVFull.Static.CubicProfiles
