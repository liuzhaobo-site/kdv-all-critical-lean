module
public import KdVFull.Spectrum.UnobservableComplex

@[expose] public section
noncomputable section
open Set MeasureTheory KdV Complex Module
open scoped InnerProductSpace ComplexConjugate
namespace KdVFull.Spectrum

private theorem inner_embed {L : ℝ} (x y : IntervalL2 L) :
    ⟪embedReal L x,embedReal L y⟫_ℂ=(⟪x,y⟫_ℝ:ℂ) := by
  rw [L2.inner_def,L2.inner_def,←integral_complex_ofReal]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL x,Complex.ofRealCLM.coeFn_compLpL y] with t a b
  change embedReal L x t=(x t:ℂ) at a
  change embedReal L y t=(y t:ℂ) at b
  simp [RCLike.inner_apply,a,b]

private theorem inner_parts {L : ℝ} (x y : IntervalCL2 L) :
    ⟪x,y⟫_ℂ=(⟪rePart L x,rePart L y⟫_ℝ:ℂ)+(⟪imPart L x,imPart L y⟫_ℝ:ℂ)+
      I*((⟪rePart L x,imPart L y⟫_ℝ:ℂ)-(⟪imPart L x,rePart L y⟫_ℝ:ℂ)) := by
  have dec (z : IntervalCL2 L) : z=embedReal L (rePart L z)+I • embedReal L (imPart L z) :=
    complex_ext (by simp [re_complex_smul]) (by simp [im_complex_smul])
  conv_lhs => rw [dec x,dec y]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,inner_embed,Complex.conj_I]
  linear_combination -((⟪imPart L x,imPart L y⟫_ℝ:ℂ))*I_sq

/-- Multiplication of the complexified spatial generator by i produces
a genuine finite-dimensional Hermitian operator on the physical L² space. -/
def hermitianGenerator {L T : ℝ} (hL : 0 < L) (hT : 0 < T) := I • complexGenerator hL hT

theorem hermitianGenerator_symmetric {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (hermitianGenerator hL hT).IsSymmetric := by
  let D := conservativeGenerator hL hT
  let G := complexGenerator hL hT
  let e := partsEquiv hL hT
  intro x y
  change ⟪I • (G x).val,y.val⟫_ℂ=⟪x.val,I • (G y).val⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,inner_parts,inner_parts]
  obtain ⟨xr,xi⟩ := complexGenerator_parts hL hT x
  obtain ⟨yr,yi⟩ := complexGenerator_parts hL hT y
  change rePart L (G x).val=(D (e x).1).val at xr
  change imPart L (G x).val=(D (e x).2).val at xi
  change rePart L (G y).val=(D (e y).1).val at yr
  change imPart L (G y).val=(D (e y).2).val at yi
  rw [xr,xi,yr,yi]
  change -I*((⟪D (e x).1,(e y).1⟫_ℝ:ℂ)+(⟪D (e x).2,(e y).2⟫_ℝ:ℂ)+I*((⟪D (e x).1,(e y).2⟫_ℝ:ℂ)-(⟪D (e x).2,(e y).1⟫_ℝ:ℂ)))=
    I*((⟪(e x).1,D (e y).1⟫_ℝ:ℂ)+(⟪(e x).2,D (e y).2⟫_ℝ:ℂ)+I*((⟪(e x).1,D (e y).2⟫_ℝ:ℂ)-(⟪(e x).2,D (e y).1⟫_ℝ:ℂ)))
  simp only [D,conservative_skew,ofReal_neg]
  ring

end KdVFull.Spectrum
