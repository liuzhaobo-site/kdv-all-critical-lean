module
public import KdVFull.Literature.ProfileShooting
public import KdVFull.Literature.ExplicitWave

@[expose] public section
noncomputable section
open Set KdVFull.Static.CubicProfiles
namespace KdVFull.Literature
open CC04

/-- The original CC04 wave (2.81), together with solutions of all four
forced boundary problems (2.53)–(2.73), has zero terminal slope difference.
The tuple exists for every parameter in the paper's resolvent-defined Σ. -/
theorem explicit_cc04_profiles (n : ℕ) (hn : 0<n) {a : ℝ}
    (ha : a ∈ admissibleParameters (2*Real.pi*n)) :
    ∃ P : BoundaryValueProfiles (2*Real.pi*n) a,
      P.y=printedWave (2*Real.pi*n) a ∧ P.endpointDifference=0 := by
  let L : ℝ := 2*Real.pi*n
  have hL : 0<L := by dsimp [L]; positivity
  let y := printedWave L a
  obtain ⟨hy,y0,yL,ny⟩ := printedWave_spec hL ha
  obtain ⟨z,bz,hz⟩ := forced_profile_exists hL ha.2.2 (-(y*D y))
  obtain ⟨φ,bφ,hφ⟩ := forced_profile_exists hL ha.2.1 (y*sinProfile)
  obtain ⟨ψ,bψ,hψ⟩ := forced_profile_exists hL ha.2.2 (z*sinProfile)
  obtain ⟨δ,bδ,hδ⟩ := forced_profile_exists hL ha.2.2 (y*D φ)
  let P : BoundaryValueProfiles L a := {
    y := y, z := z, phi := φ, psi := ψ, delta := δ
    yODE := fun x _ => hy x, y0 := y0, yL := yL, yNonzero := ny
    zODE := fun x _ => by
      have e := hz x
      rw [map_neg,map_mul] at e
      linear_combination e
    zBoundary := bz
    phiODE := fun x _ => by simpa only [map_mul,evalSin] using hφ x
    phiBoundary := bφ
    psiODE := fun x _ => by simpa only [map_mul,evalSin] using hψ x
    psiBoundary := bψ
    deltaODE := fun x _ => by simpa only [map_mul] using hδ x
    deltaBoundary := bδ }
  exact ⟨P,rfl,P.endpointDifference_eq_zero n hn rfl ha⟩

end KdVFull.Literature
