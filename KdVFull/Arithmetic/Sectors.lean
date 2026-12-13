module
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace KdVFull.Arithmetic

def latticeNorm (z : ℤ × ℤ) := z.1^2 + z.1*z.2 + z.2^2
def inSector (z : ℤ × ℤ) := 0 < z.1 ∧ 0 ≤ z.2

/-- Multiplication by the six units in the lattice basis (1, exp(iπ/3)). -/
def rotate (i : Fin 6) (z : ℤ × ℤ) : ℤ × ℤ :=
  let (a,b) := z
  match i with
  | 0 => (a,b)
  | 1 => (-b,a+b)
  | 2 => (-a-b,a)
  | 3 => (-a,-b)
  | 4 => (b,-a-b)
  | _ => (a+b,-a)

def unrotate (z : ℤ × ℤ) : Fin 6 × (ℤ × ℤ) :=
  let (x,y) := z
  if 0 < x ∧ 0 ≤ y then (0,(x,y))
  else if x ≤ 0 ∧ 0 < x+y then (1,(x+y,-x))
  else if 0 < y ∧ x+y ≤ 0 then (2,(y,-x-y))
  else if x < 0 ∧ y ≤ 0 then (3,(-x,-y))
  else if 0 ≤ x ∧ x+y < 0 then (4,(-x-y,x))
  else (5,(-y,x+y))

theorem rotate_norm (i : Fin 6) (z : ℤ × ℤ) : latticeNorm (rotate i z) = latticeNorm z := by
  obtain ⟨x,y⟩ := z
  fin_cases i <;> simp [rotate,latticeNorm] <;> ring

theorem unrotate_rotate (i : Fin 6) {z : ℤ × ℤ} (hz : inSector z) :
    unrotate (rotate i z) = (i,z) := by
  rcases z with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := hz
  change 0 < x at hx
  change 0 ≤ y at hy
  fin_cases i <;> simp [rotate,unrotate] <;> split_ifs <;> simp_all <;> omega

theorem rotate_unrotate (z : ℤ × ℤ) :
    rotate (unrotate z).1 (unrotate z).2 = z := by
  rcases z with ⟨x,y⟩
  simp only [unrotate]
  split_ifs <;> simp [rotate]
  all_goals omega

theorem unrotate_sector {z : ℤ × ℤ} (hz : z ≠ (0,0)) : inSector (unrotate z).2 := by
  rcases z with ⟨x,y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact hz (by rw [h.1,h.2])
  simp only [unrotate]
  split_ifs <;> simp [inSector] <;> omega

/-- Exact sector decomposition at each nonzero represented norm. The
half-open sector contains one boundary representative iff Q is a square. -/
def sectorEquiv (Q : ℤ) (hQ : Q ≠ 0) :
    (Fin 6 × {z // inSector z ∧ latticeNorm z = Q}) ≃ {z // latticeNorm z = Q} where
  toFun v := ⟨rotate v.1 v.2.1,(rotate_norm ..).trans v.2.2.2⟩
  invFun z := ( (unrotate z.1).1, ⟨(unrotate z.1).2,unrotate_sector (by
    intro hz
    exact hQ (by simpa [hz,latticeNorm] using z.2.symm)),
    (rotate_norm (unrotate z.1).1 (unrotate z.1).2).symm.trans
      (by rw [rotate_unrotate,z.2])⟩ )
  left_inv := by
    rintro ⟨i,⟨z,hz⟩⟩
    apply Prod.ext
    · change (unrotate (rotate i z)).1 = i
      rw [unrotate_rotate i hz.1]
    · apply Subtype.ext
      change (unrotate (rotate i z)).2 = z
      rw [unrotate_rotate i hz.1]
  right_inv z := Subtype.ext (rotate_unrotate z.1)

theorem boundary_iff_square {Q : ℤ} :
    (∃ z, inSector z ∧ z.2 = 0 ∧ latticeNorm z = Q) ↔ ∃ n : ℤ, 0 < n ∧ Q = n^2 := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,_⟩,hb,hQ⟩
    change b = 0 at hb
    subst b
    exact ⟨a,ha,by simpa [latticeNorm] using hQ.symm⟩
  · rintro ⟨n,hn,rfl⟩
    exact ⟨(n,0),⟨hn,le_rfl⟩,rfl,by simp [latticeNorm]⟩

end KdVFull.Arithmetic
