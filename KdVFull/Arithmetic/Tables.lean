module
public import KdVFull.Arithmetic.Representations
public import KdVFull.Arithmetic.Frequency

@[expose] public section
namespace KdVFull.Arithmetic

/-- Each row certifies *all* positively ordered pairs in the square-root
search box, as well as the numerator associated with each upper-sector pair. -/
def row (Q : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((reps Q).filter (fun z => z.2 ≤ z.1)).image
    (fun z => (z,frequencyNumerator z.1 z.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem five_rows :
    row 21 = {((4,1),162)} ∧ row 39 = {((5,2),324)} ∧
    row 63 = {((6,3),540)} ∧ row 147 = {((11,2),3240),((7,7),0)} ∧
    row 273 = {((16,1),8910),((11,8),2430)} ∧
    [(reps 21).card,(reps 39).card,(reps 63).card,(reps 147).card,(reps 273).card]
      = [2,2,2,3,4] := by decide +kernel

end KdVFull.Arithmetic
