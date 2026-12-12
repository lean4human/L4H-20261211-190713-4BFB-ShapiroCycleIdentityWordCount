import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Ring

namespace ShapiroWinding

theorem twoCrossings {circumference start finish : ℤ}
    (hC : 0 < circumference)
    (hTravel : finish = start - 2 * circumference) :
    finish / circumference = start / circumference - 2 := by
  rw [hTravel]
  have hShift : start - 2 * circumference = start + (-2) * circumference := by ring
  rw [hShift, Int.add_mul_ediv_right _ _ (ne_of_gt hC)]
  omega

theorem reconstructLengths {v d : ℕ} (hv : 3 ≤ v) (hd0 : 1 ≤ d) (hd1 : d < v) :
    (d - 1) + (v - 2) + (v - 1 - d) = 2 * (v - 2) ∧
    v - 1 - d < v - 2 + 1 := by
  omega

theorem minimumLengthClassifies
    {v : ℤ} {forwardCross backwardCross forwardSingle backwardSingle neither : ℕ}
    (hCross : (forwardCross : ℤ) - (backwardCross : ℤ) = 2)
    (hTravel : (forwardSingle : ℤ) - (backwardSingle : ℤ) +
        2 * ((forwardCross : ℤ) - (backwardCross : ℤ)) = 2 * v)
    (hLength : (forwardCross : ℤ) + (backwardCross : ℤ) +
        (forwardSingle : ℤ) + (backwardSingle : ℤ) + (neither : ℤ) = 2 * v - 2) :
    forwardCross = 2 ∧ backwardCross = 0 ∧ backwardSingle = 0 ∧ neither = 0 := by
  omega

theorem singleMoves {v a : ℕ} (h : a + 2 = v) : a = v - 2 := by
  omega


theorem quotient_after_shift {v d shift carry : ℤ} (hv : 0 < v)
    (lo : 0 ≤ d % v + shift - carry * v) (hi : d % v + shift - carry * v < v) :
    (d + shift) / v = d / v + carry := by
  have split : d + shift =
      (d % v + shift - carry * v) + (d / v + carry) * v := by
    rw [add_mul]
    have hd := Int.emod_add_ediv_mul d v
    omega
  rw [split, Int.add_mul_ediv_right _ _ (ne_of_gt hv), Int.ediv_eq_zero_of_lt lo hi, zero_add]

theorem quotient_no_crossing {v d shift : ℤ} (hv : 0 < v)
    (hshiftLo : -1 ≤ shift) (hshiftHi : shift ≤ 1)
    (before : d % v ≠ 0) (after : (d + shift) % v ≠ 0) :
    (d + shift) / v = d / v := by
  have lo := Int.emod_nonneg d (ne_of_gt hv)
  have hi := Int.emod_lt_of_pos d hv
  have split : d + shift = (d % v + shift) + (d / v) * v := by
    have hd := Int.emod_add_ediv_mul d v
    omega
  have hzero : d % v + shift ≠ v := by
    intro atEnd
    apply after
    rw [split, Int.add_mul_emod_self_right, atEnd, Int.emod_self]
  have quot := quotient_after_shift (carry := 0) (d := d) (shift := shift) hv
    (by simp; omega) (by simp; omega)
  simpa using quot

theorem quotient_forward_crossing {v d : ℤ} (hv : 3 ≤ v) (before : d % v = 1) :
    (d - 2) / v = d / v - 1 := by
  have quot := quotient_after_shift (carry := -1) (d := d) (shift := -2) (by omega : 0 < v)
    (by simp [before]; omega) (by simp [before])
  simpa [sub_eq_add_neg] using quot

theorem quotient_backward_crossing {v d : ℤ} (hv : 3 ≤ v) (before : d % v = v - 1) :
    (d + 2) / v = d / v + 1 := by
  apply quotient_after_shift (by omega)
  · simp [before]
    omega
  · simp [before]
    omega

end ShapiroWinding
