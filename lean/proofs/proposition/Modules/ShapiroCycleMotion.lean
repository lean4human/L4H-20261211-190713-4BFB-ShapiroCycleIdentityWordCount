import ShapiroCycleFlux
import ShapiroWindingArithmetic

namespace ShapiroCycleMotion

open ShapiroCycleFlux

theorem rotate_value {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    ((finRotate n a).val : ℤ) = ((a.val : ℤ) + 1) % (n : ℤ) := by
  have := a.neZero
  rw [finRotate_apply, Fin.val_add]
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem lift_step {n : ℕ} (hn : 3 ≤ n) (position edge : Fin n) (lift : ℤ)
    (hlift : lift % (n : ℤ) = position.val) :
    (lift + velocity (finRotate n) position edge) % (n : ℤ) =
      (step (finRotate n) position edge).val := by
  have hedge := finRotate_not_fixed hn edge
  have hnormal : (edge.val : ℤ) % (n : ℤ) = edge.val :=
    Int.emod_eq_of_lt (by omega) (by have := edge.isLt; omega)
  by_cases hstart : position = edge
  · subst position
    simp [-finRotate_apply, velocity, atVertex, step, Ne.symm hedge]
    rw [rotate_value hn, Int.add_emod lift, Int.add_emod (edge.val : ℤ), hlift]
    simp [hnormal]
  · by_cases hanother : position = finRotate n edge
    · subst position
      simp [-finRotate_apply, velocity, atVertex, step, hedge]
      have hmod : lift % (n : ℤ) = ((edge.val : ℤ) + 1) % (n : ℤ) :=
        hlift.trans (rotate_value hn edge)
      have hcong :
          (lift + -1) % (n : ℤ) = ((edge.val : ℤ) + 1 + -1) % (n : ℤ) := by
        rw [Int.add_emod lift, Int.add_emod ((edge.val : ℤ) + 1), hmod]
      rw [hcong]
      simp [hnormal]
    · simpa [-finRotate_apply, velocity, atVertex, step, hstart, hanother, Equiv.swap_apply_of_ne_of_ne] using hlift

theorem lift_word {n : ℕ} (hn : 3 ≤ n) (position : Fin n) (word : List (Fin n))
    (lift : ℤ) (hlift : lift % (n : ℤ) = position.val) :
    (lift + displacement (finRotate n) position word) % (n : ℤ) =
      (endpoint (finRotate n) position word).val := by
  induction word generalizing position lift with
  | nil => simpa [displacement, endpoint] using hlift
  | cons edge rest ih =>
      simp only [displacement, endpoint, ← Int.add_assoc]
      apply ih
      exact lift_step hn position edge lift hlift

theorem difference_residue {n : ℕ} (x y : Fin n) (liftX liftY : ℤ)
    (hx : liftX % (n : ℤ) = x.val) (hy : liftY % (n : ℤ) = y.val) :
    (liftY - liftX) % (n : ℤ) = ((y.val : ℤ) - x.val) % (n : ℤ) := by
  rw [Int.sub_emod, hx, hy]

theorem distinct_difference {n : ℕ} {x y : Fin n} (hne : x ≠ y)
    {liftX liftY : ℤ} (hx : liftX % (n : ℤ) = x.val) (hy : liftY % (n : ℤ) = y.val) :
    (liftY - liftX) % (n : ℤ) ≠ 0 := by
  intro hdiff
  rw [difference_residue x y liftX liftY hx hy] at hdiff
  have hmod := Int.emod_add_ediv_mul ((y.val : ℤ) - x.val) (n : ℤ)
  rw [hdiff, zero_add] at hmod
  have hbound : -(n : ℤ) < (y.val : ℤ) - x.val ∧ (y.val : ℤ) - x.val < n := by
    have := x.isLt
    have := y.isLt
    omega
  have hq : ((y.val : ℤ) - x.val) / (n : ℤ) = 0 := by
    rcases lt_trichotomy (((y.val : ℤ) - x.val) / (n : ℤ)) 0 with small | zero | large
    · have hh : (((y.val : ℤ) - x.val) / (n : ℤ)) * n ≤ (-1) * n :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · exact zero
    · have hh : (1 : ℤ) * n ≤ (((y.val : ℤ) - x.val) / (n : ℤ)) * n :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  rw [hq, zero_mul] at hmod
  exact hne (Fin.ext (by omega))


def gap {n : ℕ} (x y : Fin n) : ℤ := ((y.val : ℤ) - x.val) % (n : ℤ)

def crossing {n : ℕ} (x y edge : Fin n) : ℤ :=
  if x = edge ∧ y = finRotate n edge then 1
  else if y = edge ∧ x = finRotate n edge then -1
  else 0

theorem velocity_cases {n : ℕ} (hn : 3 ≤ n) (position edge : Fin n) :
    velocity (finRotate n) position edge =
      if position = edge then 1 else if position = finRotate n edge then -1 else 0 := by
  by_cases h : position = edge
  · subst position
    simp [-finRotate_apply, velocity, atVertex, Ne.symm (finRotate_not_fixed hn edge)]
  · by_cases h' : position = finRotate n edge
    · simp [-finRotate_apply, velocity, atVertex, h', finRotate_not_fixed hn edge]
    · simp [-finRotate_apply, velocity, atVertex, h, h']

theorem gap_rotate {n : ℕ} (hn : 3 ≤ n) (edge : Fin n) : gap edge (finRotate n edge) = 1 := by
  unfold gap
  rw [rotate_value hn, Int.emod_sub_emod, show (edge.val : ℤ) + 1 - edge.val = 1 by omega]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem gap_rotate_rev {n : ℕ} (hn : 3 ≤ n) (edge : Fin n) :
    gap (finRotate n edge) edge = (n : ℤ) - 1 := by
  unfold gap
  rw [rotate_value hn, Int.sub_emod_emod, show (edge.val : ℤ) - (edge.val + 1) = -1 by omega]
  rw [Int.neg_emod_eq_sub_emod]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem step_gap_residue {n : ℕ} (hn : 3 ≤ n) (x y edge : Fin n) :
    gap (step (finRotate n) x edge) (step (finRotate n) y edge) =
      (((y.val : ℤ) - x.val) +
        (velocity (finRotate n) y edge - velocity (finRotate n) x edge)) % (n : ℤ) := by
  have vmod (position : Fin n) : (position.val : ℤ) % (n : ℤ) = position.val :=
    Int.emod_eq_of_lt (by omega) (by have := position.isLt; omega)
  have hres := difference_residue (step (finRotate n) x edge) (step (finRotate n) y edge)
    ((x.val : ℤ) + velocity (finRotate n) x edge) ((y.val : ℤ) + velocity (finRotate n) y edge)
    (lift_step hn x edge x.val (vmod x)) (lift_step hn y edge y.val (vmod y))
  unfold gap
  rw [← hres]
  congr 1
  omega

theorem step_quotient {n : ℕ} (hn : 3 ≤ n) (x y edge : Fin n) (hne : x ≠ y) :
    (((y.val : ℤ) - x.val) +
      (velocity (finRotate n) y edge - velocity (finRotate n) x edge)) / (n : ℤ) =
      ((y.val : ℤ) - x.val) / (n : ℤ) - crossing x y edge := by
  let d : ℤ := (y.val : ℤ) - x.val
  let shift := velocity (finRotate n) y edge - velocity (finRotate n) x edge
  change (d + shift) / (n : ℤ) = d / (n : ℤ) - crossing x y edge
  by_cases forward : x = edge ∧ y = finRotate n edge
  · have stepEq : shift = -2 := by
      dsimp only [shift]
      rw [forward.1, forward.2]
      simp [-finRotate_apply, velocity_cases hn, finRotate_not_fixed hn edge]
    have gapEq : d % (n : ℤ) = 1 := by
      change gap x y = 1
      rw [forward.1, forward.2]
      exact gap_rotate hn edge
    rw [crossing, ite_eq_left forward, stepEq]
    simpa [Int.sub_eq_add_neg] using ShapiroWinding.quotient_forward_crossing (by omega) gapEq
  · by_cases backward : y = edge ∧ x = finRotate n edge
    · have stepEq : shift = 2 := by
        dsimp only [shift]
        rw [backward.1, backward.2]
        simp [-finRotate_apply, velocity_cases hn, finRotate_not_fixed hn edge]
      have gapEq : d % (n : ℤ) = (n : ℤ) - 1 := by
        change gap x y = (n : ℤ) - 1
        rw [backward.1, backward.2]
        exact gap_rotate_rev hn edge
      rw [crossing, ite_eq_right forward, ite_eq_left backward, stepEq, sub_neg_eq_add]
      exact ShapiroWinding.quotient_backward_crossing (by omega) gapEq
    · have bounds : -1 ≤ shift ∧ shift ≤ 1 := by
        have hFixed := finRotate_not_fixed hn edge
        by_cases hx : x = edge <;> by_cases hx' : x = finRotate n edge <;>
          by_cases hy : y = edge <;> by_cases hy' : y = finRotate n edge <;>
          simp_all [-finRotate_apply, shift, velocity_cases hn]
      have vmod (position : Fin n) : (position.val : ℤ) % (n : ℤ) = position.val :=
        Int.emod_eq_of_lt (by omega) (by have := position.isLt; omega)
      have before : d % (n : ℤ) ≠ 0 := distinct_difference hne (vmod x) (vmod y)
      let x' := step (finRotate n) x edge
      let y' := step (finRotate n) y edge
      have hne' : x' ≠ y' := fun h => hne ((Equiv.swap edge (finRotate n edge)).injective h)
      have after : (d + shift) % (n : ℤ) ≠ 0 := by
        rw [← step_gap_residue hn x y edge]
        exact distinct_difference hne' (vmod x') (vmod y')
      simp only [crossing, forward, backward, ite_false, sub_zero]
      exact ShapiroWinding.quotient_no_crossing (by omega) bounds.1 bounds.2 before after

theorem step_gap_change {n : ℕ} (hn : 3 ≤ n) (x y edge : Fin n) (hne : x ≠ y) :
    gap (step (finRotate n) x edge) (step (finRotate n) y edge) - gap x y =
       velocity (finRotate n) y edge - velocity (finRotate n) x edge +
         crossing x y edge * (n : ℤ) := by
  rw [step_gap_residue hn]
  unfold gap
  have before := Int.emod_add_ediv_mul ((y.val : ℤ) - x.val) (n : ℤ)
  have after := Int.emod_add_ediv_mul
    (((y.val : ℤ) - x.val) + (velocity (finRotate n) y edge - velocity (finRotate n) x edge))
    (n : ℤ)
  rw [step_quotient hn x y edge hne, sub_mul] at after
  omega


def crossingSum {n : ℕ} : Fin n → Fin n → List (Fin n) → ℤ
  | _, _, [] => 0
  | x, y, edge :: rest =>
      crossing x y edge +
        crossingSum (step (finRotate n) x edge) (step (finRotate n) y edge) rest

theorem word_gap_change {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y)
    (word : List (Fin n)) :
    gap (endpoint (finRotate n) x word) (endpoint (finRotate n) y word) - gap x y =
      displacement (finRotate n) y word - displacement (finRotate n) x word +
        crossingSum x y word * (n : ℤ) := by
  induction word generalizing x y with
  | nil => simp [endpoint, displacement, crossingSum]
  | cons edge rest ih =>
      let x' := step (finRotate n) x edge
      let y' := step (finRotate n) y edge
      have separate : x' ≠ y' := fun h => hne ((Equiv.swap edge (finRotate n edge)).injective h)
      have hstep := step_gap_change hn x y edge hne
      have hrest := ih x' y' separate
      change gap (endpoint (finRotate n) x' rest) (endpoint (finRotate n) y' rest) - gap x' y' =
        displacement (finRotate n) y' rest - displacement (finRotate n) x' rest +
          crossingSum x' y' rest * (n : ℤ) at hrest
      change gap x' y' - gap x y =
        velocity (finRotate n) y edge - velocity (finRotate n) x edge +
          crossing x y edge * (n : ℤ) at hstep
      simp only [endpoint, displacement, crossingSum, add_mul]
      change gap (endpoint (finRotate n) x' rest) (endpoint (finRotate n) y' rest) - gap x y =
        velocity (finRotate n) y edge + displacement (finRotate n) y' rest -
          (velocity (finRotate n) x edge + displacement (finRotate n) x' rest) +
          (crossing x y edge * (n : ℤ) + crossingSum x' y' rest * (n : ℤ))
      omega

def stepCredit {n : ℕ} (x y edge : Fin n) : ℤ :=
  velocity (finRotate n) x edge - velocity (finRotate n) y edge - crossing x y edge

def credit {n : ℕ} (x y : Fin n) (word : List (Fin n)) : ℤ :=
  displacement (finRotate n) x word - displacement (finRotate n) y word - crossingSum x y word

theorem credit_cons {n : ℕ} (x y edge : Fin n) (rest : List (Fin n)) :
    credit x y (edge :: rest) =
      stepCredit x y edge + credit (step (finRotate n) x edge) (step (finRotate n) y edge) rest := by
  simp only [credit, stepCredit, displacement, crossingSum]
  omega

theorem step_credit {n : ℕ} (hn : 3 ≤ n) (x y edge : Fin n) (hne : x ≠ y) :
    stepCredit x y edge ≤ 1 ∧
      (stepCredit x y edge = 1 ↔ x = edge ∨ y = finRotate n edge) := by
  have hFixed := finRotate_not_fixed hn edge
  by_cases hx : x = edge <;> by_cases hx' : x = finRotate n edge <;>
    by_cases hy : y = edge <;> by_cases hy' : y = finRotate n edge <;>
    simp_all [-finRotate_apply, stepCredit, crossing, velocity_cases hn]

def allForward {n : ℕ} : Fin n → Fin n → List (Fin n) → Prop
  | _, _, [] => True
  | x, y, edge :: rest =>
      (x = edge ∨ y = finRotate n edge) ∧
        allForward (step (finRotate n) x edge) (step (finRotate n) y edge) rest

theorem credit_at_most_length {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y)
    (word : List (Fin n)) :
    credit x y word ≤ word.length := by
  induction word generalizing x y with
  | nil => simp [credit, displacement, crossingSum]
  | cons edge rest ih =>
      have separate : step (finRotate n) x edge ≠ step (finRotate n) y edge :=
        fun h => hne ((Equiv.swap edge (finRotate n edge)).injective h)
      have stepBound := (step_credit hn x y edge hne).1
      have restBound := ih _ _ separate
      rw [credit_cons]
      simp only [List.length_cons, Int.natCast_succ]
      omega

theorem allForward_of_maximal_credit {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y)
    (word : List (Fin n)) (maximal : credit x y word = word.length) :
    allForward x y word := by
  induction word generalizing x y with
  | nil => trivial
  | cons edge rest ih =>
      have separate : step (finRotate n) x edge ≠ step (finRotate n) y edge :=
        fun h => hne ((Equiv.swap edge (finRotate n edge)).injective h)
      have stepResult := step_credit hn x y edge hne
      have stepBound := stepResult.1
      have restBound := credit_at_most_length hn _ _ separate rest
      rw [credit_cons] at maximal
      simp only [List.length_cons, Int.natCast_succ] at maximal
      exact ⟨stepResult.2.mp (by omega), ih _ _ separate (by omega)⟩

theorem short_winding_words_are_forward {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y)
    (word : List (Fin n)) (hlen : word.length = 2 * (n - 1))
    (hclosed : wordProduct (finRotate n) word = 1)
    (displX : displacement (finRotate n) x word = n)
    (displY : displacement (finRotate n) y word = -(n : ℤ)) :
    crossingSum x y word = 2 ∧ allForward x y word := by
  have closedAt := (closed_iff_product_eq_one (finRotate n) word).mpr hclosed
  have changed := word_gap_change hn x y hne word
  rw [closedAt, closedAt, displX, displY] at changed
  have prod : crossingSum x y word * (n : ℤ) = 2 * (n : ℤ) := by omega
  have two : crossingSum x y word = 2 :=
    mul_right_cancel₀ (show (n : ℤ) ≠ 0 by omega) prod
  refine ⟨two, allForward_of_maximal_credit hn x y hne word ?_⟩
  unfold credit
  rw [displX, displY, two, hlen]
  omega

end ShapiroCycleMotion
