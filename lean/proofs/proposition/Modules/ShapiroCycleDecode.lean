import ShapiroCycleSchedule

namespace ShapiroCycleDecode

open ShapiroCycleFlux ShapiroCycleMotion ShapiroCycleClosure ShapiroCycleWords ShapiroCycleSchedule

theorem adjacent_iff_head_cross {n : ℕ} {x y edge : Fin n}
    (forward : x = edge ∨ y = finRotate n edge) :
    y = finRotate n x ↔ (x = edge ∧ y = finRotate n edge) := by
  constructor
  · intro adj
    rcases forward with h | h
    · exact ⟨h, by simpa only [h] using adj⟩
    · exact ⟨(finRotate n).injective (adj.symm.trans h), h⟩
  · rintro ⟨eq, adj⟩
    simpa only [eq] using adj

theorem adjacent_forward_head {n : ℕ} {x y edge : Fin n}
    (adj : y = finRotate n x) (forward : x = edge ∨ y = finRotate n edge) :
    edge = x :=
  ((adjacent_iff_head_cross forward).mp adj).1.symm

theorem noncross_forward_velocities {n : ℕ} (hn : 3 ≤ n) {x y edge : Fin n} (hne : x ≠ y)
    (forward : x = edge ∨ y = finRotate n edge)
    (noCross : ¬ (x = edge ∧ y = finRotate n edge)) :
    velocity (finRotate n) x edge = (if x = edge then 1 else 0) ∧
    velocity (finRotate n) y edge = (if x = edge then 0 else -1) ∧
    crossing x y edge = 0 := by
  by_cases hx : x = edge
  · have hy : y ≠ edge := fun h => hne (hx.trans h.symm)
    have hy' : y ≠ finRotate n edge := fun h => noCross ⟨hx, h⟩
    simp only [velocity_cases hn, ite_eq_left hx, ite_eq_right hy',
      crossing, ite_eq_right noCross, hy, false_and, ite_false, true_and]
  · have hy' : y = finRotate n edge := forward.resolve_left hx
    have hy : y ≠ edge := hy' ▸ finRotate_not_fixed hn edge
    have hx' : x ≠ finRotate n edge := fun h => hne (h.trans hy'.symm)
    simp only [velocity_cases hn, ite_eq_right hx, ite_eq_right hx',
      ite_eq_left hy', crossing, ite_eq_right noCross, hy, false_and, ite_false]
    simp

theorem readBits_counts {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hne : x ≠ y) (word : List (Fin n))
    (forward : allForward x y word) :
    displacement (finRotate n) x word = ((readBits x y word).count true : ℤ) + crossingSum x y word ∧
    displacement (finRotate n) y word = -(((readBits x y word).count false : ℤ) + crossingSum x y word) := by
  induction word generalizing x y with
  | nil => simp [readBits, displacement, crossingSum]
  | cons edge rest ih =>
      let x' := step (finRotate n) x edge
      let y' := step (finRotate n) y edge
      have separate : x' ≠ y' := fun h => hne ((Equiv.swap edge (finRotate n edge)).injective h)
      obtain ⟨hx, hy⟩ := ih separate forward.2
      by_cases hCross : x = edge ∧ y = finRotate n edge
      · have vX : velocity (finRotate n) x edge = 1 := by
          rw [velocity_cases hn, ite_eq_left hCross.1]
        have vY : velocity (finRotate n) y edge = -1 := by
          have off : y ≠ edge := by rw [hCross.2]; exact finRotate_not_fixed hn edge
          rw [velocity_cases hn, ite_eq_right off, ite_eq_left hCross.2]
        have hC : crossing x y edge = 1 := by rw [crossing, ite_eq_left hCross]
        simp only [displacement, crossingSum, readBits, ite_eq_left hCross, vX, vY, hC]
        change 1 + displacement (finRotate n) x' rest =
            ((readBits x' y' rest).count true : ℤ) + (1 + crossingSum x' y' rest) ∧
          -1 + displacement (finRotate n) y' rest =
            -(((readBits x' y' rest).count false : ℤ) + (1 + crossingSum x' y' rest))
        rw [hx, hy]
        constructor <;> omega
      · obtain ⟨vX, vY, hC⟩ := noncross_forward_velocities hn hne forward.1 hCross
        simp only [displacement, crossingSum, readBits, ite_eq_right hCross, vX, vY, hC, zero_add]
        change (if x = edge then 1 else 0) + displacement (finRotate n) x' rest =
            ((decide (x = edge) :: readBits x' y' rest).count true : ℤ) + crossingSum x' y' rest ∧
          (if x = edge then 0 else -1) + displacement (finRotate n) y' rest =
            -(((decide (x = edge) :: readBits x' y' rest).count false : ℤ) + crossingSum x' y' rest)
        rw [hx, hy]
        by_cases he : x = edge
        · rw [ite_eq_left he, ite_eq_left he, decide_eq_true he]
          simp
          omega
        · rw [ite_eq_right he, ite_eq_right he, decide_eq_false he]
          simp
          omega

theorem forward_words_unique {n : ℕ} {x y : Fin n} (w₁ w₂ : List (Fin n))
    (forward₁ : allForward x y w₁) (forward₂ : allForward x y w₂)
    (length : w₁.length = w₂.length) (bits : readBits x y w₁ = readBits x y w₂) : w₁ = w₂ := by
  induction w₁ generalizing x y w₂ with
  | nil => exact (List.length_eq_zero_iff.mp length.symm).symm
  | cons head tail ih =>
      cases w₂ with
      | nil => simp at length
      | cons otherHead otherTail =>
          have body₁ := forward₁.2
          have h₁ := forward₁.1
          have body₂ := forward₂.2
          have h₂ := forward₂.1
          have tailLength : tail.length = otherTail.length := by simpa using length
          suffices steps : head = otherHead ∧
            readBits (step (finRotate n) x head) (step (finRotate n) y head) tail =
            readBits (step (finRotate n) x otherHead) (step (finRotate n) y otherHead) otherTail by
            obtain ⟨rfl, same⟩ := steps
            rw [ih otherTail body₁ body₂ tailLength same]
          by_cases adj : y = finRotate n x
          · have hc₁ := (adjacent_iff_head_cross h₁).mp adj
            have hc₂ := (adjacent_iff_head_cross h₂).mp adj
            simp only [readBits, ite_eq_left hc₁, ite_eq_left hc₂] at bits
            exact ⟨hc₁.1.symm.trans hc₂.1, bits⟩
          · have hc₁ := mt (adjacent_iff_head_cross h₁).mpr adj
            have hc₂ := mt (adjacent_iff_head_cross h₂).mpr adj
            simp only [readBits, ite_eq_right hc₁, ite_eq_right hc₂, List.cons.injEq] at bits
            refine ⟨?_, bits.2⟩
            by_cases he : x = head
            · have ho : x = otherHead := by
                rw [decide_eq_true he] at bits
                exact of_decide_eq_true bits.1.symm
              exact he.symm.trans ho
            · have ho : x ≠ otherHead := by
                intro ho
                rw [decide_eq_false he, decide_eq_true ho] at bits
                exact Bool.false_ne_true bits.1
              exact (finRotate n).injective ((h₁.resolve_left he).symm.trans (h₂.resolve_left ho))

end ShapiroCycleDecode
