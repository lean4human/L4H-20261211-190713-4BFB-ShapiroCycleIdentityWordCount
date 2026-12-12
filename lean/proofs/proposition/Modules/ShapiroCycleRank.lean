import ShapiroCycleMotion
import Mathlib.Tactic.SplitIfs

namespace ShapiroCycleRank

open ShapiroCycleFlux ShapiroCycleMotion

def rank {n : ℕ} (x y z : Fin n) : ℤ :=
  (z.val : ℤ) - (if x.val < z.val then 1 else 0) - (if y.val < z.val then 1 else 0)

theorem rank_bounds {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    0 ≤ rank x y z ∧ rank x y z < (n : ℤ) - 2 := by
  have hxyVal : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hzxVal : z.val ≠ x.val := fun h => hzx (Fin.ext h)
  have hzyVal : z.val ≠ y.val := fun h => hzy (Fin.ext h)
  have := x.isLt
  have := y.isLt
  have := z.isLt
  unfold rank
  split_ifs <;> omega

theorem rank_strict {n : ℕ} {x y a b : Fin n} (hxy : x ≠ y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hab : a.val < b.val) :
    rank x y a < rank x y b := by
  have hxyVal : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have haxVal : a.val ≠ x.val := fun h => hax (Fin.ext h)
  have hayVal : a.val ≠ y.val := fun h => hay (Fin.ext h)
  have hbxVal : b.val ≠ x.val := fun h => hbx (Fin.ext h)
  have hbyVal : b.val ≠ y.val := fun h => hby (Fin.ext h)
  unfold rank
  split_ifs <;> omega

theorem rank_injective {n : ℕ} {x y a b : Fin n} (hxy : x ≠ y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (same : rank x y a = rank x y b) : a = b := by
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact False.elim (not_lt_of_ge (le_of_eq same.symm) (rank_strict hxy hax hay hbx hby h))
  · exact h
  · exact False.elim (not_lt_of_ge (le_of_eq same) (rank_strict hxy hbx hby hax hay h))

def lastEdge (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨n - 1, by omega⟩

theorem next_edge_val {n : ℕ} (hn : 3 ≤ n) (e : Fin n) :
    (finRotate n e).val = if e = lastEdge n hn then 0 else e.val + 1 := by
  have hlt := e.isLt
  have hrot := rotate_value hn e
  have hlast : e = lastEdge n hn ↔ e.val + 1 = n := by
    constructor
    · intro h
      rw [h]
      change n - 1 + 1 = n
      omega
    · intro h
      exact Fin.ext (by change e.val = n - 1; omega)
  by_cases he : e = lastEdge n hn
  · have he' : (e.val : ℤ) + 1 = n := by have := hlast.mp he; omega
    rw [he', Int.emod_self] at hrot
    rw [ite_eq_left he]
    omega
  · have h : (e.val : ℤ) + 1 < n := by have := mt hlast.mpr he; omega
    rw [Int.emod_eq_of_lt (by omega) h] at hrot
    rw [ite_eq_right he]
    omega


theorem rank_comm {n : ℕ} (x y z : Fin n) : rank x y z = rank y x z := by
  unfold rank
  omega

theorem rank_slide {n : ℕ} (hn : 3 ≤ n) (edge other z : Fin n)
    (ho : other ≠ edge) (hof : other ≠ finRotate n edge)
    (hz : z ≠ edge) :
    rank (finRotate n edge) other (Equiv.swap edge (finRotate n edge) z) - rank edge other z =
      if edge = lastEdge n hn then -1 + (if z = finRotate n edge then (n : ℤ) - 2 else 0) else 0 := by
  have nextVal := next_edge_val hn edge
  have hlt := edge.isLt
  have holt := other.isLt
  have hzlt := z.isLt
  have hoVal : other.val ≠ edge.val := fun h => ho (Fin.ext h)
  have hofVal : other.val ≠ (finRotate n edge).val := fun h => hof (Fin.ext h)
  have hzVal : z.val ≠ edge.val := fun h => hz (Fin.ext h)
  have hedge := finRotate_not_fixed hn edge
  by_cases last : edge = lastEdge n hn
  · have hlast : edge.val = n - 1 := congrArg Fin.val last
    rw [ite_eq_left last] at nextVal ⊢
    by_cases onSecond : z = finRotate n edge
    · rw [onSecond, Equiv.swap_apply_right, ite_eq_left rfl]
      unfold rank
      rw [nextVal]
      split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne hz onSecond, ite_eq_right onSecond]
      have hz0 : z.val ≠ (finRotate n edge).val := fun h => onSecond (Fin.ext h)
      unfold rank
      rw [nextVal]
      split_ifs <;> omega
  · rw [ite_eq_right last] at nextVal ⊢
    by_cases onSecond : z = finRotate n edge
    · rw [onSecond, Equiv.swap_apply_right]
      unfold rank
      rw [nextVal]
      split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne hz onSecond]
      have hz0 : z.val ≠ (finRotate n edge).val := fun h => onSecond (Fin.ext h)
      unfold rank
      rw [nextVal]
      split_ifs <;> omega

theorem step_rank {n : ℕ} (hn : 3 ≤ n) (x y z edge : Fin n)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (forward : x = edge ∨ y = finRotate n edge) :
    rank (step (finRotate n) x edge) (step (finRotate n) y edge) (step (finRotate n) z edge) -
      rank x y z =
        -stepFlux (finRotate n) x edge (lastEdge n hn) -
          stepFlux (finRotate n) y edge (lastEdge n hn) -
          ((n : ℤ) - 2) * stepFlux (finRotate n) z edge (lastEdge n hn) := by
  have hedge := finRotate_not_fixed hn edge
  rcases forward with h | h
  · subst x
    by_cases hy : y = finRotate n edge
    · subst y
      have stay : Equiv.swap edge (finRotate n edge) z = z :=
        Equiv.swap_apply_of_ne_of_ne hzx hzy
      simp only [step, Equiv.swap_apply_left, Equiv.swap_apply_right, stay, rank_comm (finRotate n edge) edge z]
      by_cases hlast : edge = lastEdge n hn
      · simp only [stepFlux, ite_eq_left hlast, atVertex,
          ite_eq_right hzx, ite_eq_right hzy, ite_eq_right hedge, ite_eq_right (Ne.symm hedge)]
        simp
      · simp [stepFlux, hlast]
    · have stay : Equiv.swap edge (finRotate n edge) y = y :=
        Equiv.swap_apply_of_ne_of_ne hxy.symm hy
      simp only [step, Equiv.swap_apply_left, stay]
      rw [rank_slide hn edge y z hxy.symm hy hzx]
      by_cases last : edge = lastEdge n hn
      · rw [ite_eq_left last]
        by_cases onSecond : z = finRotate n edge
        · simp only [stepFlux, ite_eq_left last, atVertex, ite_eq_right hxy.symm,
            ite_eq_right hy, ite_eq_right hzx, ite_eq_left onSecond, ite_eq_right (Ne.symm hedge)]
          simp
          omega
        · simp only [stepFlux, ite_eq_left last, atVertex, ite_eq_right hxy.symm,
            ite_eq_right hy, ite_eq_right hzx, ite_eq_right onSecond, ite_eq_right (Ne.symm hedge)]
          simp
      · simp [stepFlux, last]
  · subst y
    by_cases hx : x = edge
    · subst x
      have stay : Equiv.swap edge (finRotate n edge) z = z :=
        Equiv.swap_apply_of_ne_of_ne hzx hzy
      simp only [step, Equiv.swap_apply_left, Equiv.swap_apply_right, stay, rank_comm (finRotate n edge) edge z]
      by_cases hlast : edge = lastEdge n hn
      · simp only [stepFlux, ite_eq_left hlast, atVertex,
          ite_eq_right hzx, ite_eq_right hzy, ite_eq_right hedge, ite_eq_right (Ne.symm hedge)]
        simp
      · simp [stepFlux, hlast]
    · have stay : Equiv.swap edge (finRotate n edge) x = x :=
        Equiv.swap_apply_of_ne_of_ne hx hxy
      let z' := Equiv.swap edge (finRotate n edge) z
      have zNotEdge : z' ≠ edge := by
        intro h
        apply hzy
        apply (Equiv.swap edge (finRotate n edge)).injective
        rw [Equiv.swap_apply_right]
        exact h
      have zBack : Equiv.swap edge (finRotate n edge) z' = z :=
        Equiv.swap_apply_self _ _ _
      have hSlide := rank_slide hn edge x z' hx hxy zNotEdge
      rw [zBack] at hSlide
      rw [rank_comm (finRotate n edge) x z, rank_comm edge x z'] at hSlide
      simp only [step, Equiv.swap_apply_right, stay]
      change rank x edge z' - rank x (finRotate n edge) z = _
      by_cases last : edge = lastEdge n hn
      · rw [ite_eq_left last] at hSlide
        have fX : stepFlux (finRotate n) x edge (lastEdge n hn) = 0 := by
          simp only [stepFlux, ite_eq_left last, atVertex, ite_eq_right hx, ite_eq_right hxy, sub_zero]
        have fY : stepFlux (finRotate n) (finRotate n edge) edge (lastEdge n hn) = -1 := by
          simp only [stepFlux, ite_eq_left last, atVertex, ite_eq_right hedge, ite_true, zero_sub]
        rw [fX, fY]
        by_cases onFirst : z = edge
        · have zOnSecond : z' = finRotate n edge := by
            change Equiv.swap edge (finRotate n edge) z = finRotate n edge
            rw [onFirst, Equiv.swap_apply_left]
          have fZ : stepFlux (finRotate n) z edge (lastEdge n hn) = 1 := by
            simp only [stepFlux, ite_eq_left last, atVertex, ite_eq_left onFirst, ite_eq_right hzy, sub_zero]
          rw [ite_eq_left zOnSecond] at hSlide
          rw [fZ, mul_one]
          omega
        · have zOffSecond : z' ≠ finRotate n edge := by
            intro h
            apply onFirst
            apply (Equiv.swap edge (finRotate n edge)).injective
            rw [Equiv.swap_apply_left]
            exact h
          have fZ : stepFlux (finRotate n) z edge (lastEdge n hn) = 0 := by
            simp only [stepFlux, ite_eq_left last, atVertex, ite_eq_right onFirst, ite_eq_right hzy, sub_zero]
          rw [ite_eq_right zOffSecond] at hSlide
          rw [fZ, mul_zero]
          omega
      · rw [ite_eq_right last] at hSlide
        simp only [stepFlux, ite_eq_right last, mul_zero]
        omega

end ShapiroCycleRank
