import ShapiroCycleRank

namespace ShapiroCycleClosure

open ShapiroCycleFlux ShapiroCycleMotion ShapiroCycleRank

theorem word_rank {n : ℕ} (hn : 3 ≤ n) (x y z : Fin n) (word : List (Fin n))
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (forward : allForward x y word) :
    rank (endpoint (finRotate n) x word) (endpoint (finRotate n) y word)
      (endpoint (finRotate n) z word) - rank x y z =
        -flux (finRotate n) (lastEdge n hn) x word -
         flux (finRotate n) (lastEdge n hn) y word -
         ((n : ℤ) - 2) * flux (finRotate n) (lastEdge n hn) z word := by
  induction word generalizing x y z with
  | nil => simp [endpoint, flux]
  | cons edge rest ih =>
      let x' := step (finRotate n) x edge
      let y' := step (finRotate n) y edge
      let z' := step (finRotate n) z edge
      have injective : Function.Injective (fun t => step (finRotate n) t edge) :=
        (Equiv.swap edge (finRotate n edge)).injective
      exact calc
        _ = (rank (endpoint (finRotate n) x' rest) (endpoint (finRotate n) y' rest)
            (endpoint (finRotate n) z' rest) - rank x' y' z') +
            (rank x' y' z' - rank x y z) := by simp [endpoint, x', y', z']
        _ = _ := by
          rw [ih x' y' z' (injective.ne hxy) (injective.ne hzx) (injective.ne hzy) forward.2,
            step_rank hn x y z edge hxy hzx hzy forward.1]
          simp only [flux, x', y', z', mul_add]
          omega

theorem displacement_eq_order_mul_flux (n : ℕ) (hn : 3 ≤ n) (edge position : Fin n)
    (word : List (Fin n)) (closed : endpoint (finRotate n) position word = position) :
    displacement (finRotate n) position word =
      (n : ℤ) * flux (finRotate n) edge position word := by
  have hconst (q : Fin n) : flux (finRotate n) q position word =
      flux (finRotate n) edge position word := by
    obtain ⟨k, hk⟩ := finRotate_reachable edge q
    rw [← hk]
    exact fluxConstantOnOrbit (finRotate n) (finRotate_not_fixed hn) edge position word closed k
  rw [displacement_eq_sum_flux]
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul]

theorem closed_of_distinguished_closed {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (hxy : x ≠ y) (word : List (Fin n)) (forward : allForward x y word)
    (hx : endpoint (finRotate n) x word = x) (hy : endpoint (finRotate n) y word = y)
    (dx : displacement (finRotate n) x word = n) (dy : displacement (finRotate n) y word = -(n : ℤ)) :
    wordProduct (finRotate n) word = 1 := by
  apply (closed_iff_product_eq_one (finRotate n) word).mp
  intro z
  by_cases hzx : z = x
  · rwa [hzx]
  by_cases hzy : z = y
  · rwa [hzy]
  have forwardFlux := displacement_eq_order_mul_flux n hn (lastEdge n hn) x word hx
  have backwardFlux := displacement_eq_order_mul_flux n hn (lastEdge n hn) y word hy
  have nNonzero : (n : ℤ) ≠ 0 := by omega
  have fX : flux (finRotate n) (lastEdge n hn) x word = 1 :=
    mul_left_cancel₀ nNonzero (by rw [← forwardFlux, dx, mul_one])
  have fY : flux (finRotate n) (lastEdge n hn) y word = -1 :=
    mul_left_cancel₀ nNonzero (by rw [← backwardFlux, dy, mul_neg_one])
  let z' := endpoint (finRotate n) z word
  have inj : Function.Injective (fun t => endpoint (finRotate n) t word) := by
    simp only [endpoint_eq_inverse_product]
    exact (wordProduct (finRotate n) word)⁻¹.injective
  have z'x : z' ≠ x := by
    rw [← hx]
    exact inj.ne hzx
  have z'y : z' ≠ y := by
    rw [← hy]
    exact inj.ne hzy
  have difference := word_rank hn x y z word hxy hzx hzy forward
  rw [hx, hy, fX, fY] at difference
  change rank x y z' - rank x y z = -1 - (-1) -
    ((n : ℤ) - 2) * flux (finRotate n) (lastEdge n hn) z word at difference
  have rangeBefore := rank_bounds hxy hzx hzy
  have rangeAfter := rank_bounds hxy z'x z'y
  have hsmall : -((n : ℤ) - 2) < rank x y z' - rank x y z ∧
      rank x y z' - rank x y z < (n : ℤ) - 2 := by omega
  have zeroFlux : flux (finRotate n) (lastEdge n hn) z word = 0 := by
    rcases lt_trichotomy (flux (finRotate n) (lastEdge n hn) z word) 0 with h | h | h
    · have hm := Int.mul_le_mul_of_nonneg_left (show flux (finRotate n) (lastEdge n hn) z word ≤ -1
        by omega) (show 0 ≤ (n : ℤ) - 2 by omega)
      rw [mul_neg_one] at hm
      omega
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ flux (finRotate n) (lastEdge n hn) z word
        by omega) (show 0 ≤ (n : ℤ) - 2 by omega)
      rw [mul_one] at hm
      omega
  rw [zeroFlux, mul_zero] at difference
  change z' = z
  apply rank_injective hxy z'x z'y hzx hzy
  apply sub_eq_zero.mp
  simpa using difference

end ShapiroCycleClosure
