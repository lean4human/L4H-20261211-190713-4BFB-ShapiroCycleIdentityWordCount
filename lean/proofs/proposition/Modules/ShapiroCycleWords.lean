import ShapiroCycleClosure

namespace ShapiroCycleWords

open ShapiroCycleFlux ShapiroCycleMotion ShapiroCycleClosure

theorem endpoint_append {n : ℕ} (x : Fin n) (first second : List (Fin n)) :
    endpoint (finRotate n) x (first ++ second) =
      endpoint (finRotate n) (endpoint (finRotate n) x first) second := by
  induction first generalizing x with
  | nil => rfl
  | cons edge rest ih => exact ih _

theorem displacement_append {n : ℕ} (x : Fin n) (first second : List (Fin n)) :
    displacement (finRotate n) x (first ++ second) =
      displacement (finRotate n) x first +
        displacement (finRotate n) (endpoint (finRotate n) x first) second := by
  induction first generalizing x with
  | nil => simp [displacement, endpoint]
  | cons edge rest ih => simp [displacement, endpoint, ih, Int.add_assoc]

theorem forward_append {n : ℕ} (x y : Fin n) (first second : List (Fin n)) :
    allForward x y (first ++ second) ↔
      allForward x y first ∧
        allForward (endpoint (finRotate n) x first) (endpoint (finRotate n) y first) second := by
  induction first generalizing x y with
  | nil => simp [allForward, endpoint]
  | cons edge rest ih => simp [allForward, endpoint, ih, and_assoc]

theorem endpoint_injective {n : ℕ} (word : List (Fin n)) :
    Function.Injective (fun x => endpoint (finRotate n) x word) := by
  simp only [endpoint_eq_inverse_product]
  exact (wordProduct (finRotate n) word)⁻¹.injective

theorem gap_bounds {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hne : x ≠ y) :
    1 ≤ gap x y ∧ gap x y ≤ (n : ℤ) - 1 := by
  have vm (a : Fin n) : (a.val : ℤ) % (n : ℤ) = a.val :=
    Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega)
  have nonzero := distinct_difference hne (vm x) (vm y)
  have hp := Int.emod_nonneg ((y.val : ℤ) - x.val) (show (n : ℤ) ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos ((y.val : ℤ) - x.val) (show (0 : ℤ) < n by omega)
  unfold gap
  omega

theorem gap_one_iff {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    gap x y = 1 ↔ y = finRotate n x := by
  constructor
  · intro hg
    have hmod : (y.val : ℤ) % (n : ℤ) = ((x.val : ℤ) + 1) % (n : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have move : (y.val : ℤ) - (x.val + 1) = ((y.val : ℤ) - x.val) - 1 := by omega
      rw [move, Int.sub_emod, show ((y.val : ℤ) - x.val) % (n : ℤ) = 1 from hg]
      simp [Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by omega) (show (1 : ℤ) < n by omega)]
    rw [← rotate_value hn, Int.emod_eq_of_lt (by omega) (by have := y.isLt; omega)] at hmod
    exact Fin.ext (by omega)
  · rintro rfl
    exact gap_rotate hn x

def readBits {n : ℕ} : Fin n → Fin n → List (Fin n) → List Bool
  | _, _, [] => []
  | x, y, edge :: rest =>
      let bits := readBits (step (finRotate n) x edge) (step (finRotate n) y edge) rest
      if x = edge ∧ y = finRotate n edge then bits else (decide (x = edge)) :: bits

theorem readBits_append {n : ℕ} (x y : Fin n) (first second : List (Fin n)) :
    readBits x y (first ++ second) =
      readBits x y first ++
        readBits (endpoint (finRotate n) x first) (endpoint (finRotate n) y first) second := by
  induction first generalizing x y with
  | nil => simp [readBits, endpoint]
  | cons edge rest ih =>
      simp only [List.cons_append, readBits, endpoint, ih]
      split <;> simp_all

def singleEdge {n : ℕ} (x y : Fin n) (bit : Bool) : Fin n :=
  if bit then x else (finRotate n).symm y

def singles {n : ℕ} : Fin n → Fin n → List Bool → List (Fin n)
  | _, _, [] => []
  | x, y, b :: rest =>
      let edge := singleEdge x y b
      edge :: singles (step (finRotate n) x edge) (step (finRotate n) y edge) rest

theorem singles_length {n : ℕ} (x y : Fin n) (bits : List Bool) :
    (singles x y bits).length = bits.length := by
  induction bits generalizing x y with
  | nil => rfl
  | cons bit rest ih => simp [singles, ih]

theorem single_step {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y) (bit : Bool)
    (space : 1 < gap x y) :
    let edge := singleEdge x y bit
    (x = edge ∨ y = finRotate n edge) ∧
      ¬ (x = edge ∧ y = finRotate n edge) ∧
      (decide (x = edge) : Bool) = bit ∧
      velocity (finRotate n) x edge = (if bit then 1 else 0 : ℤ) ∧
      velocity (finRotate n) y edge = (if bit then 0 else -1 : ℤ) ∧
      gap (step (finRotate n) x edge) (step (finRotate n) y edge) = gap x y - 1 := by
  have away : y ≠ finRotate n x := fun h =>
    (not_lt_of_ge (le_of_eq ((gap_one_iff hn x y).mpr h))) space
  cases bit
  · let edge := (finRotate n).symm y
    have he : finRotate n edge = y := (finRotate n).apply_symm_apply y
    have off : x ≠ edge := fun h => away (by rw [h, he])
    have off' : y ≠ edge := by
      intro h
      exact finRotate_not_fixed hn edge (he.trans h)
    change (x = edge ∨ y = finRotate n edge) ∧
      ¬ (x = edge ∧ y = finRotate n edge) ∧ decide (x = edge) = false ∧
      velocity (finRotate n) x edge = 0 ∧ velocity (finRotate n) y edge = -1 ∧ _
    have kx : velocity (finRotate n) x edge = 0 := by
      simp [-finRotate_apply, velocity_cases hn, off, he, hne]
    have ky : velocity (finRotate n) y edge = -1 := by
      simp [-finRotate_apply, velocity_cases hn, off', he]
    have hcross : crossing x y edge = 0 := by
      simp [-finRotate_apply, crossing, he, hne, off]
    have gapChange := step_gap_change hn x y edge hne
    rw [kx, ky, hcross, zero_mul] at gapChange
    refine ⟨Or.inr he.symm, fun h => off h.1, by simp [off], kx, ky, ?_⟩
    change gap (step (finRotate n) x edge) (step (finRotate n) y edge) = gap x y - 1
    omega
  · have kx : velocity (finRotate n) x x = 1 := by simp [velocity_cases hn]
    have ky : velocity (finRotate n) y x = 0 := by
      simp [-finRotate_apply, velocity_cases hn, Ne.symm hne, away]
    have hcross : crossing x y x = 0 := by
      simp [-finRotate_apply, crossing, Ne.symm hne, away]
    have gapChange := step_gap_change hn x y x hne
    rw [kx, ky, hcross, zero_mul] at gapChange
    change (x = x ∨ y = finRotate n x) ∧ ¬ (x = x ∧ y = finRotate n x) ∧
      decide (x = x) = true ∧ velocity (finRotate n) x x = 1 ∧
      velocity (finRotate n) y x = 0 ∧ _
    refine ⟨Or.inl rfl, fun h => away h.2, by simp, kx, ky, ?_⟩
    change gap (step (finRotate n) x x) (step (finRotate n) y x) = gap x y - 1
    omega

theorem singles_properties {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y)
    (bits : List Bool) (space : (bits.length : ℤ) < gap x y) :
    let word := singles x y bits
    allForward x y word ∧ readBits x y word = bits ∧
      displacement (finRotate n) x word = (bits.count true : ℤ) ∧
      displacement (finRotate n) y word = -(bits.count false : ℤ) ∧
      gap (endpoint (finRotate n) x word) (endpoint (finRotate n) y word) =
        gap x y - (bits.length : ℤ) := by
  induction bits generalizing x y with
  | nil => simp [singles, allForward, readBits, displacement, endpoint]
  | cons bit rest ih =>
      let edge := singleEdge x y bit
      let x' := step (finRotate n) x edge
      let y' := step (finRotate n) y edge
      have separate : x' ≠ y' := fun h => hne ((Equiv.swap edge (finRotate n edge)).injective h)
      have one := single_step hn x y hne bit (by simp only [List.length_cons, Int.natCast_succ] at space; omega)
      obtain ⟨forwards, notCross, bitEq, vx, vy, gapChange⟩ := one
      change gap x' y' = gap x y - 1 at gapChange
      have hrest : (rest.length : ℤ) < gap x' y' := by
        simp only [List.length_cons, Int.natCast_succ] at space
        omega
      obtain ⟨hf, hb, hx, hy, hg⟩ := ih x' y' separate hrest
      have hs : singles x y (bit :: rest) = edge :: singles x' y' rest := rfl
      rw [hs]
      refine ⟨⟨forwards, hf⟩, ?_, ?_, ?_, ?_⟩
      · change (if x = edge ∧ y = finRotate n edge then readBits x' y' (singles x' y' rest)
          else decide (x = edge) :: readBits x' y' (singles x' y' rest)) = bit :: rest
        rw [ite_eq_right notCross, bitEq, hb]
      · change velocity (finRotate n) x edge + displacement (finRotate n) x' (singles x' y' rest) = _
        rw [vx, hx]
        cases bit <;> simp
        omega
      · change velocity (finRotate n) y edge + displacement (finRotate n) y' (singles x' y' rest) = _
        rw [vy, hy]
        cases bit <;> simp
      · change gap (endpoint (finRotate n) x' (singles x' y' rest))
          (endpoint (finRotate n) y' (singles x' y' rest)) = _
        rw [hg, gapChange]
        simp only [List.length_cons, Int.natCast_succ]
        omega

end ShapiroCycleWords
