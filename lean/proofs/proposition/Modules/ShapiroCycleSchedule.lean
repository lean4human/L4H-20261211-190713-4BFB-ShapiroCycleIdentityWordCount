import ShapiroCycleWords
import Mathlib.Data.List.TakeDrop

namespace ShapiroCycleSchedule

open ShapiroCycleFlux ShapiroCycleMotion ShapiroCycleClosure ShapiroCycleWords

structure Realizes {n : ℕ} (x y : Fin n) (word : List (Fin n)) (bits : List Bool)
    (crosses : ℕ) : Prop where
  forward : allForward x y word
  decode : readBits x y word = bits
  xMoves : displacement (finRotate n) x word = (bits.count true : ℤ) + crosses
  yMoves : displacement (finRotate n) y word = -((bits.count false : ℤ) + crosses)
  length : word.length = bits.length + crosses

theorem Realizes.append {n : ℕ} {x y : Fin n} {first second : List (Fin n)}
    {left right : List Bool} {crossL crossR : ℕ}
    (hleft : Realizes x y first left crossL)
    (hright : Realizes (endpoint (finRotate n) x first) (endpoint (finRotate n) y first) second right crossR) :
    Realizes x y (first ++ second) (left ++ right) (crossL + crossR) := by
  refine ⟨(forward_append x y first second).mpr ⟨hleft.forward, hright.forward⟩, ?_, ?_, ?_, ?_⟩
  · rw [readBits_append, hleft.decode, hright.decode]
  · rw [displacement_append, hleft.xMoves, hright.xMoves]
    simp only [List.count_append, Int.natCast_add]
    omega
  · rw [displacement_append, hleft.yMoves, hright.yMoves]
    simp only [List.count_append, Int.natCast_add]
    omega
  · simp only [List.length_append, hleft.length, hright.length]
    omega

theorem realizes_singles {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y) (bits : List Bool)
    (room : (bits.length : ℤ) < gap x y) :
    Realizes x y (singles x y bits) bits 0 ∧
      gap (endpoint (finRotate n) x (singles x y bits))
        (endpoint (finRotate n) y (singles x y bits)) = gap x y - (bits.length : ℤ) := by
  obtain ⟨hf, hb, hx, hy, hg⟩ := singles_properties hn x y hne bits room
  exact ⟨⟨hf, hb, by simpa using hx, by simpa using hy, by simp [singles_length]⟩, hg⟩

theorem realizes_cross {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hg : gap x y = 1) :
    Realizes x y [x] [] 1 ∧
      gap (endpoint (finRotate n) x [x]) (endpoint (finRotate n) y [x]) = (n : ℤ) - 1 := by
  have adj := (gap_one_iff hn x y).mp hg
  have hxy := finRotate_not_fixed hn x
  refine ⟨⟨⟨Or.inl rfl, True.intro⟩, ?_, ?_, ?_, rfl⟩, ?_⟩
  · simp [-finRotate_apply, readBits, adj]
  · simp [displacement, velocity_cases hn]
  · simp [-finRotate_apply, displacement, velocity_cases hn, adj, hxy]
  · simpa [-finRotate_apply, endpoint, step, adj] using gap_rotate_rev hn x

def block {n : ℕ} (x y : Fin n) (bits : List Bool) : List (Fin n) :=
  let word := singles x y bits
  word ++ [endpoint (finRotate n) x word]

theorem realizes_block {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y) (bits : List Bool)
    (finish : gap x y = (bits.length : ℤ) + 1) :
    Realizes x y (block x y bits) bits 1 ∧
      gap (endpoint (finRotate n) x (block x y bits))
        (endpoint (finRotate n) y (block x y bits)) = (n : ℤ) - 1 := by
  let word := singles x y bits
  let x' := endpoint (finRotate n) x word
  let y' := endpoint (finRotate n) y word
  obtain ⟨realized, hg⟩ := realizes_singles hn x y hne bits (by omega)
  have gapBefore : gap x' y' = 1 := by
    change gap x' y' = gap x y - (bits.length : ℤ) at hg
    omega
  obtain ⟨realizedCross, finalGap⟩ := realizes_cross hn gapBefore
  have joined : Realizes x y (word ++ [x']) (bits ++ []) (0 + 1) :=
    realized.append realizedCross
  refine ⟨by simpa [block, word, x'] using joined, ?_⟩
  simp only [block, endpoint_append]
  exact finalGap

def initialSingles {n : ℕ} (x y : Fin n) : ℕ := (gap x y).toNat - 1

def build {n : ℕ} (x y : Fin n) (bits : List Bool) : List (Fin n) :=
  let first := block x y (bits.take (initialSingles x y))
  let x' := endpoint (finRotate n) x first
  let y' := endpoint (finRotate n) y first
  let remaining := bits.drop (initialSingles x y)
  let second := block x' y' (remaining.take (n - 2))
  let x'' := endpoint (finRotate n) x' second
  let y'' := endpoint (finRotate n) y' second
  first ++ (second ++ singles x'' y'' (remaining.drop (n - 2)))

theorem count_bits (bits : List Bool) : bits.count true + bits.count false = bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp_all <;> omega

theorem realizes_build {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hne : x ≠ y) (bits : List Bool)
    (length : bits.length = 2 * (n - 2)) :
    Realizes x y (build x y bits) bits 2 := by
  let k := initialSingles x y
  let left := bits.take k
  let remain := bits.drop k
  let first := block x y left
  let x' := endpoint (finRotate n) x first
  let y' := endpoint (finRotate n) y first
  let center := remain.take (n - 2)
  let right := remain.drop (n - 2)
  let second := block x' y' center
  let x'' := endpoint (finRotate n) x' second
  let y'' := endpoint (finRotate n) y' second
  have bounds := gap_bounds hn hne
  have hk : gap x y = (k : ℤ) + 1 := by
    have hg : 0 ≤ gap x y := by omega
    unfold k initialSingles
    have hNat := Int.toNat_of_nonneg hg
    omega
  have hkLe : k ≤ n - 2 := by omega
  have hLeft : left.length = k := by
    simp only [left, List.length_take]
    omega
  have hRemain : remain.length = bits.length - k := by simp [remain]
  have hCenter : center.length = n - 2 := by
    simp only [center, List.length_take]
    omega
  have hRight : right.length = bits.length - k - (n - 2) := by
    simp [right, hRemain]
  obtain ⟨firstProof, firstGap⟩ := realizes_block hn x y hne left (by rw [hLeft]; exact hk)
  have distinctFirst : x' ≠ y' := (endpoint_injective first).ne hne
  change gap x' y' = (n : ℤ) - 1 at firstGap
  obtain ⟨secondProof, secondGap⟩ := realizes_block hn x' y' distinctFirst center (by
    rw [firstGap, hCenter]
    omega)
  have distinctSecond : x'' ≠ y'' := (endpoint_injective second).ne distinctFirst
  change gap x'' y'' = (n : ℤ) - 1 at secondGap
  obtain ⟨rightProof, _⟩ := realizes_singles hn x'' y'' distinctSecond right (by
    rw [hRight, secondGap]
    omega)
  have both : Realizes x' y' (second ++ singles x'' y'' right) (center ++ right) (1 + 0) :=
    secondProof.append rightProof
  have completeProof : Realizes x y (first ++ (second ++ singles x'' y'' right))
      (left ++ (center ++ right)) (1 + (1 + 0)) := firstProof.append both
  have assembledBits : left ++ (center ++ right) = bits := by
    dsimp only [left, center, right, remain]
    rw [List.take_append_drop, List.take_append_drop]
  rw [assembledBits] at completeProof
  exact completeProof

theorem build_valid {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (hne : x ≠ y) (bits : List Bool)
    (bt : bits.count true = n - 2) (bf : bits.count false = n - 2) :
    let word := build x y bits
    word.length = 2 * (n - 1) ∧ wordProduct (finRotate n) word = 1 ∧
      (∀ edge : Fin n, edge ∈ word) ∧ readBits x y word = bits ∧
      (∀ pos : Fin n, displacement (finRotate n) pos word =
        (n : ℤ) * (atVertex pos x - atVertex pos y)) := by
  have length : bits.length = 2 * (n - 2) := by have := count_bits bits; omega
  let word := build x y bits
  have realized : Realizes x y word bits 2 := realizes_build hn x y hne bits length
  have xMove : displacement (finRotate n) x word = n := by
    have move := realized.xMoves
    rw [bt] at move
    omega
  have yMove : displacement (finRotate n) y word = -(n : ℤ) := by
    have move := realized.yMoves
    rw [bf] at move
    omega
  have normMod (p : Fin n) : (p.val : ℤ) % (n : ℤ) = p.val :=
    Int.emod_eq_of_lt (by omega) (by have := p.isLt; omega)
  have xReturn : endpoint (finRotate n) x word = x := by
    apply Fin.ext
    have move := lift_word hn x word x.val (normMod x)
    rw [xMove, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, normMod] at move
    omega
  have yReturn : endpoint (finRotate n) y word = y := by
    apply Fin.ext
    have move := lift_word hn y word y.val (normMod y)
    rw [yMove, ← Int.sub_eq_add_neg, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, normMod] at move
    omega
  have closed := closed_of_distinguished_closed hn hne word realized.forward xReturn yReturn xMove yMove
  have hLen : word.length = 2 * (n - 1) := by
    rw [realized.length, length]
    omega
  have support (edge : Fin n) : edge ∈ word := by
    by_contra abs
    have f := displacement_eq_order_mul_flux n hn edge x word xReturn
    rw [xMove, flux_eq_zero_of_not_mem _ _ _ _ abs, mul_zero] at f
    omega
  obtain ⟨a, b, hab, hmove⟩ := full_word_winds hn word support hLen closed
  have ha : a = x := by
    have k := hmove x
    rw [xMove] at k
    by_contra off
    simp only [atVertex, ite_eq_right (Ne.symm off)] at k
    by_cases oth : x = b
    · rw [ite_eq_left oth, zero_sub, mul_neg_one] at k
      omega
    · rw [ite_eq_right oth, sub_zero, mul_zero] at k
      omega
  have hb : b = y := by
    have k := hmove y
    rw [yMove, ha] at k
    by_contra off
    simp [atVertex, Ne.symm hne, Ne.symm off] at k
    omega
  exact ⟨hLen, closed, support, realized.decode, by simpa [ha, hb] using hmove⟩

end ShapiroCycleSchedule
