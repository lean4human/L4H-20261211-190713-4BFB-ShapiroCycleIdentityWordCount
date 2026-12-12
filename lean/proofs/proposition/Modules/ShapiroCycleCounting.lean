import ShapiroCycleDecode
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite

namespace ShapiroCycleCounting

open ShapiroCycleFlux ShapiroCycleMotion ShapiroCycleWords ShapiroCycleSchedule ShapiroCycleDecode

def subsetBits {m : ℕ} (s : Finset (Fin m)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ s))

theorem trueCount_ofFn {m : ℕ} (f : Fin m → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i => f i = true)).card := by
  have h : (List.ofFn f).count true =
      Finset.sum (Finset.univ : Finset (Fin m)) (fun i => if f i = true then (1 : ℕ) else 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.ofFn_succ, Fin.sum_univ_succ]
        rw [← ih]
        cases h : f 0 <;> simp [Nat.add_comm]
  simpa using h

theorem trueCount_subsetBits {m : ℕ} (s : Finset (Fin m)) : (subsetBits s).count true = s.card := by
  rw [subsetBits, trueCount_ofFn]
  congr 1
  ext i
  simp

theorem subsetBits_injective {m : ℕ} : Function.Injective (@subsetBits m) := by
  intro s t heq
  have hf := List.ofFn_injective heq
  ext i
  have e := congrFun hf i
  constructor <;> intro mem
  · exact of_decide_eq_true (e.symm.trans (decide_eq_true mem))
  · exact of_decide_eq_true (e.trans (decide_eq_true mem))

theorem exists_subsetBits (m : ℕ) (bits : List Bool) (length : bits.length = m) :
    ∃ s : Finset (Fin m), subsetBits s = bits ∧ s.card = bits.count true := by
  subst m
  let s := Finset.univ.filter (fun i : Fin bits.length => bits.get i = true)
  have same : subsetBits s = bits := by
    calc
      subsetBits s = List.ofFn bits.get := by
        unfold subsetBits
        congr 1
        funext i
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        cases bits.get i <;> rfl
      _ = bits := List.ofFn_get bits
  exact ⟨s, same, by rw [← trueCount_subsetBits, same]⟩

abbrev Pairs (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).offDiag)
abbrev Choices (n : ℕ) :=
  ↥((Finset.univ : Finset (Fin (2 * (n - 2)))).powersetCard (n - 2))
abbrev Words (n : ℕ) := {word : List (Fin n) //
  word.length = 2 * (n - 1) ∧ wordProduct (finRotate n) word = 1 ∧ ∀ edge, edge ∈ word}

theorem distinct_pair {n : ℕ} (pair : Pairs n) : pair.val.1 ≠ pair.val.2 :=
  (Finset.mem_offDiag.mp pair.property).2.2

theorem choice_bits_balanced {n : ℕ} (choice : Choices n) :
    (subsetBits choice.val).count true = n - 2 ∧ (subsetBits choice.val).count false = n - 2 := by
  have ht := trueCount_subsetBits choice.val
  rw [(Finset.mem_powersetCard.mp choice.property).2] at ht
  have hsum := count_bits (subsetBits choice.val)
  have length : (subsetBits choice.val).length = 2 * (n - 2) := List.length_ofFn
  exact ⟨ht, by omega⟩

theorem invalid_positive_test {n : ℕ} (hn : 3 ≤ n) {x y z : Fin n} (off : z ≠ x)
    (h : (n : ℤ) = (n : ℤ) * (atVertex z x - atVertex z y)) : False := by
  rw [atVertex, ite_eq_right off, zero_sub] at h
  unfold atVertex at h
  by_cases hz : z = y
  · rw [ite_eq_left hz, mul_neg_one] at h
    omega
  · rw [ite_eq_right hz, neg_zero, mul_zero] at h
    omega

theorem winders_unique {n : ℕ} (hn : 3 ≤ n) (a b x y : Fin n) (hab : a ≠ b)
    (h : ∀ pos : Fin n, (n : ℤ) * (atVertex pos a - atVertex pos b) =
      (n : ℤ) * (atVertex pos x - atVertex pos y)) : a = x ∧ b = y := by
  have ax : a = x := by
    by_contra off
    have k := h a
    simp only [atVertex, ite_true, ite_eq_right hab, sub_zero, mul_one] at k
    exact invalid_positive_test hn off k
  have by' : b = y := by
    by_contra off
    have k := h b
    rw [← ax] at k
    simp only [atVertex, ite_eq_right (Ne.symm hab), ite_eq_right off, ite_true,
      zero_sub, neg_zero, mul_neg_one, mul_zero] at k
    omega
  exact ⟨ax, by'⟩

def choiceToWord {n : ℕ} (hn : 3 ≤ n) (input : Pairs n × Choices n) : Words n :=
  let pair := input.1
  let bits := subsetBits input.2.val
  let counts := choice_bits_balanced input.2
  let valid := build_valid hn (distinct_pair pair) bits counts.1 counts.2
  ⟨build pair.val.1 pair.val.2 bits, valid.1, valid.2.1, valid.2.2.1⟩

theorem choiceToWord_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (choiceToWord hn) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ equal
  have heq : build a.val.1 a.val.2 (subsetBits s.val) =
      build b.val.1 b.val.2 (subsetBits t.val) := congrArg Subtype.val equal
  have hs := choice_bits_balanced s
  have ht := choice_bits_balanced t
  have vs := build_valid hn (distinct_pair a) (subsetBits s.val) hs.1 hs.2
  have vt := build_valid hn (distinct_pair b) (subsetBits t.val) ht.1 ht.2
  have wp := winders_unique hn a.val.1 a.val.2 b.val.1 b.val.2 (distinct_pair a)
    (fun pos => (vs.2.2.2.2 pos).symm.trans ((congrArg (displacement (finRotate n) pos) heq).trans
      (vt.2.2.2.2 pos)))
  have pairEq : a = b := Subtype.ext (Prod.ext wp.1 wp.2)
  subst b
  have result := congrArg (readBits a.val.1 a.val.2) heq
  have bitsEq : subsetBits s.val = subsetBits t.val :=
    vs.2.2.2.1.symm.trans (result.trans vt.2.2.2.1)
  have eq : s = t := Subtype.ext (subsetBits_injective bitsEq)
  rw [eq]

theorem choiceToWord_surjective {n : ℕ} (hn : 3 ≤ n) : Function.Surjective (choiceToWord hn) := by
  rintro ⟨word, length, closed, full⟩
  obtain ⟨x, y, split, motion⟩ := full_word_winds hn word full length closed
  have dx : displacement (finRotate n) x word = n := by simp [motion, atVertex, split]
  have dy : displacement (finRotate n) y word = -(n : ℤ) := by simp [motion, atVertex, Ne.symm split]
  obtain ⟨two, forward⟩ := short_winding_words_are_forward hn x y split word length closed dx dy
  have counts := readBits_counts hn split word forward
  rw [dx, dy, two] at counts
  let bits := readBits x y word
  have countT : bits.count true = n - 2 := by
    change (n : ℤ) = (bits.count true : ℤ) + 2 ∧ _ at counts
    omega
  have countF : bits.count false = n - 2 := by
    change _ ∧ -(n : ℤ) = -((bits.count false : ℤ) + 2) at counts
    omega
  have bitLength : bits.length = 2 * (n - 2) := by have := count_bits bits; omega
  obtain ⟨s, hbits, hs⟩ := exists_subsetBits _ bits bitLength
  let choice : Choices n := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs.trans countT⟩⟩
  let pair : Pairs n := ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, split⟩⟩
  refine ⟨(pair, choice), Subtype.ext ?_⟩
  change build x y (subsetBits s) = word
  rw [hbits]
  have realized := realizes_build hn x y split bits bitLength
  apply forward_words_unique _ _ realized.forward forward
  · rw [realized.length, bitLength, length]
    omega
  · exact realized.decode

noncomputable def choiceEquivWords {n : ℕ} (hn : 3 ≤ n) : Pairs n × Choices n ≃ Words n :=
  Equiv.ofBijective (choiceToWord hn) ⟨choiceToWord_injective hn, choiceToWord_surjective hn⟩

theorem card_words {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (Words n) = n * (n - 1) * Nat.choose (2 * (n - 2)) (n - 2) := by
  rw [← Nat.card_congr (choiceEquivWords hn), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe, Finset.offDiag_card, Finset.card_powersetCard]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Nat.mul_sub_one]

end ShapiroCycleCounting
