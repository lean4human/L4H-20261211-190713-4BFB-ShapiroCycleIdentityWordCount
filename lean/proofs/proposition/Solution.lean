import Target
import ShapiroCycleCounting

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro v hv
  let cyclicSucc : Fin v → Fin v := fun i => ⟨(i.val + 1) % v, Nat.mod_lt _ (by omega)⟩
  let wordSet : Finset (Fin (2 * (v - 1)) → Fin v) :=
    Finset.univ.filter fun word => Function.Surjective word ∧
      (List.ofFn (fun j => Equiv.swap (word j) (cyclicSucc (word j)))).prod = 1
  change wordSet.card = v * (v - 1) ^ 2 *
    (Nat.choose (2 * (v - 2)) (v - 2) / (v - 2 + 1))
  have sameSuccessor (i : Fin v) : cyclicSucc i = finRotate v i := by
    apply Fin.ext
    have h := ShapiroCycleMotion.rotate_value hv i
    change (i.val + 1) % v = (finRotate v i).val
    exact_mod_cast h.symm
  have wordCondition (f : Fin (2 * (v - 1)) → Fin v) :
      f ∈ wordSet ↔ ShapiroCycleFlux.wordProduct (finRotate v) (List.ofFn f) = 1 ∧
        ∀ edge, edge ∈ List.ofFn f := by
    simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and,
      ShapiroCycleFlux.wordProduct, List.map_ofFn, Function.comp_def, sameSuccessor]
    rw [and_comm]
    simp [Function.Surjective, List.mem_ofFn]
  let toWords (input : wordSet) : ShapiroCycleCounting.Words v :=
    ⟨List.ofFn input.val, List.length_ofFn, (wordCondition input.val).mp input.property⟩
  have equiv : wordSet ≃ ShapiroCycleCounting.Words v := by
    apply Equiv.ofBijective toWords
    constructor
    · intro a b equal
      exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val equal))
    · rintro ⟨xs, len, value, full⟩
      have represented {m : ℕ} (l : List (Fin v)) (length : l.length = m) :
          ∃ f : Fin m → Fin v, List.ofFn f = l := by
        subst m
        exact ⟨l.get, List.ofFn_get l⟩
      obtain ⟨f, rfl⟩ := represented xs len
      exact ⟨⟨f, (wordCondition f).mpr ⟨value, full⟩⟩, Subtype.ext rfl⟩
  have cardEq := Nat.card_congr equiv
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ShapiroCycleCounting.card_words hv] at cardEq
  rw [cardEq]
  let k := v - 2
  have cat : Nat.choose (2 * k) k = (k + 1) * (Nat.choose (2 * k) k / (k + 1)) := by
    rw [← Nat.centralBinom, ← catalan_eq_centralBinom_div]
    exact (succ_mul_catalan_eq_centralBinom k).symm
  change v * (v - 1) * Nat.choose (2 * k) k =
    v * (v - 1) ^ 2 * (Nat.choose (2 * k) k / (k + 1))
  have hK : k + 1 = v - 1 := by dsimp [k]; omega
  conv_lhs => rw [cat, hK]
  rw [hK]
  ring
