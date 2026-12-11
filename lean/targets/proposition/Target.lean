import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (v : ℕ) (hv : 3 ≤ v),
      let cyclicSucc : Fin v → Fin v :=
        fun i => ⟨(i.val + 1) % v, Nat.mod_lt _ (by omega)⟩
      let identityWords : Finset (Fin (2 * (v - 1)) → Fin v) :=
        Finset.univ.filter fun word =>
          Function.Surjective word ∧
            (List.ofFn (fun j => Equiv.swap (word j) (cyclicSucc (word j)))).prod = 1
      let catalanIndex := v - 2
      identityWords.card =
        v * (v - 1) ^ 2 * (Nat.choose (2 * catalanIndex) catalanIndex / (catalanIndex + 1))
