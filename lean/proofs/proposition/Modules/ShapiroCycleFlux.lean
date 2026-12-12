import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Int.Basic

namespace ShapiroCycleFlux

variable {V : Type*} [DecidableEq V]

def atVertex (position vertex : V) : ℤ :=
  if position = vertex then 1 else 0

def step (next : V ≃ V) (position edge : V) : V :=
  Equiv.swap edge (next edge) position

def stepFlux (next : V ≃ V) (position edge query : V) : ℤ :=
  if edge = query then atVertex position edge - atVertex position (next edge) else 0

theorem stepBalance (next : V ≃ V) (hnext : ∀ a, next a ≠ a)
    (position edge vertex : V) :
    stepFlux next position edge vertex - stepFlux next position edge (next.symm vertex) =
      atVertex position vertex - atVertex (step next position edge) vertex := by
  have hedge : edge ≠ next edge := Ne.symm (hnext edge)
  have hiff : edge = next.symm vertex ↔ next edge = vertex := by
    constructor
    · intro h
      rw [h, next.apply_symm_apply]
    · intro h
      rw [← h, next.symm_apply_apply]
  by_cases start : position = edge
  · subst position
    simp [stepFlux, step, atVertex, hedge, hiff]
  · by_cases finish : position = next edge
    · subst position
      simp [stepFlux, step, atVertex, hnext edge, hiff]
      split <;> split <;> omega
    · simp [stepFlux, step, atVertex, start, finish, Equiv.swap_apply_of_ne_of_ne]

def endpoint (next : V ≃ V) : V → List V → V
  | position, [] => position
  | position, edge :: rest => endpoint next (step next position edge) rest

def flux (next : V ≃ V) (query : V) : V → List V → ℤ
  | _, [] => 0
  | position, edge :: rest =>
      stepFlux next position edge query + flux next query (step next position edge) rest

theorem balance (next : V ≃ V) (hnext : ∀ a, next a ≠ a)
    (vertex position : V) (word : List V) :
    flux next vertex position word - flux next (next.symm vertex) position word =
      atVertex position vertex - atVertex (endpoint next position word) vertex := by
  induction word generalizing position with
  | nil => simp [flux, endpoint]
  | cons edge rest ih =>
      simp only [flux, endpoint]
      have hstep := stepBalance next hnext position edge vertex
      have hrest := ih (step next position edge)
      omega

theorem fluxConstantOnOrbit (next : V ≃ V) (hnext : ∀ a, next a ≠ a)
    (vertex position : V) (word : List V) (closed : endpoint next position word = position) :
    ∀ k : ℕ, flux next (((next : V → V))^[k] vertex) position word = flux next vertex position word := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := balance next hnext (next (((next : V → V))^[k] vertex)) position word
      rw [next.symm_apply_apply, closed] at h
      omega


def wordProduct (next : V ≃ V) (word : List V) : Equiv.Perm V :=
  (word.map fun edge => Equiv.swap edge (next edge)).prod

theorem endpoint_eq_inverse_product (next : V ≃ V) (position : V) (word : List V) :
    endpoint next position word = (wordProduct next word)⁻¹ position := by
  induction word generalizing position with
  | nil => simp [endpoint, wordProduct]
  | cons edge rest ih =>
      rw [endpoint, ih]
      simp [wordProduct, step, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]

theorem closed_iff_product_eq_one (next : V ≃ V) (word : List V) :
    (∀ position, endpoint next position word = position) ↔ wordProduct next word = 1 := by
  simp only [endpoint_eq_inverse_product]
  constructor
  · intro h
    have hinv : (wordProduct next word)⁻¹ = 1 := Equiv.ext h
    simpa using congrArg Inv.inv hinv
  · intro h
    simp [h]


theorem flux_append (next : V ≃ V) (query position : V) (before after : List V) :
    flux next query position (before ++ after) =
      flux next query position before + flux next query (endpoint next position before) after := by
  induction before generalizing position with
  | nil => simp [flux, endpoint]
  | cons edge rest ih => simp [flux, endpoint, ih, Int.add_assoc]

theorem flux_eq_zero_of_not_mem (next : V ≃ V) (query position : V) (word : List V)
    (absent : query ∉ word) : flux next query position word = 0 := by
  induction word generalizing position with
  | nil => rfl
  | cons edge rest ih =>
      have hedge : edge ≠ query := fun h => absent (by simp [h])
      have hrest : query ∉ rest := fun h => absent (List.mem_cons_of_mem edge h)
      simp [flux, stepFlux, hedge, ih _ hrest]

theorem flux_of_unique_edge (next : V ≃ V) (query position : V) (before after : List V)
    (noBefore : query ∉ before) (noAfter : query ∉ after) :
    flux next query position (before ++ query :: after) =
      atVertex (endpoint next position before) query -
        atVertex (endpoint next position before) (next query) := by
  rw [flux_append, flux_eq_zero_of_not_mem _ _ _ _ noBefore]
  simp [flux, stepFlux, flux_eq_zero_of_not_mem _ _ _ _ noAfter]

theorem unique_edge_fixes_flux (next : V ≃ V) (hnext : ∀ a, next a ≠ a)
    (query : V) (before after : List V) (noBefore : query ∉ before) (noAfter : query ∉ after) :
    ∃ x y : V, x ≠ y ∧ ∀ position,
      flux next query position (before ++ query :: after) =
        atVertex position x - atVertex position y := by
  let prefixPerm := wordProduct next before
  refine ⟨prefixPerm query, prefixPerm (next query), ?_, ?_⟩
  · exact fun h => hnext query (prefixPerm.injective h).symm
  · intro position
    rw [flux_of_unique_edge next query position before after noBefore noAfter,
        endpoint_eq_inverse_product]
    change (if prefixPerm.symm position = query then 1 else 0) -
        (if prefixPerm.symm position = next query then 1 else 0) = _
    simp [atVertex, Equiv.symm_apply_eq]


theorem exists_count_eq_one [Fintype V] (word : List V) (full : ∀ edge : V, edge ∈ word)
    (short : word.length < 2 * Fintype.card V) :
    ∃ edge : V, word.count edge = 1 := by
  classical
  by_contra! h
  have support : word.toFinset = Finset.univ := by
    ext edge
    simp [full]
  have hsum := List.sum_toFinset_count_eq_length word
  rw [support] at hsum
  have lower :
      Finset.sum (Finset.univ : Finset V) (fun _ => (2 : ℕ)) ≤
        Finset.sum (Finset.univ : Finset V) (fun edge => word.count edge) := by
    apply Finset.sum_le_sum
    intro edge _
    have hpos := List.count_pos_iff.mpr (full edge)
    have hne := h edge
    omega
  rw [hsum] at lower
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at lower
  omega

theorem unique_occurrence_split (word : List V) (edge : V) (once : word.count edge = 1) :
    ∃ before after : List V, word = before ++ edge :: after ∧ edge ∉ before ∧ edge ∉ after := by
  have mem : edge ∈ word := List.count_pos_iff.mp (by omega)
  obtain ⟨before, after, hword⟩ := List.append_of_mem mem
  subst word
  simp only [List.count_append, List.count_cons, beq_self_eq_true, ite_true] at once
  refine ⟨before, after, rfl, ?_, ?_⟩
  · intro h
    have hp := List.count_pos_iff.mpr h
    omega
  · intro h
    have hp := List.count_pos_iff.mpr h
    omega

theorem short_full_word_fixes_flux [Fintype V] (next : V ≃ V) (hnext : ∀ a, next a ≠ a)
    (reach : ∀ a b : V, ∃ k : ℕ, (next : V → V)^[k] a = b)
    (word : List V) (full : ∀ edge : V, edge ∈ word)
    (short : word.length < 2 * Fintype.card V) (closed : wordProduct next word = 1) :
    ∃ x y : V, x ≠ y ∧ ∀ edge position,
      flux next edge position word = atVertex position x - atVertex position y := by
  obtain ⟨edge, once⟩ := exists_count_eq_one word full short
  obtain ⟨before, after, hword, noBefore, noAfter⟩ := unique_occurrence_split word edge once
  rw [hword] at closed ⊢
  obtain ⟨x, y, different, known⟩ :=
    unique_edge_fixes_flux next hnext edge before after noBefore noAfter
  refine ⟨x, y, different, ?_⟩
  intro query position
  obtain ⟨k, hk⟩ := reach edge query
  rw [← hk]
  exact (fluxConstantOnOrbit next hnext edge position _ ((closed_iff_product_eq_one _ _).mpr
    closed position) k).trans (known position)


def velocity (next : V ≃ V) (position edge : V) : ℤ :=
  atVertex position edge - atVertex position (next edge)

def displacement (next : V ≃ V) : V → List V → ℤ
  | _, [] => 0
  | position, edge :: rest =>
      velocity next position edge + displacement next (step next position edge) rest

theorem displacement_eq_sum_flux [Fintype V] (next : V ≃ V) (position : V) (word : List V) :
    displacement next position word =
      Finset.sum (Finset.univ : Finset V) (fun edge => flux next edge position word) := by
  induction word generalizing position with
  | nil => simp [displacement, flux]
  | cons edge rest ih =>
      simp only [displacement, flux, Finset.sum_add_distrib, ih _]
      have he : Finset.sum (Finset.univ : Finset V) (fun q => stepFlux next position edge q) =
          velocity next position edge := by simp [stepFlux, velocity, Finset.sum_ite_eq]
      rw [he]

theorem short_full_word_displacement [Fintype V] (next : V ≃ V) (hnext : ∀ a, next a ≠ a)
    (reach : ∀ a b : V, ∃ k : ℕ, (next : V → V)^[k] a = b)
    (word : List V) (full : ∀ edge : V, edge ∈ word)
    (short : word.length < 2 * Fintype.card V) (closed : wordProduct next word = 1) :
    ∃ x y : V, x ≠ y ∧ ∀ position,
      displacement next position word =
        (Fintype.card V : ℤ) * (atVertex position x - atVertex position y) := by
  obtain ⟨x, y, separate, known⟩ := short_full_word_fixes_flux next hnext reach word full short closed
  refine ⟨x, y, separate, ?_⟩
  intro position
  rw [displacement_eq_sum_flux]
  simp_rw [known, Finset.sum_const, Finset.card_univ, Int.nsmul_eq_mul]

theorem finRotate_reachable {n : ℕ} (a b : Fin n) :
    ∃ k : ℕ, (finRotate n : Fin n → Fin n)^[k] a = b := by
  have := a.neZero
  let d := b - a
  refine ⟨d.val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate]
  change a + (b - a) = b
  rw [add_comm, sub_add_cancel]

theorem finRotate_not_fixed {n : ℕ} (hn : 3 ≤ n) (a : Fin n) : finRotate n a ≠ a := by
  intro h
  have := a.neZero
  rw [finRotate_apply] at h
  have hOne : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero a).symm)
  have hc := congrArg Fin.val hOne
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at hc

theorem full_word_winds {n : ℕ} (hn : 3 ≤ n) (word : List (Fin n))
    (full : ∀ edge : Fin n, edge ∈ word) (length : word.length = 2 * (n - 1))
    (closed : wordProduct (finRotate n) word = 1) :
    ∃ x y : Fin n, x ≠ y ∧ ∀ position,
      displacement (finRotate n) position word = (n : ℤ) * (atVertex position x - atVertex position y) := by
  have short : word.length < 2 * Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    omega
  simpa only [Fintype.card_fin] using short_full_word_displacement (finRotate n)
    (finRotate_not_fixed hn) finRotate_reachable word full short closed

end ShapiroCycleFlux
