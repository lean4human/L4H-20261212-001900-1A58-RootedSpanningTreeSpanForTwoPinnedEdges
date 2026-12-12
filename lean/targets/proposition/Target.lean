import Mathlib

open scoped BigOperators Classical

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (rates : Fin N → Fin N → ℝ) (pins : Fin 2 → Fin N × Fin N),
    let irreducible (weights : Fin N → Fin N → ℝ) : Prop :=
      ∀ a b, Relation.ReflTransGen (fun u v => 0 < weights u v) a b
    let deletedRates : Fin N → Fin N → ℝ :=
      fun a b => if ∃ i : Fin 2, pins i = (a, b) ∨ pins i = (b, a) then 0 else rates a b
    9 ≤ N →
    (∀ a b, 0 ≤ rates a b) →
    irreducible rates →
    (∀ i, (pins i).1 ≠ (pins i).2 ∧
      0 < rates (pins i).1 (pins i).2 ∧ 0 < rates (pins i).2 (pins i).1) →
    Function.Injective (fun i => Sym2.mk (pins i)) →
    irreducible deletedRates →
    let isTree (root : Fin N) (parent : Fin N → Fin N) : Prop :=
      parent root = root ∧
        (∀ v, v ≠ root → 0 < rates v (parent v)) ∧
        ∀ v, ∃ k, parent^[k] v = root
    let contains (root : Fin N) (parent : Fin N → Fin N) (u v : Fin N) : Prop :=
      u ≠ root ∧ parent u = v
    let hasStatus (root : Fin N) (parent : Fin N → Fin N) (i : Fin 2)
        (status : Option Bool) : Prop :=
      let forward := contains root parent (pins i).1 (pins i).2
      let backward := contains root parent (pins i).2 (pins i).1
      match status with
      | none => ¬ forward ∧ ¬ backward
      | some true => forward ∧ ¬ backward
      | some false => backward ∧ ¬ forward
    let tau (root : Fin N) (status : Fin 2 → Option Bool) : ℝ :=
      ∑ parent ∈ Finset.univ.filter (fun parent : Fin N → Fin N =>
          isTree root parent ∧ ∀ i, hasStatus root parent i (status i)),
        ∏ v ∈ Finset.univ.erase root, rates v (parent v)
    Module.finrank ℝ (Submodule.span ℝ (Set.range tau)) = 3
