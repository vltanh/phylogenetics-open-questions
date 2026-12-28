module

public import MultifurcatingDTL.Defs
import all MultifurcatingDTL.Defs

public noncomputable section

open Finset
open scoped BigOperators

namespace MultifurcatingDTL

variable {G B Taxon : Type} [DecidableEq G] [DecidableEq B] [DecidableEq Taxon]

omit [DecidableEq Taxon] in
private theorem same_slice_last (m : Model G B Taxon) (x : B) (path : List B)
    (chain : (x :: path).IsChain (contemporary m)) :
    m.slice x = m.slice ((x :: path).getLast (by simp)) := by
  induction path generalizing x with
  | nil => rfl
  | cons y path ih =>
    obtain ⟨first, rest⟩ := List.isChain_cons_cons.mp chain
    exact first.1.trans (ih y rest)

omit [DecidableEq Taxon] in
theorem shortcuts_same_slice (m : Model G B Taxon) (exitValue : B → Score) (x : B) :
    movePathCost (contemporary m) (m.transfer + m.loss) exitValue x =
      min (exitValue x) (((m.transfer + m.loss : ℕ) : Score) +
        sInf {s | ∃ y, contemporary m x y ∧ s = exitValue y}) := by
  let price : ℕ := m.transfer + m.loss
  let exits : Set Score := {s | ∃ y, contemporary m x y ∧ s = exitValue y}
  change movePathCost (contemporary m) price exitValue x =
    min (exitValue x) ((price : Score) + sInf exits)
  unfold movePathCost
  apply le_antisymm
  · refine le_min ?_ ?_
    · apply sInf_le
      exact ⟨[], by simp, by simp⟩
    · rw [ENat.add_sInf (a := (price : ℕ∞)) (s := exits)]
      refine le_iInf fun s => le_iInf fun hs => ?_
      obtain ⟨y, hy, rfl⟩ := hs
      apply sInf_le
      exact ⟨[y], by simpa using hy, by simp⟩
  · apply le_sInf
    rintro s ⟨path, chain, rfl⟩
    cases path with
    | nil => simp
    | cons y rest =>
      let dest := ((x :: y :: rest).getLast (by simp))
      have hdate : m.slice x = m.slice dest := same_slice_last m x (y :: rest) chain
      change min (exitValue x) ((price : Score) + sInf exits) ≤
        (((y :: rest).length * price : ℕ) : Score) + exitValue dest
      by_cases he : dest = x
      · rw [he]
        refine (min_le_left _ _).trans ?_
        exact le_add_self
      · have hmember : exitValue dest ∈ exits := ⟨dest, ⟨hdate, Ne.symm he⟩, rfl⟩
        have hp : (price : Score) ≤ (((y :: rest).length * price : ℕ) : Score) := by
          exact_mod_cast Nat.le_mul_of_pos_left price (by simp)
        exact (min_le_right _ _).trans (add_le_add hp (sInf_le hmember))

omit [DecidableEq B] in
theorem binary_species_boundary (profile : B → Finset G → Score) (loss : ℕ)
    {i j : G} {x y : B} (differentChildren : i ≠ j) (_differentDaughters : x ≠ y) :
    daughterPrefix profile loss [x, y] {i, j} =
      min (min (profile x {i, j} + (loss : Score)) (profile y {i, j} + (loss : Score)))
          (min (profile x {i} + profile y {j}) (profile x {j} + profile y {i})) := by
  classical
  have singletonPowerset (a : G) : ({a} : Finset G).powerset = {∅, {a}} := by
    simpa using Finset.powerset_insert (∅ : Finset G) a
  have pairPowerset : ({i, j} : Finset G).powerset = {∅, {i}, {j}, {i, j}} := by
    rw [Finset.powerset_insert, singletonPowerset]
    ext a
    simp
    tauto
  have pairNotSingleton : ({i, j} : Finset G) ≠ {i} := by
    intro same
    have hj : j ∈ ({i, j} : Finset G) := by simp
    rw [same, Finset.mem_singleton] at hj
    exact differentChildren hj.symm
  have removeLeft : ({i, j} : Finset G) \ {i} = {j} := by
    ext a
    simp
    grind
  have removeRight : ({i, j} : Finset G) \ {j} = {i} := by
    ext a
    simp
    grind
  have swappedPair : ({i, j} : Finset G) ⊆ {j, i} := by
    rw [Finset.pair_comm]
  simp [daughterPrefix, daughterWeights, pairPowerset, singletonPowerset, pairNotSingleton, swappedPair,
    removeLeft, removeRight, Finset.inf_insert, Finset.inf_singleton, differentChildren]
  ac_rfl

theorem subset_operation_count (full : Finset G) :
    ∑ a ∈ full.powerset, a.powerset.card = 3 ^ full.card := by
  simpa [Finset.card_powerset, Finset.prod_const] using
    (Finset.prod_add (fun _ : G => (2 : ℕ)) (fun _ : G => (1 : ℕ)) full).symm

theorem cheapest_attained (costs : ℕ → Prop) (existsCost : ∃ n, costs n) :
    ∃ p, costs p ∧ cheapest costs = (p : Score) ∧ ∀ n, costs n → p ≤ n := by
  classical
  have hmin : ∀ n, costs n → Nat.find existsCost ≤ n := fun _ h => Nat.find_min' existsCost h
  refine ⟨Nat.find existsCost, Nat.find_spec existsCost, ?_, hmin⟩
  unfold cheapest
  apply le_antisymm
  · exact sInf_le ⟨_, Nat.find_spec existsCost, rfl⟩
  · apply le_sInf
    rintro _ ⟨n, hn, rfl⟩
    exact_mod_cast hmin n hn

theorem cheapest_infeasible (costs : ℕ → Prop) :
    cheapest costs = ⊤ ↔ ¬∃ n, costs n := by
  constructor
  · intro top feasible
    obtain ⟨p, _, hp, _⟩ := cheapest_attained costs feasible
    exact (ENat.natCast_ne_top p) (hp.symm.trans top)
  · intro infeasible
    have empty : {s : Score | ∃ p : ℕ, costs p ∧ s = (p : Score)} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp, _⟩
      exact infeasible ⟨p, hp⟩
    rw [cheapest, empty, sInf_empty]

end MultifurcatingDTL
