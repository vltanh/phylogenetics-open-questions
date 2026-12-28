module

public import FixingExtremum.Clone
public import FixingExtremum.Small

@[expose] public section

/-! # The sharp examples (Corollary 3.3)

Start with the family whose graph is a five-cycle on `k + 2` elements (Theorem 3.1), and clone one
vertex of the cycle once for each further element (Lemma 3.2): each cloning adds three members. -/
namespace FixingExtremum

open Finset
variable {α : Type*} [DecidableEq α]

private theorem pair_index_injective :
    ∀ i j : Fin 5, ({i, i + 1} : Finset (Fin 5)) = {j, j + 1} → i = j := by decide

theorem cycleFamily_member_injective {U : Finset α} {c : Fin 5 → α} (inj : Function.Injective c)
    (mem : ∀ i, c i ∈ U) : Function.Injective (fun i : Fin 5 => U \ {c i, c (i + 1)}) := by
  intro i j h
  have sub (m : Fin 5) : ({c m, c (m + 1)} : Finset α) ⊆ U := by
    simp [insert_subset_iff, mem]
  have pair : ({c i, c (i + 1)} : Finset α) = {c j, c (j + 1)} := by
    have h' := congrArg (U \ ·) h
    simpa only [Finset.sdiff_sdiff_eq_self (sub i), Finset.sdiff_sdiff_eq_self (sub j)] using h'
  apply pair_index_injective
  apply map_injective ⟨c, inj⟩
  simpa [map_insert, map_singleton] using pair

/-- A vertex of the five-cycle lies in exactly three members of its family. -/
theorem cycleFamily_mark_degree {U : Finset α} {c : Fin 5 → α} (inj : Function.Injective c)
    (mem : ∀ i, c i ∈ U) : ((cycleFamily U c).filter (c 0 ∈ ·)).card = 3 := by
  rw [cycleFamily, filter_image,
    card_image_of_injOn (fun i _ j _ h => cycleFamily_member_injective inj mem h)]
  have eq : univ.filter (fun i : Fin 5 => c 0 ∈ U \ {c i, c (i + 1)}) =
      univ.filter (fun i : Fin 5 => 0 ≠ i ∧ 0 ≠ i + 1) := by
    ext i
    simp [mem 0, inj.eq_iff]
  rw [eq]
  decide

/-- **Corollary 3.3** (`cor:sharp`), the examples: on every set of `n ≥ k + 2` elements there is a
nonempty stable family of `k`-subsets with no cut and `3(n - k) - 1` members. Start with the family
of the five-cycle on `k + 2` of the elements, and clone a vertex of the cycle `n - k - 2` times. -/
theorem all_taxon_sets_attain {k : ℕ} (U : Finset α) (hk : 3 ≤ k) (hn : k + 2 ≤ U.card) :
    ∃ D : Finset (Finset α), Uniform k U D ∧ Stable U D ∧ NoCut k U D ∧
      D.Nonempty ∧ D.card = 3 * (U.card - k) - 1 := by
  obtain ⟨A, AU, Acard⟩ := exists_subset_card_eq hn
  have five : 5 ≤ A.card := by omega
  let c : Fin 5 → α := fun i => (A.equivFin.symm (Fin.castLE five i)).1
  have inj : Function.Injective c := fun i j h =>
    Fin.castLE_injective five (A.equivFin.symm.injective (Subtype.ext h))
  have mem (i : Fin 5) : c i ∈ A := (A.equivFin.symm (Fin.castLE five i)).2
  obtain ⟨un, st, nc⟩ := cycleFamily_stable_noCut inj mem Acard
  have grow : ∀ N : Finset α, N ⊆ U \ A → ∃ D : Finset (Finset α), Uniform k (A ∪ N) D ∧
      Stable (A ∪ N) D ∧ NoCut k (A ∪ N) D ∧ D.card = 5 + 3 * N.card ∧
      (D.filter (c 0 ∈ ·)).card = 3 := by
    intro N
    induction N using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨cycleFamily A c, by simpa using un, by simpa using st, by simpa using nc,
        by simpa using cycleFamily_card inj mem Acard, cycleFamily_mark_degree inj mem⟩
    | @insert z N zN ih =>
      intro sub
      obtain ⟨D, u, s, n, card, deg⟩ := ih ((subset_insert _ _).trans sub)
      have zA : z ∉ A := (mem_sdiff.mp (sub (mem_insert_self _ _))).2
      have zU : z ∉ A ∪ N := by simp [zA, zN]
      have wA : c 0 ∈ A ∪ N := mem_union_left _ (mem 0)
      have eq : A ∪ insert z N = insert z (A ∪ N) := by
        ext x
        simp only [mem_union, mem_insert]
        tauto
      rw [eq]
      refine ⟨cloneFamily D (c 0) z, clone_uniform u wA zU, clone_stable u s wA zU,
        clone_noCut u n wA zU, ?_, ?_⟩
      · rw [clone_card u zU, card, deg, card_insert_of_notMem zN]
        ring
      · rw [clone_degree u zU, deg]
  obtain ⟨D, u, s, n, card, -⟩ := grow (U \ A) Subset.rfl
  rw [union_sdiff_of_subset AU] at u s n
  have sd := card_sdiff_of_subset AU
  refine ⟨D, u, s, n, card_pos.mp (by omega), ?_⟩
  rw [card, sd, Acard]
  omega

end FixingExtremum
