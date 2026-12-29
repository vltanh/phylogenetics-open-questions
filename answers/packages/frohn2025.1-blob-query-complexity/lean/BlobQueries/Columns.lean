module

public import BlobQueries.Adversary

@[expose] public section

noncomputable section

namespace BlobQueries.Network.Hard

open Finset

variable {n : ℕ}


open Vertex

variable {a b : Fin n} {u v : Vertex n} {Y A : Finset (Fin n)}

theorem column (a b : Fin n) (t : Bool) (i : Fin n) :
    ∃ P, Walk (model a b).toDAG root (rail t i) P ∧
      ∀ z ∈ P, z ≠ root → ∃ j, z = rail t j := by
  induction k : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases hi : i.val = 0
    · refine ⟨_, Walk.single _ (show (model a b).edge root (rail t i) from hi), ?_⟩
      intro z hz hn
      exact ⟨i, (mem_insert.mp hz).resolve_right (fun h => hn (mem_singleton.mp h))⟩
    let j : Fin n := ⟨i.val - 1, by omega⟩
    obtain ⟨P, p, hp⟩ := ih j.val (by dsimp [j]; omega) j rfl
    have e : (model a b).edge (rail t j) (rail t i) := ⟨rfl, by dsimp [j]; omega⟩
    refine ⟨_, p.step e, fun z hz hn => ?_⟩
    rcases mem_insert.mp hz with h | h
    · exact ⟨_, h⟩
    exact hp z h hn

theorem escape (e : arc a b u v) :
    ∃ (c : Fin n) (t : Bool), (∀ i, rail t i ≠ u) ∧ (∀ i, rail t i ≠ v) ∧
      ∀ j, group a b j ≠ c → fork (group a b j) ≠ v ∧ tip j ≠ v := by
  cases u with
  | root =>
    cases v with
    | rail t i => exact ⟨b, !t, by simp, by simp, by simp⟩
    | _ => exact False.elim e
  | rail t i =>
    cases v with
    | rail s j =>
      have hs : t = s := (show t = s ∧ i.val + 1 = j.val from e).1
      subst s
      exact ⟨b, !t, by simp, by simp, by simp⟩
    | hybrid j => exact ⟨b, !t, by simp, by simp, by simp⟩
    | _ => exact False.elim e
  | hybrid i =>
    cases v with
    | fork j => exact ⟨j, false, by simp, by simp, by simp⟩
    | _ => exact False.elim e
  | fork i =>
    cases v with
    | tip j =>
      refine ⟨group a b j, false, by simp, by simp, fun k hn => ⟨by simp, ?_⟩⟩
      exact fun e => hn (congrArg _ (Vertex.tip.inj e))
    | _ => exact False.elim e
  | tip i => cases v <;> exact False.elim e

theorem same_group (hs : (model a b).Split Y A) :
    ∃ c : Fin n, (∀ i ∈ A, group a b i = c) ∨ (∀ i ∈ Y \ A, group a b i = c) := by
  obtain ⟨U, ⟨u, v, e, _, _, hu⟩, hw⟩ := hs.cut
  obtain ⟨c, t, ht, ht', hne⟩ := escape (show arc a b u v from e)
  have hc (i : Fin n) (hi : i ∈ Y) (hn : group a b i ≠ c) : U root ↔ i ∈ A := by
    let k := group a b i
    have et : (model a b).edge (fork k) (tip i) := rfl
    have ef : (model a b).edge (hybrid k) (fork k) := rfl
    have eh : (model a b).edge (rail t k) (hybrid k) := rfl
    have atip : (model a b).Active Y (tip i) := ⟨i, hi, .refl _ _⟩
    have af := atip.mono (.single et)
    have ah := af.mono (.single ef)
    have ar := ah.mono (.single eh)
    obtain ⟨P, p, hp⟩ := column a b t k
    have hroot : U root ↔ U (rail t k) := by
      apply colour_route (fun x y e' ha hd => (hu x y e' ha hd).2) p ar
      intro z hz hzn
      obtain ⟨j, rfl⟩ := hp z hz hzn
      exact ht' j
    have e₁ : U (rail t k) ↔ U (hybrid k) := by
      by_contra h
      exact ht _ (hu _ _ eh ah h).1
    have e₂ : U (hybrid k) ↔ U (fork k) := by
      by_contra h
      exact (hne i hn).1 (hu _ _ ef af h).2
    have e₃ : U (fork k) ↔ U (tip i) := by
      by_contra h
      exact (hne i hn).2 (hu _ _ et atip h).2
    exact hroot.trans (e₁.trans (e₂.trans (e₃.trans (hw i hi))))
  refine ⟨c, ?_⟩
  by_cases hr : U root
  · right
    intro i hi
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hi
    exact Classical.byContradiction fun e => hn ((hc i hy e).mp hr)
  left
  intro i hi
  exact Classical.byContradiction fun e => hr ((hc i (hs.sub hi) e).mpr hi)

def pairRegion (a b : Fin n) : Vertex n → Prop
  | fork i => a = i
  | tip i => group a b i = a
  | _ => False

theorem pair_split (a b : Fin n) (hn : 4 ≤ n) :
    (model a b).Split univ {a,b} := by
  have e : (model a b).edge (hybrid a) (fork a) := rfl
  have et : (model a b).edge (fork a) (tip a) := by
    change a = group a b a
    simp [group]
  refine ⟨subset_univ _, ⟨a, by simp⟩, ?_, pairRegion a b, ⟨hybrid a, fork a, e,
    ⟨a, mem_univ _, .single et⟩, by simp [pairRegion], ?_⟩, ?_⟩
  · apply sdiff_nonempty.mpr
    intro hs
    have := (card_le_card hs).trans card_le_two
    rw [card_univ, Fintype.card_fin] at this
    omega
  · intro u v huv _ hd
    change arc a b u v at huv
    cases u <;> cases v <;> simp [arc, pairRegion] at *
    all_goals grind
  intro i _
  change group a b i = a ↔ i ∈ ({a,b} : Finset (Fin n))
  by_cases h : i = b <;> simp [group, h]

theorem collisions {i j : Fin n} (hne : i ≠ j) (he : group a b i = group a b j) :
    (i = a ∧ j = b) ∨ (j = a ∧ i = b) := by
  unfold group at he
  split_ifs at he <;> grind

theorem resolved_pair {i j k l : Fin n} (h : (model a b).Resolved i j k l)
    (hnd : [i,j,k,l].Nodup) :
    a ∈ [i,j,k,l] ∧ b ∈ [i,j,k,l] ∧ a ≠ b := by
  simp [List.nodup_cons] at hnd
  obtain ⟨c, hs | hs⟩ := same_group h
  · have hg := collisions hnd.1.1 ((hs i (by simp)).trans (hs j (by simp)).symm)
    rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> grind
  have hk : k ∈ ({i,j,k,l} : Finset (Fin n)) \ {i,j} := by
    simp [Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1]
  have hl : l ∈ ({i,j,k,l} : Finset (Fin n)) \ {i,j} := by
    simp [Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2]
  have hg := collisions hnd.2.2 ((hs k hk).trans (hs l hl).symm)
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> grind

theorem star_missing (z : Fin n) (hne : a ≠ b) (hn : 4 ≤ n) :
    {a,b} ∉ (model z z).sides univ := by
  classical
  intro hs
  have h : (model z z).Split univ {a,b} := (mem_filter.mp hs).2
  obtain ⟨c, hm⟩ := same_group h
  have hg (i) : group z z i = i := by unfold group; split <;> simp_all
  rcases hm with hm | hm
  · have ha := hm a (by simp)
    have hb := hm b (by simp)
    rw [hg] at ha hb
    exact hne (ha.trans hb.symm)
  have hsize : (univ \ ({a,b} : Finset (Fin n))).card ≤ 1 := by
    exact card_le_one.mpr fun i hi j hj =>
      ((hg i).symm.trans (hm i hi)).trans ((hm j hj).symm.trans (hg j))
  rw [card_sdiff_of_subset (subset_univ _), card_pair hne, card_univ, Fintype.card_fin] at hsize
  omega

end BlobQueries.Network.Hard
