module

public import RootPolytomy.Proofs

public section

namespace RootPolytomy

open scoped Classical

variable {X : Type}

private theorem path_of_graft_old {T : RootedTree (Option X)} {x : Option X} {p : List ℕ}
    (hx : x ≠ none) (hp : HasPath (graft T) x p) :
    ∃ q, p = 0 :: q ∧ HasPath T x q :=
  (path_graft.mp hp).resolve_right (fun h => hx h.1)

variable [Fintype X]

private theorem path_of_graft_sentinel {T : RootedTree (Option X)} {p : List ℕ}
    (fresh : none ∉ leaves T) (hp : HasPath (graft T) none p) :
    p = [1] := by
  rcases path_graft.mp hp with ⟨q, _, hq⟩ | hq
  · exact (fresh (mem_leaves.mpr ⟨q, hq⟩)).elim
  · exact hq.2

private theorem shows_graft_old [DecidableEq (Option X)]
    {T : RootedTree (Option X)} {pair : Finset (Option X)} {c : Option X}
    (fresh : none ∉ leaves T) (hc : c ≠ none) :
    Shows (graft T) pair c ↔ Shows T pair c := by
  constructor
  · rintro ⟨a, b, p, q, r, hab, hac, hbc, he, hp, hq, hr, hpr, hqr⟩
    have ha : a ≠ none := by
      intro ha
      subst a
      have hb : b ≠ none := Ne.symm hab
      obtain ⟨v, rfl, _⟩ := path_of_graft_old hb hq
      rw [path_of_graft_sentinel fresh hp] at hpr
      simp [lcaDepth] at hpr
    have hb : b ≠ none := by
      intro hb
      subst b
      obtain ⟨v, rfl, _⟩ := path_of_graft_old hab hp
      rw [path_of_graft_sentinel fresh hq] at hpr
      simp [lcaDepth] at hpr
    obtain ⟨p', rfl, hp'⟩ := path_of_graft_old ha hp
    obtain ⟨q', rfl, hq'⟩ := path_of_graft_old hb hq
    obtain ⟨r', rfl, hr'⟩ := path_of_graft_old hc hr
    exact ⟨a, b, p', q', r', hab, hac, hbc, he, hp', hq', hr',
      by simpa [lcaDepth] using hpr, by simpa [lcaDepth] using hqr⟩
  · rintro ⟨a, b, p, q, r, hab, hac, hbc, he, hp, hq, hr, hpr, hqr⟩
    refine ⟨a, b, 0 :: p, 0 :: q, 0 :: r, hab, hac, hbc, he, ?_, ?_, ?_, ?_, ?_⟩
    · exact path_graft.mpr (Or.inl ⟨p, rfl, hp⟩)
    · exact path_graft.mpr (Or.inl ⟨q, rfl, hq⟩)
    · exact path_graft.mpr (Or.inl ⟨r, rfl, hr⟩)
    · simpa [lcaDepth] using hpr
    · simpa [lcaDepth] using hqr

private theorem shows_graft_sentinel [DecidableEq (Option X)]
    {T : RootedTree (Option X)} {pair : Finset (Option X)}
    (fresh : none ∉ leaves T) :
    Shows (graft T) pair none ↔ pair ∈ (leaves T).powersetCard 2 := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨a, b, p, q, r, hab, ha, hb, rfl, hp, hq, hr, hpr, hqr⟩
    obtain ⟨p', _, hp'⟩ := path_of_graft_old ha hp
    obtain ⟨q', _, hq'⟩ := path_of_graft_old hb hq
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_leaves.mpr ⟨p', hp'⟩
      · exact mem_leaves.mpr ⟨q', hq'⟩
    · exact Finset.card_eq_two.mpr ⟨a, b, hab, rfl⟩
  · rintro ⟨inc, card⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp card
    have ha : a ∈ leaves T := inc (by simp)
    have hb : b ∈ leaves T := inc (by simp)
    have hane : a ≠ none := fun he => fresh (he ▸ ha)
    have hbne : b ≠ none := fun he => fresh (he ▸ hb)
    obtain ⟨p, hp⟩ := mem_leaves.mp ha
    obtain ⟨q, hq⟩ := mem_leaves.mp hb
    refine ⟨a, b, 0 :: p, 0 :: q, [1], hab, hane, hbne, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact path_graft.mpr (Or.inl ⟨p, rfl, hp⟩)
    · exact path_graft.mpr (Or.inl ⟨q, rfl, hq⟩)
    · exact path_graft.mpr (Or.inr ⟨rfl, rfl⟩)
    · simp [lcaDepth]
    · simp [lcaDepth]

private theorem no_shows_sentinel [DecidableEq (Option X)]
    {T : RootedTree (Option X)} {pair : Finset (Option X)}
    (fresh : none ∉ leaves T) : ¬ Shows T pair none := by
  rintro ⟨a, b, p, q, r, hab, ha, hb, he, hp, hq, hr, hpr, hqr⟩
  exact fresh (mem_leaves.mpr ⟨r, hr⟩)

private theorem mem_scorePairs {T G : RootedTree (Option X)} {p : Finset (Option X) × Option X} :
    p ∈ scorePairs T G ↔ Shows T p.1 p.2 ∧ Shows G p.1 p.2 := by
  classical
  simp only [scorePairs, Finset.mem_filter, Finset.mem_univ, true_and]
  have same (U : RootedTree (Option X)) {d e : DecidableEq (Option X)} :
      @Shows _ d U p.1 p.2 ↔ @Shows _ e U p.1 p.2 := by
    rw [Subsingleton.elim d e]
  exact and_congr (same T) (same G)

private theorem pairScore_graft (T G : RootedTree (Option X))
    (fresh : none ∉ leaves T) (inc : leaves G ⊆ leaves T) :
    pairScore (graft T) (graft G) = pairScore T G + (leaves G).card.choose 2 := by
  classical
  have freshG : none ∉ leaves G := fun hg => fresh (inc hg)
  let extra := ((leaves G).powersetCard 2).product ({none} : Finset (Option X))
  have extra_mem (p : Finset (Option X) × Option X) :
      p ∈ extra ↔ p.1 ∈ (leaves G).powersetCard 2 ∧ p.2 = none :=
    Finset.mem_product.trans (and_congr_right fun _ => Finset.mem_singleton)
  have disjoint : Disjoint (scorePairs T G) extra := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    have h : p.2 = none := by simpa [extra] using (Finset.mem_product.mp he).2
    have hold := (mem_scorePairs.mp hp).1
    rw [h] at hold
    exact no_shows_sentinel fresh hold
  have eq : scorePairs (graft T) (graft G) = scorePairs T G ∪ extra := by
    ext p
    simp only [Finset.mem_union, mem_scorePairs, extra_mem]
    by_cases hn : p.2 = none
    · rw [hn, shows_graft_sentinel fresh, shows_graft_sentinel freshG]
      simp only [and_true, no_shows_sentinel fresh, false_and, false_or]
      exact ⟨And.right, fun h => ⟨(Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp h).1.trans inc, (Finset.mem_powersetCard.mp h).2⟩), h⟩⟩
    · simp [shows_graft_old fresh hn, shows_graft_old freshG hn, hn]
  rw [pairScore, eq, Finset.card_union_of_disjoint disjoint, pairScore]
  simp [extra, Finset.card_powersetCard]

theorem graft_score_offset (T : RootedTree (Option X)) (G : List (RootedTree (Option X)))
    (fresh : none ∉ leaves T) (inc : ∀ g ∈ G, leaves g ⊆ leaves T) :
    score (graft T) (G.map graft) = score T G + offset G := by
  simp only [score, offset, List.map_map, Function.comp_def]
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left (fun g hg => pairScore_graft T g fresh (inc g hg))

private theorem fullStar_path {x : Option X} {p : List ℕ}
    (hp : HasPath fullStar x p) :
    ∃ i a, p = [i] ∧ x = some a ∧ (Finset.univ : Finset X).toList[i]? = some a := by
  unfold fullStar at hp
  cases hp with
  | @branch _ c i _ q hc hq =>
    rw [List.getElem?_map] at hc
    cases hi : (Finset.univ : Finset X).toList[i]? with
    | none => simp [hi] at hc
    | some a =>
      simp [hi] at hc
      subst c
      cases hq
      exact ⟨i, a, rfl, rfl, hi⟩

private theorem fullStar_no_shows [DecidableEq (Option X)]
    (pair : Finset (Option X)) (c : Option X) : ¬ Shows fullStar pair c := by
  rintro ⟨a, b, p, q, r, hab, hac, hbc, he, hp, hq, hr, hpr, hqr⟩
  obtain ⟨i, a', rfl, rfl, hi⟩ := fullStar_path hp
  obtain ⟨j, b', rfl, rfl, hj⟩ := fullStar_path hq
  have hij : i ≠ j := by
    intro hij
    subst j
    rw [hi] at hj
    exact hab hj
  simp [lcaDepth, hij] at hpr

private theorem fullStar_pairScore (T : RootedTree (Option X)) :
    pairScore T fullStar = 0 := by
  classical
  simp [pairScore, scorePairs, fullStar_no_shows]

theorem administrative_star_score (T : RootedTree (Option X))
    (G : List (RootedTree (Option X))) (complete : leaves T = oldTaxa)
    (included : ∀ g ∈ G, leaves g ⊆ oldTaxa) :
    score (graft T) (paddedGenes G) = score T G + offset G + (Fintype.card X).choose 2 := by
  have fresh : none ∉ leaves T := by simp [complete]
  have hg : ∀ g ∈ G, leaves g ⊆ leaves T := by simpa only [complete] using included
  have hs : leaves (fullStar : RootedTree (Option X)) ⊆ leaves T := by simp [complete]
  have card : (leaves (fullStar : RootedTree (Option X))).card = Fintype.card X := by
    simp [oldTaxa]
  have off := pairScore_graft T fullStar fresh hs
  rw [fullStar_pairScore, zero_add, card] at off
  calc
    score (graft T) (paddedGenes G) =
        score (graft T) (G.map graft) + pairScore (graft T) (graft fullStar) := by
      simp [score, paddedGenes]
    _ = _ := by rw [graft_score_offset T G fresh hg, off]

end RootPolytomy
