module

public import UnrootedMDC.Roots

@[expose] public section

namespace UnrootedMDC.Tree

variable {α : Type}

theorem goodColors_of_good_pair (p : α → Bool) (qs : List (α → Bool))
    (hqs : SplitDominated p qs) (g : Tree α)
    (hp : rootGood p g = true) (hn : rootGood (compl p) g = true) : GoodColors qs g := by
  intro q hq
  rcases hqs q hq with h | h
  · exact rootGood_mono h g hp
  · exact rootGood_mono h g hn

theorem sum_frontier_le_cover (qs : List (α → Bool)) (a b g : Tree α)
    (hg : g ∈ rootings a b) :
    (qs.map (fun q => frontier q a b - 1)).sum ≤
      (qs.map (fun q => cover q g - 1)).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.sub_le_sub_right (frontier_le_cover_rooting q a b g hg) 1) ih

theorem sum_cover_eq_frontier_of_good (qs : List (α → Bool)) (a b g : Tree α)
    (hg : g ∈ rootings a b) (hgood : GoodColors qs g) :
    (qs.map (fun q => cover q g - 1)).sum =
      (qs.map (fun q => frontier q a b - 1)).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq : rootGood q g = true := hgood q (by simp)
    have htail : GoodColors qs g := fun c hc => hgood c (by simp [hc])
    simp only [List.map_cons, List.sum_cons]
    rw [cover_eq_rootFrontier_of_rootGood q g hq, rootings_frontier q a b g hg, ih htail]

/-- Simultaneous attainment is proved from actual root rotations and colours,
not supplied as a hypothesis about a numerical cost matrix. -/
theorem simultaneous_minimum (p : α → Bool) (qs : List (α → Bool))
    (hqs : SplitDominated p qs) (a b : Tree α)
    (hp : hits p a || hits p b = true)
    (hn : hits (compl p) a || hits (compl p) b = true) :
    ∃ g ∈ rootings a b,
      (qs.map (fun q => cover q g - 1)).sum =
        (qs.map (fun q => frontier q a b - 1)).sum ∧
      ∀ g' ∈ rootings a b,
        (qs.map (fun q => cover q g - 1)).sum ≤
          (qs.map (fun q => cover q g' - 1)).sum := by
  obtain ⟨g, hg, hpg, hng⟩ := exists_good_pair p a b hp hn
  have hgood := goodColors_of_good_pair p qs hqs g hpg hng
  have heq := sum_cover_eq_frontier_of_good qs a b g hg hgood
  refine ⟨g, hg, heq, ?_⟩
  intro g' hg'
  rw [heq]
  exact sum_frontier_le_cover qs a b g' hg'

theorem mem_leaves_of_mem_clades (s c : Tree α) (hc : c ∈ clades s) :
    ∀ x, x ∈ c.leaves → x ∈ s.leaves := by
  induction s with
  | leaf y =>
    simp only [clades, List.mem_singleton] at hc
    subst c
    exact fun _ hx => hx
  | fork a b ia ib =>
    simp only [clades, List.mem_cons, List.mem_append] at hc
    rcases hc with h | h | h
    · subst c; exact fun _ hx => hx
    · intro x hx
      exact List.mem_append.mpr (Or.inl (ia h x hx))
    · intro x hx
      exact List.mem_append.mpr (Or.inr (ib h x hx))

theorem hits_iff_mem_leaf (p : α → Bool) (t : Tree α) :
    hits p t = true ↔ ∃ x ∈ t.leaves, p x = true := by
  induction t with
  | leaf y => simp [hits, leaves]
  | fork a b ia ib =>
    simp only [hits, Bool.or_eq_true, ia, ib, leaves, List.mem_append]
    constructor
    · intro h
      rcases h with ⟨x, hx, hp⟩ | ⟨x, hx, hp⟩
      · exact ⟨x, Or.inl hx, hp⟩
      · exact ⟨x, Or.inr hx, hp⟩
    · rintro ⟨x, hx | hx, hp⟩
      · exact Or.inl ⟨x, hx, hp⟩
      · exact Or.inr ⟨x, hx, hp⟩

theorem exists_leaf (t : Tree α) : ∃ x, x ∈ t.leaves := by
  induction t with
  | leaf x => exact ⟨x, by simp [leaves]⟩
  | fork a b ia ib =>
    obtain ⟨x, hx⟩ := ia
    exact ⟨x, List.mem_append.mpr (Or.inl hx)⟩

variable [DecidableEq α]

theorem speciesColors_splitDominated (s t : Tree α)
    (hdis : ∀ x, x ∈ s.leaves → x ∉ t.leaves) :
    SplitDominated (fun x => decide (x ∈ s.leaves)) (speciesColors (.fork s t)) := by
  intro q hq
  simp only [speciesColors, properClades, List.mem_map, List.mem_append] at hq
  obtain ⟨c, hc, rfl⟩ := hq
  rcases hc with hc | hc
  · right
    intro x hx
    simp only [compl, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    simp only [cladeColor, decide_eq_true_eq]
    intro hxc
    exact hx (mem_leaves_of_mem_clades s c hc x hxc)
  · left
    intro x hx
    simp only [decide_eq_true_eq] at hx
    simp only [cladeColor, decide_eq_true_eq]
    intro hxc
    exact hdis x hx (mem_leaves_of_mem_clades t c hc x hxc)

/-- Exact reconciliation of an unrooted gene tree with a literal rooted
species tree. Every taxon is represented; species labels are distinct. -/
theorem literal_reconciliation_minimum (a b s t : Tree α)
    (hdis : ∀ x, x ∈ s.leaves → x ∉ t.leaves)
    (hsame : SameTaxa (.fork a b) (.fork s t)) :
    ∃ g ∈ rootings a b,
      extraScore g (.fork s t) = edgeScore a b (.fork s t) ∧
      ∀ g' ∈ rootings a b, extraScore g (.fork s t) ≤ extraScore g' (.fork s t) := by
  let p : α → Bool := fun x => decide (x ∈ s.leaves)
  have hp : hits p a || hits p b = true := by
    change hits p (.fork a b) = true
    apply (hits_iff_mem_leaf p (.fork a b)).mpr
    obtain ⟨x, hx⟩ := exists_leaf s
    exact ⟨x, (hsame x).mpr (List.mem_append.mpr (Or.inl hx)), by simp [p, hx]⟩
  have hn : hits (compl p) a || hits (compl p) b = true := by
    change hits (compl p) (.fork a b) = true
    apply (hits_iff_mem_leaf (compl p) (.fork a b)).mpr
    obtain ⟨x, hx⟩ := exists_leaf t
    have hnx : x ∉ s.leaves := fun hxs => hdis x hxs hx
    exact ⟨x, (hsame x).mpr (List.mem_append.mpr (Or.inr hx)), by simp [compl, p, hnx]⟩
  exact simultaneous_minimum p (speciesColors (.fork s t))
    (speciesColors_splitDominated s t hdis) a b hp hn

end UnrootedMDC.Tree
