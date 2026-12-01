module

public import AstralRatio.Coverage
public import AstralRatio.ForcedGeometry
public import AstralRatio.InstanceTrees

@[expose] public section

namespace AstralRatio

open AstralHierarchy

/-- The six inequalities for four different quartet labels. -/
def FourDistinct {α : Type*} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

section Generic
variable {α : Type*} [DecidableEq α]

theorem displays_swap_left_iff (t : AstralHierarchy.Tree α) (a b c d : α) :
    Displays t a b c d ↔ Displays t b a c d := by
  constructor <;> intro h <;>
    exact displays_swap_pairs (displays_swap_right (displays_swap_pairs h))

theorem displays_swap_right_iff (t : AstralHierarchy.Tree α) (a b c d : α) :
    Displays t a b c d ↔ Displays t a b d c :=
  ⟨displays_swap_right, displays_swap_right⟩

theorem displays_swap_pairs_iff (t : AstralHierarchy.Tree α) (a b c d : α) :
    Displays t a b c d ↔ Displays t c d a b :=
  ⟨displays_swap_pairs, displays_swap_pairs⟩

theorem stateOn_one_iff (t : AstralHierarchy.Tree α) (ht : Valid t) (f : Fin 4 → α) :
    stateOn (some t) f = 1 ↔ Displays t (f 0) (f 2) (f 1) (f 3) := by
  classical
  constructor
  · intro h
    change (if Displays t (f 0) (f 1) (f 2) (f 3) then (0 : Fin 4) else
      if Displays t (f 0) (f 2) (f 1) (f 3) then 1 else
      if Displays t (f 0) (f 3) (f 1) (f 2) then 2 else 3) = 1 at h
    split_ifs at h with h0 h1 h2 <;> simp_all
  · exact stateOn_of_display_one t ht f

theorem stateOn_two_iff (t : AstralHierarchy.Tree α) (ht : Valid t) (f : Fin 4 → α) :
    stateOn (some t) f = 2 ↔ Displays t (f 0) (f 3) (f 1) (f 2) := by
  classical
  constructor
  · intro h
    change (if Displays t (f 0) (f 1) (f 2) (f 3) then (0 : Fin 4) else
      if Displays t (f 0) (f 2) (f 1) (f 3) then 1 else
      if Displays t (f 0) (f 3) (f 1) (f 2) then 2 else 3) = 2 at h
    split_ifs at h with h0 h1 h2 <;> simp_all
  · exact stateOn_of_display_two t ht f

set_option maxHeartbeats 400000 in
/-- Reordering the same four leaves does not lose any displayed resolution.
    All 24 permutations are exhausted after removing repeated-index cases. -/
theorem displays_permutation_iff (t u : AstralHierarchy.Tree α) (ht : Valid t) (hu : Valid u)
    (f : Fin 4 → α) (he : stateOn (some t) f = stateOn (some u) f)
    (i j r s : Fin 4) (hd : FourDistinct i j r s) :
    Displays t (f i) (f j) (f r) (f s) ↔ Displays u (f i) (f j) (f r) (f s) := by
  have h0 : Displays t (f 0) (f 1) (f 2) (f 3) ↔
      Displays u (f 0) (f 1) (f 2) (f 3) := by
    rw [← stateOn_zero_iff t f, ← stateOn_zero_iff u f, he]
  have h1 : Displays t (f 0) (f 2) (f 1) (f 3) ↔
      Displays u (f 0) (f 2) (f 1) (f 3) := by
    rw [← stateOn_one_iff t ht f, ← stateOn_one_iff u hu f, he]
  have h2 : Displays t (f 0) (f 3) (f 1) (f 2) ↔
      Displays u (f 0) (f 3) (f 1) (f 2) := by
    rw [← stateOn_two_iff t ht f, ← stateOn_two_iff u hu f, he]
  have swapLeft {a b c d : α} (h : Displays t a b c d ↔ Displays u a b c d) :
      Displays t b a c d ↔ Displays u b a c d :=
    (displays_swap_left_iff t b a c d).trans (h.trans (displays_swap_left_iff u a b c d))
  have swapRight {a b c d : α} (h : Displays t a b c d ↔ Displays u a b c d) :
      Displays t a b d c ↔ Displays u a b d c :=
    (displays_swap_right_iff t a b d c).trans (h.trans (displays_swap_right_iff u a b c d))
  have swapPairs {a b c d : α} (h : Displays t a b c d ↔ Displays u a b c d) :
      Displays t c d a b ↔ Displays u c d a b :=
    (displays_swap_pairs_iff t c d a b).trans (h.trans (displays_swap_pairs_iff u a b c d))
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [FourDistinct] at hd
  all_goals first
    | exact h0
    | exact swapLeft (h0)
    | exact swapRight (h0)
    | exact swapRight (swapLeft (h0))
    | exact swapPairs h0
    | exact swapLeft (swapPairs h0)
    | exact swapRight (swapPairs h0)
    | exact swapRight (swapLeft (swapPairs h0))
    | exact h1
    | exact swapLeft (h1)
    | exact swapRight (h1)
    | exact swapRight (swapLeft (h1))
    | exact swapPairs h1
    | exact swapLeft (swapPairs h1)
    | exact swapRight (swapPairs h1)
    | exact swapRight (swapLeft (swapPairs h1))
    | exact h2
    | exact swapLeft (h2)
    | exact swapRight (h2)
    | exact swapRight (swapLeft (h2))
    | exact swapPairs h2
    | exact swapLeft (swapPairs h2)
    | exact swapRight (swapPairs h2)
    | exact swapRight (swapLeft (swapPairs h2))

def ThreeIn (S : Finset α) (a b c d : α) : Prop :=
  (a ∈ S ∧ b ∈ S ∧ c ∈ S) ∨ (a ∈ S ∧ b ∈ S ∧ d ∈ S) ∨
  (a ∈ S ∧ c ∈ S ∧ d ∈ S) ∨ (b ∈ S ∧ c ∈ S ∧ d ∈ S)

def SeparatingQuartet (S : Finset α) (a b c d : α) : Prop :=
  (Separates S a b c d ∨ Separates S c d a b) ∨
  (Separates S a c b d ∨ Separates S b d a c) ∨
  (Separates S a d b c ∨ Separates S b c a d)

def HasResolution (t : AstralHierarchy.Tree α) (a b c d : α) : Prop :=
  Displays t a b c d ∨ Displays t a c b d ∨ Displays t a d b c

/-- A binary branching either keeps three selected taxa together or already
    separates exactly two of the four. This is a propositional partition fact. -/
theorem three_union_step (L R : Finset α) (a b c d : α)
    (h : ThreeIn (L ∪ R) a b c d) :
    ThreeIn L a b c d ∨ ThreeIn R a b c d ∨
      SeparatingQuartet L a b c d ∨ SeparatingQuartet R a b c d := by
  simp only [ThreeIn, SeparatingQuartet, Separates, Finset.mem_union] at *
  grind

theorem resolution_of_clusters_subset {t u : AstralHierarchy.Tree α} (a b c d : α)
    (hsub : clusters t ⊆ clusters u) (h : HasResolution t a b c d) :
    HasResolution u a b c d := by
  rcases h with ⟨S, hS, hs⟩ | ⟨S, hS, hs⟩ | ⟨S, hS, hs⟩
  · exact Or.inl ⟨S, hsub hS, hs⟩
  · exact Or.inr (Or.inl ⟨S, hsub hS, hs⟩)
  · exact Or.inr (Or.inr ⟨S, hsub hS, hs⟩)

theorem resolution_of_separating_cluster (t : AstralHierarchy.Tree α) (S : Finset α)
    (a b c d : α) (hS : S ∈ clusters t) (h : SeparatingQuartet S a b c d) :
    HasResolution t a b c d := by
  rcases h with h | h | h
  · exact Or.inl ⟨S, hS, h⟩
  · exact Or.inr (Or.inl ⟨S, hS, h⟩)
  · exact Or.inr (Or.inr ⟨S, hS, h⟩)

/-- Literal binary-tree induction proves quartet resolution, allowing one
    selected taxon outside the rooted hierarchy (the external outgroup). -/
theorem hasResolution_of_three (t : AstralHierarchy.Tree α) (a b c d : α)
    (hd : FourDistinct a b c d) (h : ThreeIn (leaves t) a b c d) :
    HasResolution t a b c d := by
  induction t generalizing a b c d with
  | leaf x =>
    rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
    simp only [ThreeIn, leaves, Finset.mem_singleton] at h
    rcases h with ⟨ha, hb, hc⟩ | ⟨ha, hb, hd⟩ | ⟨ha, hc, hd⟩ | ⟨hb, hc, hd⟩
    · exact False.elim (hab (ha.trans hb.symm))
    · exact False.elim (hab (ha.trans hb.symm))
    · exact False.elim (hac (ha.trans hc.symm))
    · exact False.elim (hbc (hb.trans hc.symm))
  | fork l r ihl ihr =>
    rcases three_union_step (leaves l) (leaves r) a b c d h with hl | hr | hl | hr
    · exact resolution_of_clusters_subset a b c d
        (fun _ hs => left_cluster hs) (ihl a b c d hd hl)
    · exact resolution_of_clusters_subset a b c d
        (fun _ hs => right_cluster hs) (ihr a b c d hd hr)
    · exact resolution_of_separating_cluster (.fork l r) (leaves l) a b c d
        (left_cluster (leaves_mem_clusters l)) hl
    · exact resolution_of_separating_cluster (.fork l r) (leaves r) a b c d
        (right_cluster (leaves_mem_clusters r)) hr

theorem fourDistinct_embedding (f : Fin 4 → α) (hf : Function.Injective f) :
    FourDistinct (f 0) (f 1) (f 2) (f 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    have he := hf h
    norm_num at he

theorem threeIn_erase [Fintype α] (r : α) (f : Fin 4 → α) (hf : Function.Injective f) :
    ThreeIn (Finset.univ.erase r) (f 0) (f 1) (f 2) (f 3) := by
  have hd := fourDistinct_embedding f hf
  simp only [ThreeIn, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases h0 : f 0 = r <;> by_cases h1 : f 1 = r <;>
    by_cases h2 : f 2 = r <;> by_cases h3 : f 3 = r <;> simp_all [FourDistinct]

theorem stateOn_lt_three_of_three (t : AstralHierarchy.Tree α) (ht : Valid t) (f : Fin 4 → α)
    (hf : Function.Injective f) (h : ThreeIn (leaves t) (f 0) (f 1) (f 2) (f 3)) :
    (stateOn (some t) f).val < 3 := by
  rcases hasResolution_of_three t _ _ _ _ (fourDistinct_embedding f hf) h with h0 | h1 | h2
  · rw [(stateOn_zero_iff t f).mpr h0]
    decide
  · rw [stateOn_of_display_one t ht f h1]
    decide
  · rw [stateOn_of_display_two t ht f h2]
    decide

/-- Quartet determinacy only needs four distinct leaves. A missing cluster
    supplies a,b,c in the three crossing regions and the external outgroup r. -/
theorem clusters_subset_of_distinct_displays (t u : AstralHierarchy.Tree α) (hu : Valid u)
    (hsame : leaves t = leaves u) (r : α) (hroot : r ∉ leaves u)
    (hdisplay : ∀ a b c d, FourDistinct a b c d →
      Displays t a b c d → Displays u a b c d) : clusters t ⊆ clusters u := by
  classical
  intro A hA
  by_contra hmissing
  have hAsub : A ⊆ leaves u := by
    simpa [hsame] using cluster_subset_leaves t hA
  obtain ⟨B, hB, hcross⟩ := forced_crossing u A (clusters u)
    (cluster_nonempty t hA) hAsub (fun _ h => h) hmissing
  have hnd : ¬ Disjoint A B := fun h => hcross (Or.inl h)
  have hnab : ¬ A ⊆ B := fun h => hcross (Or.inr (Or.inl h))
  have hnba : ¬ B ⊆ A := fun h => hcross (Or.inr (Or.inr h))
  have hae : ∃ a, a ∈ A ∧ a ∈ B := by
    by_contra h
    push_neg at h
    exact hnd (Finset.disjoint_left.mpr h)
  have hbe : ∃ b, b ∈ A ∧ b ∉ B := by
    by_contra h
    push_neg at h
    exact hnab h
  have hce : ∃ c, c ∈ B ∧ c ∉ A := by
    by_contra h
    push_neg at h
    exact hnba h
  obtain ⟨a, haA, haB⟩ := hae
  obtain ⟨b, hbA, hbB⟩ := hbe
  obtain ⟨c, hcB, hcA⟩ := hce
  have hrA : r ∉ A := fun h => hroot (hAsub h)
  have hrB : r ∉ B := fun h => hroot (cluster_subset_leaves u hB h)
  have hd : FourDistinct a b c r := by
    exact ⟨fun he => hbB (he ▸ haB), fun he => hcA (he ▸ haA),
      fun he => hrA (he ▸ haA), fun he => hcA (he ▸ hbA),
      fun he => hrA (he ▸ hbA), fun he => hrB (he ▸ hcB)⟩
  have htq : Displays t a b c r :=
    ⟨A, hA, Or.inl ⟨haA, hbA, hcA, hrA⟩⟩
  have huq : Displays u a c b r :=
    ⟨B, hB, Or.inl ⟨haB, hcB, hbB, hrB⟩⟩
  exact displays_exclusive u hu (hdisplay a b c r hd htq) huq

end Generic

variable {k H m : ℕ}

/-- Every valid full candidate displays exactly one quartet on each support;
    the sentinel value 3 never occurs in the phylogenetic search space. -/
theorem full_tree_state_resolved (t : AstralHierarchy.Tree (Taxon k H m)) (ht : Valid t)
    (hleaves : leaves t =
      (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m))
    (q : Support k H (m+1)) : (stateOn (some t) (quartetEmbedding q)).val < 3 := by
  apply stateOn_lt_three_of_three t ht (quartetEmbedding q) (quartetEmbedding_injective q)
  simpa only [hleaves] using
    threeIn_erase (rootTaxon k H m) (quartetEmbedding q) (quartetEmbedding_injective q)

theorem distinct_displays_of_support_states (t u : AstralHierarchy.Tree (Taxon k H m))
    (ht : Valid t) (hu : Valid u)
    (hstates : ∀ q : Support k H (m+1),
      stateOn (some t) (quartetEmbedding q) = stateOn (some u) (quartetEmbedding q))
    (a b c d : Taxon k H m) (hd : FourDistinct a b c d) :
    Displays t a b c d ↔ Displays u a b c d := by
  let S : Finset (Taxon k H m) := {a,b,c,d}
  have hS : S.card = 4 := by
    rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
    simp [S, hab, hac, had, hbc, hbd, hcd,
      Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  obtain ⟨q, hq⟩ := quartet_support_coverage S hS
  have ha : a ∈ fourSet (quartetEmbedding q) := by rw [hq]; simp [S]
  have hb : b ∈ fourSet (quartetEmbedding q) := by rw [hq]; simp [S]
  have hc : c ∈ fourSet (quartetEmbedding q) := by rw [hq]; simp [S]
  have hdd : d ∈ fourSet (quartetEmbedding q) := by rw [hq]; simp [S]
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hdd
  rw [← hi, ← hj, ← hr, ← hs] at hd ⊢
  rcases hd with ⟨hij, hir, his, hjr, hjs, hrs⟩
  have hind : FourDistinct i j r s :=
    ⟨fun he => hij (congrArg (quartetEmbedding q) he),
     fun he => hir (congrArg (quartetEmbedding q) he),
     fun he => his (congrArg (quartetEmbedding q) he),
     fun he => hjr (congrArg (quartetEmbedding q) he),
     fun he => hjs (congrArg (quartetEmbedding q) he),
     fun he => hrs (congrArg (quartetEmbedding q) he)⟩
  exact displays_permutation_iff t u ht hu (quartetEmbedding q) (hstates q) i j r s hind

/-- Equality of the actual quartet table implies equality of the labelled
    unrooted topology, represented by clusters relative to the same outgroup. -/
theorem clusters_eq_of_support_states (t u : AstralHierarchy.Tree (Taxon k H m))
    (ht : Valid t) (hu : Valid u) (hsame : leaves t = leaves u)
    (hroot : rootTaxon k H m ∉ leaves t)
    (hstates : ∀ q : Support k H (m+1),
      stateOn (some t) (quartetEmbedding q) = stateOn (some u) (quartetEmbedding q)) :
    clusters t = clusters u := by
  have hd := distinct_displays_of_support_states t u ht hu hstates
  apply Finset.Subset.antisymm
  · exact clusters_subset_of_distinct_displays t u hu hsame (rootTaxon k H m)
      (by simpa [hsame] using hroot) (fun a b c d h => (hd a b c d h).mp)
  · exact clusters_subset_of_distinct_displays u t ht hsame.symm (rootTaxon k H m)
      hroot (fun a b c d h => (hd a b c d h).mpr)

end AstralRatio
