module
public import StrideConsistency.History

@[expose] public section
namespace StrideConsistency
variable {α : Type*} [DecidableEq α]

theorem score_zero_iff (U R : Finset α) (calls : List (Finset α)) :
    score U R calls = 0 ↔ ∀ C ∈ calls, ¬Straddles U R C := by
  classical
  induction calls with
  | nil => simp [score]
  | cons C cs ih =>
      by_cases h : Straddles U R C
      · simp [score, h]
      · simp [score, h, ih]

theorem score_append (U R : Finset α) (a b : List (Finset α)) :
    score U R (a ++ b) = score U R a + score U R b := by
  classical
  induction a with
  | nil => simp [score]
  | cons C cs ih => simp [score, ih, Nat.add_assoc]

theorem score_pos_of_call {U R C : Finset α} {calls : List (Finset α)}
    (hC : C ∈ calls) (h : Straddles U R C) : 0 < score U R calls := by
  by_contra hn
  have hz : score U R calls = 0 := by omega
  exact (score_zero_iff U R calls).mp hz C hC h

theorem partition_complement {A B : Finset α} (hd : Disjoint A B) :
    (A ∪ B) \ A = B := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hA | hB, hn⟩
    · exact False.elim (hn hA)
    · exact hB
  · intro hB
    exact ⟨Or.inr hB, fun hA => Finset.disjoint_left.mp hd hA hB⟩

theorem subset_complement {U A B : Finset α} (hsub : B ⊆ U) (hd : Disjoint A B) :
    B ⊆ U \ A := by
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨hsub hx, fun ha => Finset.disjoint_left.mp hd ha hx⟩

theorem proper_clade_side {a b : Tree α} {C : Finset α}
    (hC : C ∈ (Tree.fork a b).clades) (hp : C ≠ (Tree.fork a b).taxa) :
    C ⊆ a.taxa ∨ C ⊆ b.taxa := by
  simp only [Tree.clades, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with hC | hC | hC
  · exact False.elim (hp hC)
  · exact Or.inl (Tree.clade_subset hC)
  · exact Or.inr (Tree.clade_subset hC)

theorem sound_true_score_zero {a b : Tree α} (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls) :
    score (Tree.fork a b).taxa a.taxa calls = 0 := by
  apply (score_zero_iff _ _ _).mpr
  intro C hC hc
  obtain ⟨mem, proper⟩ := sound C hC
  rcases proper_clade_side mem proper with hA | hB
  · exact hc.1 hA
  · apply hc.2
    simpa [Tree.taxa, partition_complement valid.2.2] using hB

theorem sound_other_score_zero {a b : Tree α} (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls) :
    score (Tree.fork a b).taxa b.taxa calls = 0 := by
  apply (score_zero_iff _ _ _).mpr
  intro C hC hc
  obtain ⟨mem, proper⟩ := sound C hC
  rcases proper_clade_side mem proper with hA | hB
  · apply hc.2
    have heq : (a.taxa ∪ b.taxa) \ b.taxa = a.taxa := by
      simpa [Finset.union_comm] using partition_complement valid.2.2.symm
    simpa [Tree.taxa, heq] using hA
  · exact hc.1 hB

theorem straddles_nontrivial {U R C : Finset α} (sub : C ⊆ U)
    (h : Straddles U R C) : 1 < C.card := by
  classical
  obtain ⟨x, hx, hxr⟩ := Finset.not_subset.mp h.1
  obtain ⟨y, hy, hyr⟩ := Finset.not_subset.mp h.2
  have yr : y ∈ R := by
    by_contra hn
    exact hyr (Finset.mem_sdiff.mpr ⟨sub hy, hn⟩)
  apply Finset.one_lt_card.mpr
  refine ⟨x, hx, y, hy, ?_⟩
  intro hxy
  exact hxr (hxy.symm ▸ yr)

theorem no_straddle_cases {U R C : Finset α} (h : ¬Straddles U R C) :
    C ⊆ R ∨ C ⊆ U \ R := by
  classical
  unfold Straddles at h
  tauto

theorem partition_root_from_sides {A B R : Finset α}
    (root : RootSplit (A ∪ B) R)
    (ha : ¬Straddles (A ∪ B) R A) (hb : ¬Straddles (A ∪ B) R B) :
    R = A ∨ R = B := by
  rcases no_straddle_cases ha with ha | ha <;>
    rcases no_straddle_cases hb with hb | hb
  · have hU : A ∪ B ⊆ R := Finset.union_subset ha hb
    exact False.elim (root.2.2 (Finset.Subset.antisymm root.2.1 hU))
  · left
    apply Finset.Subset.antisymm _ ha
    intro x hx
    rcases Finset.mem_union.mp (root.2.1 hx) with hxA | hxB
    · exact hxA
    · exact False.elim ((Finset.mem_sdiff.mp (hb hxB)).2 hx)
  · right
    apply Finset.Subset.antisymm _ hb
    intro x hx
    rcases Finset.mem_union.mp (root.2.1 hx) with hxA | hxB
    · exact False.elim ((Finset.mem_sdiff.mp (ha hxA)).2 hx)
    · exact hxB
  · obtain ⟨x, hx⟩ := root.1
    rcases Finset.mem_union.mp (root.2.1 hx) with hxA | hxB
    · exact False.elim ((Finset.mem_sdiff.mp (ha hxA)).2 hx)
    · exact False.elim ((Finset.mem_sdiff.mp (hb hxB)).2 hx)

/-- Two root-child witnesses identify the root among all bipartitions, and hence
    among all edges of the given unrooted species tree. -/
theorem root_certificate {a b : Tree α} (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls)
    (witnesses : RootWitnesses a.taxa b.taxa calls)
    {R : Finset α} (root : RootSplit (Tree.fork a b).taxa R) :
    score (Tree.fork a b).taxa R calls = 0 ↔ R = a.taxa ∨ R = b.taxa := by
  constructor
  · intro hz
    have hc := (score_zero_iff _ _ _).mp hz
    apply partition_root_from_sides root
    · intro h
      exact hc a.taxa (witnesses.1 (straddles_nontrivial Finset.subset_union_left h)) h
    · intro h
      exact hc b.taxa (witnesses.2 (straddles_nontrivial Finset.subset_union_right h)) h
  · rintro (rfl | rfl)
    · exact sound_true_score_zero valid sound
    · exact sound_other_score_zero valid sound

theorem absent_left_rootchild_zero {a b c : Tree α}
    (valid : (Tree.fork (.fork a b) c).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork (.fork a b) c) calls)
    (absent : (a.taxa ∪ b.taxa) ∉ calls) :
    score (Tree.fork (.fork a b) c).taxa a.taxa calls = 0 := by
  apply (score_zero_iff _ _ _).mpr
  intro C hC hc
  obtain ⟨mem, proper⟩ := sound C hC
  simp only [Tree.clades, Finset.mem_insert, Finset.mem_union] at mem
  rcases mem with heq | ((heq | (ha | hb)) | hcc)
  · exact proper heq
  · exact absent (heq ▸ hC)
  · exact hc.1 (Tree.clade_subset ha)
  · apply hc.2
    exact (Tree.clade_subset hb).trans
      (subset_complement (Finset.subset_union_right.trans Finset.subset_union_left)
        valid.1.2.2)
  · apply hc.2
    exact (Tree.clade_subset hcc).trans
      (subset_complement Finset.subset_union_right
        (valid.2.2.mono_left Finset.subset_union_left))

theorem left_grandchild_root_split {a b c : Tree α}
    (valid : (Tree.fork (.fork a b) c).Valid) :
    RootSplit (Tree.fork (.fork a b) c).taxa a.taxa ∧
      a.taxa ≠ (Tree.fork a b).taxa ∧ a.taxa ≠ c.taxa := by
  have sub : a.taxa ⊆ (a.taxa ∪ b.taxa) ∪ c.taxa :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have notParent : a.taxa ≠ a.taxa ∪ b.taxa := by
    intro h
    obtain ⟨x, hx⟩ := b.taxa_nonempty
    have hxa : x ∈ a.taxa := by rw [h]; exact Finset.mem_union_right _ hx
    exact Finset.disjoint_left.mp valid.1.2.2 hxa hx
  have notOther : a.taxa ≠ c.taxa := by
    intro h
    obtain ⟨x, hx⟩ := a.taxa_nonempty
    exact Finset.disjoint_left.mp valid.2.2
      (Finset.mem_union_left _ hx) (h ▸ hx)
  have notU : a.taxa ≠ (a.taxa ∪ b.taxa) ∪ c.taxa := by
    intro h
    obtain ⟨x, hx⟩ := b.taxa_nonempty
    have hxa : x ∈ a.taxa := by
      rw [h]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    exact Finset.disjoint_left.mp valid.1.2.2 hxa hx
  exact ⟨⟨a.taxa_nonempty, sub, notU⟩, notParent, notOther⟩

theorem root_certificate_necessary_left {a b : Tree α}
    (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls)
    (unique : ∀ R, RootSplit (Tree.fork a b).taxa R →
      score (Tree.fork a b).taxa R calls = 0 → R = a.taxa ∨ R = b.taxa) :
    1 < a.taxa.card → a.taxa ∈ calls := by
  classical
  intro ha
  cases a with
  | tip x => simp [Tree.taxa] at ha
  | fork a₁ a₂ =>
      by_contra absent
      obtain ⟨root, hn₁, hn₂⟩ := left_grandchild_root_split valid
      have zero := absent_left_rootchild_zero valid sound absent
      exact (unique _ root zero).elim hn₁ hn₂

theorem root_certificate_iff {a b : Tree α} (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls) :
    RootWitnesses a.taxa b.taxa calls ↔
      ∀ R, RootSplit (Tree.fork a b).taxa R →
        (score (Tree.fork a b).taxa R calls = 0 ↔ R = a.taxa ∨ R = b.taxa) := by
  constructor
  · intro witnesses R root
    exact root_certificate valid sound witnesses root
  · intro unique
    constructor
    · exact root_certificate_necessary_left valid sound (fun R hR hz => (unique R hR).mp hz)
    · have valid' : (Tree.fork b a).Valid := ⟨valid.2.1, valid.1, valid.2.2.symm⟩
      have sound' : SoundCalls (.fork b a) calls := by
        intro C hC
        simpa [Tree.clades, Tree.taxa, Finset.union_comm] using sound C hC
      apply root_certificate_necessary_left valid' sound'
      intro R hR hz
      have hR' : RootSplit (Tree.fork a b).taxa R := by
        simpa [Tree.taxa, Finset.union_comm] using hR
      have hz' : score (Tree.fork a b).taxa R calls = 0 := by
        simpa [Tree.taxa, Finset.union_comm] using hz
      exact ((unique R hR').mp hz').symm

theorem root_certificate_necessary_left_edges {a b : Tree α}
    (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls)
    (unique : ∀ R ∈ (Tree.fork a b).blocks, RootSplit (Tree.fork a b).taxa R →
      score (Tree.fork a b).taxa R calls = 0 → R = a.taxa ∨ R = b.taxa) :
    1 < a.taxa.card → a.taxa ∈ calls := by
  classical
  intro ha
  cases a with
  | tip x => simp [Tree.taxa] at ha
  | fork a₁ a₂ =>
      by_contra absent
      obtain ⟨root, hn₁, hn₂⟩ := left_grandchild_root_split valid
      have zero := absent_left_rootchild_zero valid sound absent
      have mem : a₁.taxa ∈ (Tree.fork (.fork a₁ a₂) b).blocks := by
        exact (((Tree.fork (.fork a₁ a₂) b).blocks_cover).2 a₁.taxa
          (by simp [Tree.clades, a₁.taxa_mem_clades])).1
      exact (unique _ mem root zero).elim hn₁ hn₂

/-- The exact criterion for the actual edge candidates (both block orientations
    are retained and the two orientations of the root denote one edge). -/
theorem root_certificate_edges_iff {a b : Tree α} (valid : (Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls) :
    RootWitnesses a.taxa b.taxa calls ↔
      ∀ R ∈ (Tree.fork a b).blocks, RootSplit (Tree.fork a b).taxa R →
        (score (Tree.fork a b).taxa R calls = 0 ↔ R = a.taxa ∨ R = b.taxa) := by
  constructor
  · intro witnesses R _ root
    exact root_certificate valid sound witnesses root
  · intro unique
    constructor
    · exact root_certificate_necessary_left_edges valid sound
        (fun R hR root hz => (unique R hR root).mp hz)
    · have valid' : (Tree.fork b a).Valid := ⟨valid.2.1, valid.1, valid.2.2.symm⟩
      have sound' : SoundCalls (.fork b a) calls := by
        intro C hC
        simpa [Tree.clades, Tree.taxa, Finset.union_comm] using sound C hC
      apply root_certificate_necessary_left_edges valid' sound'
      intro R hR root hz
      have hR' : R ∈ (Tree.fork a b).blocks := by
        simpa [Tree.blocks, Tree.clades, Tree.taxa, Finset.union_comm] using hR
      have root' : RootSplit (Tree.fork a b).taxa R := by
        simpa [Tree.taxa, Finset.union_comm] using root
      have hz' : score (Tree.fork a b).taxa R calls = 0 := by
        simpa [Tree.taxa, Finset.union_comm] using hz
      exact ((unique R hR' root').mp hz').symm

/-- A deterministic contamination certificate. Good loci have zero true score and
    at least W wrong-root votes; arbitrary bad loci contribute at most E true-root
    conflicts. If W > E, their union still selects the correct root uniquely. -/
theorem robust_batch {U A R : Finset α} {good bad : List (Finset α)} {W E : ℕ}
    (true_good : score U A good = 0) (wrong_good : W ≤ score U R good)
    (true_bad : score U A bad ≤ E) (gap : E < W) :
    score U A (good ++ bad) < score U R (good ++ bad) := by
  rw [score_append, score_append, true_good]
  omega

end StrideConsistency
