import HardRecon.Defs

namespace HardRecon

theorem compatible_trans {a b c : Cell}
    (hab : compatible a b) (hbc : compatible b c) : compatible a c := by
  refine ⟨hab.1.trans hbc.1, ?_⟩
  rcases hab.2 with hne | hedge
  · by_cases hac : a.path = c.path
    · have hba : b.path <+: a.path := by simpa [hac] using hbc.1
      exact False.elim (hne (hab.1.sublist.eq_of_length_le hba.length_le))
    · exact Or.inl hac
  · exact Or.inr hedge

namespace Tree

variable {C : Type*} {allow : Tree → C → Prop} {rel : C → C → Prop}

theorem local_allowed {t : Tree} {a : Assignment C t}
    (h : Local allow rel t a) : allow t (root t a) := by
  cases t with
  | leaf x => exact h
  | node n f => exact h.1

theorem below_root {t : Tree} {a : Assignment C t} {c : C}
    (h : Below rel c t a) : rel c (root t a) := by
  cases t with
  | leaf x => exact h
  | node n f => exact h.1

theorem local_below
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (t : Tree) (a : Assignment C t) (h : Local allow rel t a)
    (c : C) (hc : rel c (root t a)) : Below rel c t a := by
  induction t generalizing c with
  | leaf x => exact hc
  | node n f ih =>
      exact ⟨hc, fun i => ih i (a.2 i) (h.2 i).2 c (htrans hc (h.2 i).1)⟩

/-- The local grammar does enforce every ancestral constraint. -/
theorem global_iff_local
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (t : Tree) (a : Assignment C t) :
    Global allow rel t a ↔ Local allow rel t a := by
  induction t with
  | leaf x => rfl
  | node n f ih =>
      constructor
      · intro h
        exact ⟨h.1, fun i => ⟨below_root (h.2.1 i), (ih i (a.2 i)).mp (h.2.2 i)⟩⟩
      · intro h
        exact ⟨h.1,
          fun i => local_below (allow := allow) (rel := rel) htrans (f i) (a.2 i)
            (h.2 i).2 a.1 (h.2 i).1,
          fun i => (ih i (a.2 i)).mpr (h.2 i).2⟩

/-- Every tree has a genuine observed leaf; empty-label subtrees are impossible. -/
theorem commonAncestor_witness (t : Tree) :
    ∃ x : Path, ∀ p, commonAncestor p t → p <+: x := by
  induction t with
  | leaf x => exact ⟨x, fun _ h => h⟩
  | node n f ih =>
      obtain ⟨x, hx⟩ := ih (0 : Fin (n + 2))
      exact ⟨x, fun p hp => hx p (hp (0 : Fin (n + 2)))⟩

theorem allowed_commonAncestor (s : SpeciesTree) {stem : Bool}
    (t : Tree) (c : s.State stem) (h : allowed s t c) :
    commonAncestor c.val.path t := by
  cases t with
  | leaf x =>
      have hc : c.val = ⟨x, false⟩ := h.1
      simp [commonAncestor, hc]
  | node n f =>
      by_cases he : c.val.edge = true
      · exact (by simpa [allowed, he] using h :
          n = 0 ∧ commonAncestor c.val.path (.node n f)).2
      · exact (by simpa [allowed, he] using h :
          isLCA c.val.path (.node n f) ∧ separated s c.val.path f).1.1

/-- A nonbinary gene vertex can never be a duplication. -/
theorem nonbinary_not_duplication (s : SpeciesTree) {stem : Bool}
    {n : ℕ} (f : Fin (n + 2) → Tree) (hn : n ≠ 0) (c : s.State stem)
    (h : allowed s (.node n f) c) : c.val.edge = false := by
  cases he : c.val.edge with
  | false => rfl
  | true =>
      have hzero : n = 0 := (by simpa [allowed, he] using h :
        n = 0 ∧ commonAncestor c.val.path (.node n f)).1
      exact False.elim (hn hzero)

end Tree

/-- On a shared species path, the numerical rank condition is exactly cell
ancestry, including the exceptional equality permitted on an edge. -/
theorem compatible_iff_rank {c d : Cell} {x : Path}
    (hc : c.path <+: x) (hd : d.path <+: x) :
    compatible c d ↔ rankCompatible c.rank d.rank := by
  constructor
  · rintro ⟨hp, hn | he⟩
    · have hlen : c.path.length < d.path.length := by
        have hle := hp.length_le
        have hne : c.path.length ≠ d.path.length := fun h => hn (hp.eq_of_length h)
        omega
      cases hce : c.edge <;> cases hde : d.edge <;>
        simp only [rankCompatible, Cell.rank, hce, hde, Bool.false_eq_true,
          ite_false, ite_true] <;> omega
    · cases hde : d.edge <;>
        simp only [rankCompatible, Cell.rank, he, hde, Bool.false_eq_true,
          ite_false, ite_true] <;> have hlen := hp.length_le <;> omega
  · intro hr
    have hlen : c.path.length ≤ d.path.length := by
      cases hce : c.edge <;> cases hde : d.edge <;>
        simp only [rankCompatible, Cell.rank, hce, hde, Bool.false_eq_true,
          ite_false, ite_true] at hr <;> omega
    refine ⟨List.prefix_of_prefix_length_le hc hd hlen, ?_⟩
    by_cases he : c.edge = true
    · exact Or.inr he
    · left
      intro hpath
      cases hde : d.edge <;>
        simp only [rankCompatible, Cell.rank, he, hde, hpath, Bool.false_eq_true,
          ite_false, ite_true] at hr <;> omega

namespace Tree

theorem compatible_iff_rank_of_allowed (s : SpeciesTree) {stem : Bool}
    {n : ℕ} (f : Fin (n + 2) → Tree) (i : Fin (n + 2))
    (c d : s.State stem) (hc : allowed s (.node n f) c)
    (hd : allowed s (f i) d) :
    compatible c.val d.val ↔ rankCompatible c.val.rank d.val.rank := by
  obtain ⟨x, hx⟩ := commonAncestor_witness (f i)
  exact compatible_iff_rank
    (hx c.val.path (allowed_commonAncestor s (.node n f) c hc i))
    (hx d.val.path (allowed_commonAncestor s (f i) d hd))

theorem allowed_rank_injective (s : SpeciesTree) {stem : Bool}
    (t : Tree) (c d : s.State stem)
    (hc : allowed s t c) (hd : allowed s t d) (hr : c.val.rank = d.val.rank) : c = d := by
  obtain ⟨x, hx⟩ := commonAncestor_witness t
  have hp := hx _ (allowed_commonAncestor s t c hc)
  have hq := hx _ (allowed_commonAncestor s t d hd)
  have hlen : c.val.path.length = d.val.path.length := by
    cases hce : c.val.edge <;> cases hde : d.val.edge <;>
      simp only [Cell.rank, hce, hde, Bool.false_eq_true, ite_true, ite_false] at hr <;> omega
  have hedge : c.val.edge = d.val.edge := by
    cases hce : c.val.edge <;> cases hde : d.val.edge
    all_goals
      first
      | rfl
      | exfalso
        simp only [Cell.rank, hce, hde, Bool.false_eq_true, ite_true, ite_false] at hr
        omega
  have hpath : c.val.path = d.val.path :=
    (List.prefix_of_prefix_length_le hp hq (by omega)).eq_of_length hlen
  apply Subtype.ext
  cases hcval : c.val
  cases hdval : d.val
  simp_all

theorem hard_local_iff_rank_local (s : SpeciesTree) {stem : Bool}
    (t : Tree) (a : Assignment (s.State stem) t) :
    Local (allowed s) (fun c d => compatible c.val d.val) t a ↔
    Local (allowed s) (fun c d => rankCompatible c.val.rank d.val.rank) t a := by
  induction t with
  | leaf x => rfl
  | node n f ih =>
      constructor
      · rintro ⟨hc, h⟩
        refine ⟨hc, fun i => ⟨?_, (ih i (a.2 i)).mp (h i).2⟩⟩
        exact (compatible_iff_rank_of_allowed s f i a.1 (root (f i) (a.2 i)) hc
          (local_allowed (h i).2)).mp (h i).1
      · rintro ⟨hc, h⟩
        refine ⟨hc, fun i => ⟨?_, (ih i (a.2 i)).mpr (h i).2⟩⟩
        exact (compatible_iff_rank_of_allowed s f i a.1 (root (f i) (a.2 i)) hc
          (local_allowed (h i).2)).mpr (h i).1

/-- Child daughter witnesses are unique; they introduce no multiplicity in the
count of maps. This uses an actual observed leaf of each child subtree. -/
theorem daughter_witness_unique (s : SpeciesTree) (p : Path) {n : ℕ}
    (f : Fin (n + 2) → Tree) (b c : Fin (n + 2) → Path)
    (hb : ∀ i, b i ∈ s.children p ∧ commonAncestor (b i) (f i))
    (hc : ∀ i, c i ∈ s.children p ∧ commonAncestor (c i) (f i)) : b = c := by
  funext i
  obtain ⟨x, hx⟩ := commonAncestor_witness (f i)
  have hbLen := (Finset.mem_filter.mp (hb i).1).2.2
  have hcLen := (Finset.mem_filter.mp (hc i).1).2.2
  have hpre : b i <+: c i := List.prefix_of_prefix_length_le
    (hx (b i) (hb i).2) (hx (c i) (hc i).2) (by omega)
  exact hpre.eq_of_length (by omega)

/-- The numerical arity constraint follows from the occupancy condition. -/
theorem speciation_arity_le (s : SpeciesTree) (p : Path) {n : ℕ}
    (f : Fin (n + 2) → Tree) (h : separated s p f) : n + 2 ≤ (s.children p).card := by
  classical
  obtain ⟨b, hinj, hb⟩ := h
  have hsub : Finset.univ.image b ⊆ s.children p := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hb i).1
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_image_of_injective _ hinj] using hcard

/-- The actual child image lies in its forced daughter cone. -/
theorem child_image_in_daughter (s : SpeciesTree) {stem : Bool}
    {n : ℕ} (f : Fin (n + 2) → Tree) (c : s.State stem)
    (a : (i : Fin (n + 2)) → Assignment (s.State stem) (f i))
    (h : Local (allowed s) (fun c d => compatible c.val d.val) (.node n f) (c, a))
    (he : c.val.edge = false) (b : Fin (n + 2) → Path)
    (hb : ∀ i, b i ∈ s.children c.val.path ∧ commonAncestor (b i) (f i)) :
    ∀ i, b i <+: (root (f i) (a i)).val.path := by
  intro i
  obtain ⟨x, hx⟩ := commonAncestor_witness (f i)
  have hlabel := allowed_commonAncestor s (f i) (root (f i) (a i))
    (local_allowed (h.2 i).2)
  have hstep : compatible c.val (root (f i) (a i)).val := (h.2 i).1
  have hne : c.val.path ≠ (root (f i) (a i)).val.path := by
    simpa [he] using hstep.2
  have hlen : c.val.path.length < (root (f i) (a i)).val.path.length := by
    have hle := hstep.1.length_le
    have hn : c.val.path.length ≠ (root (f i) (a i)).val.path.length :=
      fun h => hne (hstep.1.eq_of_length h)
    omega
  have hbLen := (Finset.mem_filter.mp (hb i).1).2.2
  exact List.prefix_of_prefix_length_le (hx (b i) (hb i).2)
    (hx _ hlabel) (by omega)

end Tree

end HardRecon
