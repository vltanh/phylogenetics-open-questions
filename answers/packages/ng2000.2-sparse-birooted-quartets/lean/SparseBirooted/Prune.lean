module

public import SparseBirooted.CoreDefs
public import SparseBirooted.Quantities

@[expose] public section

namespace SparseBirooted

variable {α : Type} [DecidableEq α]

/-- `lem:surgery` Pruning removes precisely the specified taxon. -/
theorem prune_mem (v : α) (T : Tree α) (a : α) :
    optMem (prune v T) a ↔ T.Mem a ∧ a ≠ v := by
  induction T with
  | leaf w =>
    by_cases h : w = v
    · subst w
      simp [prune, optMem, Tree.Mem]
    · simp [prune, h, optMem, Tree.Mem]
      exact fun e => e.symm ▸ h
  | fork l r hl hr => simp [prune, hl, hr, Tree.Mem, or_and_right]

/-- `lem:surgery` Pruning preserves clades on the remaining taxa. -/
theorem prune_clade (v : α) (T : Tree α) (a b c d : α)
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v) :
    optClade (prune v T) a b c d ↔ T.Clade a b c d := by
  induction T with
  | leaf w =>
    by_cases h : w = v
    · subst w
      simp [prune, optClade, Tree.Clade, ha]
    · simp [prune, h, optClade]
  | fork l r hl hr =>
    simp only [prune, clade_join, prune_mem, ne_eq, not_false_eq_true, ha, hb, hc, hd, and_true, hl, hr, Tree.Clade]

/-- `lem:surgery` Suppressing unary vertices after pruning preserves uniqueness. -/
theorem prune_unique (v : α) (T : Tree α) (h : T.Unique) :
    optUnique (prune v T) := by
  induction T with
  | leaf w =>
    by_cases h : w = v <;> simp [prune, h, optUnique, Tree.Unique]
  | fork l r hl hr =>
    refine unique_join _ _ (hl h.1) (hr h.2.1) ?_
    intro a ha hb
    exact h.2.2 a ((prune_mem ..).mp ha).1 ((prune_mem ..).mp hb).1

omit [DecidableEq α] in
private theorem avoid {q : Quartet α} {v : α} (h : ¬ q.Uses v) :
    q.a ≠ v ∧ q.b ≠ v ∧ q.c ≠ v ∧ q.d ≠ v := by
  simp only [Quartet.Uses, not_or] at h
  exact ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2⟩

/-- `lem:surgery` Display survives pruning a label outside the quartet. -/
theorem prune_display (v : α) (T S : Tree α) (e : prune v T = some S)
    (q : Quartet α) (h : ¬ q.Uses v) (hd : Displays T q) : Displays S q := by
  obtain ⟨a,b,c,d⟩ := avoid h
  have hm (w : α) : S.Mem w ↔ T.Mem w ∧ w ≠ v := by
    simpa [e,optMem] using prune_mem v T w
  have hab := prune_clade v T q.a q.b q.c q.d a b c d
  have hcd := prune_clade v T q.c q.d q.a q.b c d a b
  simp only [e,optClade] at hab hcd
  simpa only [Displays, hm, ne_eq, not_false_eq_true, a, b, c, d, and_true, hab, hcd] using hd

/-- `lem:surgery` Grafting adds the new taxon at its mate. -/
theorem graft_mem (m v : α) (T : Tree α) (a : α) :
    (graft m v T).Mem a ↔ T.Mem a ∨ a = v ∧ T.Mem m := by
  induction T with
  | leaf w =>
    by_cases h : w = m
    · subst w; simp [graft, Tree.Mem]
    · simp [graft, h, Ne.symm h, Tree.Mem]
  | fork l r hl hr =>
    simp only [graft, Tree.Mem, hl, hr]
    tauto

/-- `lem:surgery` Grafting a fresh label preserves uniqueness. -/
theorem graft_unique (m v : α) (T : Tree α) (h : T.Unique) (hv : ¬ T.Mem v) :
    (graft m v T).Unique := by
  induction T with
  | leaf w =>
    by_cases h : w = m
    · subst w
      have hm : m ≠ v := Ne.symm hv
      simp [graft, Tree.Unique, Tree.Mem, hm]
    · simp [graft, Tree.Unique, h]
  | fork l r hl hr =>
    have hvl : ¬l.Mem v := fun hh => hv (Or.inl hh)
    have hvr : ¬r.Mem v := fun hh => hv (Or.inr hh)
    refine ⟨hl h.1 hvl, hr h.2.1 hvr, ?_⟩
    intro a ha hb
    rcases (graft_mem ..).mp ha with hal|⟨rfl,hal⟩
    · rcases (graft_mem ..).mp hb with hbr|⟨rfl,_⟩
      · exact h.2.2 a hal hbr
      · exact hvl hal
    · rcases (graft_mem ..).mp hb with hbr|⟨_,hbr⟩
      · exact hvr hbr
      · exact h.2.2 _ hal hbr

private theorem graft_clade (m v : α) (T : Tree α) (a b c d : α)
    (hc : c ≠ v) (hd : d ≠ v) (h : T.Clade a b c d) :
    (graft m v T).Clade a b c d := by
  induction T with
  | leaf w =>
    apply root_clade
    · exact (graft_mem ..).mpr (Or.inl h.1)
    · exact (graft_mem ..).mpr (Or.inl h.2.1)
    · simpa [graft_mem, hc, Tree.Mem] using h.2.2.1
    · simpa [graft_mem, hd, Tree.Mem] using h.2.2.2
  | fork l r hl hr =>
    rcases h with ⟨a',b',c',d'⟩|h|h
    · apply root_clade
      · exact (graft_mem ..).mpr (Or.inl a')
      · exact (graft_mem ..).mpr (Or.inl b')
      · simpa [graft_mem, hc, Tree.Mem] using c'
      · simpa [graft_mem, hd, Tree.Mem] using d'
    · exact Or.inr (Or.inl (hl h))
    · exact Or.inr (Or.inr (hr h))

/-- `lem:surgery` Grafting a taxon outside a quartet preserves its display. -/
theorem graft_display (m v : α) (T : Tree α) (q : Quartet α)
    (h : ¬ q.Uses v) (hd : Displays T q) : Displays (graft m v T) q := by
  obtain ⟨a,b,c,d⟩ := avoid h
  refine ⟨(graft_mem ..).mpr (.inl hd.1), (graft_mem ..).mpr (.inl hd.2.1),
    (graft_mem ..).mpr (.inl hd.2.2.1), (graft_mem ..).mpr (.inl hd.2.2.2.1), ?_⟩
  exact hd.2.2.2.2.imp (graft_clade m v T _ _ _ _ c d) (graft_clade m v T _ _ _ _ a b)

/-- `lem:surgery` The new cherry separates its labels from any disjoint pair. -/
theorem graft_pair (m v : α) (T : Tree α) (c d : α)
    (hm : T.Mem m) (hc : m ≠ c) (hd : m ≠ d) (hvc : v ≠ c) (hvd : v ≠ d) :
    (graft m v T).Clade m v c d ∧ (graft m v T).Clade v m c d := by
  induction T with
  | leaf w =>
    change m = w at hm
    subst w
    simp [graft]
    constructor <;> apply root_clade <;>
      simp [Tree.Mem, Ne.symm hc, Ne.symm hd, Ne.symm hvc, Ne.symm hvd]
  | fork l r hl hr =>
    rcases hm with h|h
    · exact ⟨Or.inr (.inl (hl h).1), Or.inr (.inl (hl h).2)⟩
    · exact ⟨Or.inr (.inr (hr h).1), Or.inr (.inr (hr h).2)⟩

private theorem relocate (L : List α) (Q : List (Quartet α)) (m v : α)
    (hm : m ∈ L) (hv : v ∈ L) (hmv : m ≠ v) (hQ : ∀ q ∈ Q, ¬ q.Uses v)
    (h : Consistent L Q) :
    ∃ T : Tree α, T.Unique ∧ (∀ a, T.Mem a ↔ a ∈ L) ∧ (∀ q ∈ Q, Displays T q) ∧
      ∀ c d, m ≠ c → m ≠ d → v ≠ c → v ≠ d → T.Clade m v c d ∧ T.Clade v m c d := by
  obtain ⟨S,hs,hl,hd⟩ := h
  have hpm := (prune_mem v S m).mpr ⟨(hl m).mpr hm, hmv⟩
  obtain ⟨U,he⟩ : ∃ U, prune v S = some U := by
    cases ht : prune v S with
    | none => simp [ht, optMem] at hpm
    | some U => exact ⟨U,rfl⟩
  have hu : U.Unique := by simpa [he, optUnique] using prune_unique v S hs
  have hmem (a : α) : U.Mem a ↔ a ∈ L ∧ a ≠ v := by
    simpa [he, optMem, hl] using prune_mem v S a
  have hum := (hmem m).mpr ⟨hm, hmv⟩
  refine ⟨graft m v U, graft_unique _ _ _ hu (by simp [hmem]), ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a = v <;> simp [graft_mem, hmem, ha, hv, hm, hmv]
  · intro q hq
    exact graft_display m v U q (hQ q hq) (prune_display v S U he q (hQ q hq) (hd q hq))
  · intro c d
    exact graft_pair m v U c d hum

/-- `lem:surgery` A quartet with a private taxon imposes no restriction on consistency. -/
theorem private_quartet (L : List α) (Q : List (Quartet α)) (q : Quartet α)
    (hq : q.Valid) (hl : ∀ w, q.Uses w → w ∈ L) (v : α) (hv : q.Uses v)
    (hQ : ∀ t ∈ Q, ¬ t.Uses v) : Consistent L (q :: Q) ↔ Consistent L Q := by
  constructor
  · rintro ⟨T,hT,hL,hd⟩
    exact ⟨T,hT,hL,fun t ht => hd _ (List.mem_cons_of_mem _ ht)⟩
  intro hc
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hq
  have ha := hl _ (.inl rfl)
  have hb := hl _ (.inr (.inl rfl))
  have hh := hl _ (.inr (.inr (.inl rfl)))
  have hd := hl _ (.inr (.inr (.inr rfl)))
  suffices ∃ T : Tree α, T.Unique ∧ (∀ a, T.Mem a ↔ a ∈ L) ∧ (∀ t ∈ Q, Displays T t) ∧
      (T.Clade q.a q.b q.c q.d ∨ T.Clade q.c q.d q.a q.b) by
    obtain ⟨T,hT,hL,hR,hs⟩ := this
    refine ⟨T,hT,hL,fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨(hL _).mpr ha,(hL _).mpr hb,(hL _).mpr hh,(hL _).mpr hd,hs⟩
    · exact hR _ ht
  rcases hv with rfl|rfl|rfl|rfl
  · obtain ⟨T,hT,hL,hR,hc'⟩ := relocate L Q _ _ hb ha hab.symm hQ hc
    exact ⟨T,hT,hL,hR,.inl (hc' _ _ hbc hbd hac had).2⟩
  · obtain ⟨T,hT,hL,hR,hc'⟩ := relocate L Q _ _ ha hb hab hQ hc
    exact ⟨T,hT,hL,hR,.inl (hc' _ _ hac had hbc hbd).1⟩
  · obtain ⟨T,hT,hL,hR,hc'⟩ := relocate L Q _ _ hd hh hcd.symm hQ hc
    exact ⟨T,hT,hL,hR,.inr (hc' _ _ had.symm hbd.symm hac.symm hbc.symm).2⟩
  · obtain ⟨T,hT,hL,hR,hc'⟩ := relocate L Q _ _ hh hd hcd hQ hc
    exact ⟨T,hT,hL,hR,.inr (hc' _ _ hac.symm hbc.symm had.symm hbd.symm).1⟩

/-- `lem:surgery` A fresh unused label can be added or removed. -/
theorem unused_taxon (L : List α) (Q : List (Quartet α)) (v x : α)
    (hx : x ∈ L) (hv : v ∉ L) (hQ : ∀ t ∈ Q, ¬ t.Uses v) :
    Consistent (v :: L) Q ↔ Consistent L Q := by
  constructor
  · rintro ⟨T, hT, hL, hd⟩
    have hxv : x ≠ v := ne_of_mem_of_not_mem hx hv
    have hpx := (prune_mem v T x).mpr ⟨(hL _).mpr (List.mem_cons_of_mem _ hx), hxv⟩
    cases he : prune v T with
    | none => simp [he, optMem] at hpx
    | some U =>
      refine ⟨U, by simpa [he, optUnique] using prune_unique v T hT, ?_, ?_⟩
      · intro a
        by_cases ha : a = v <;> simpa [ha, he, optMem, hL, hv] using prune_mem v T a
      · exact fun t ht => prune_display v T U he t (hQ t ht) (hd t ht)
  · rintro ⟨T,hT,hL,hd⟩
    refine ⟨.fork T (.leaf v), ⟨hT, trivial, ?_⟩, ?_, ?_⟩
    · intro a ha he
      change a = v at he
      subst a
      exact hv ((hL _).mp ha)
    · intro a
      simp [Tree.Mem, hL, or_comm]
    · exact fun t ht => display_fork_left _ _ _ (hd t ht)

end SparseBirooted
