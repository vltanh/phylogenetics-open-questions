module

public import QfmExact.Trees

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

def projected (X : Side) (F : Splits) : Splits :=
  (F.image (fun C => C ∩ X)).filter (fun C => C.Nonempty ∧ C ≠ X)

theorem mem_projected {F : Splits} : A ∈ projected X F ↔
    (∃ C ∈ F, C ∩ X = A) ∧ A.Nonempty ∧ A ≠ X := by
  simp [projected]

private def Marks (X : Side) (F : Splits) (K : Side) : Prop :=
  ∃ C ∈ F, K = C ∨ K = X \ C

private theorem redundant (F : Splits) (h : B = X \ A) (ha : A ⊆ X) (ex : A ∈ F) :
    ∀ K, Marks X (insert B F) K ↔ Marks X F K := by
  intro K
  constructor
  · rintro ⟨C,hC,e⟩
    rcases mem_insert.mp hC with rfl|k
    · rw [h,Finset.sdiff_sdiff_eq_self ha] at e
      exact ⟨A,ex,e.symm⟩
    exact ⟨C,k,e⟩
  · rintro ⟨C,hc,k⟩
    exact ⟨C,mem_insert_of_mem hc,k⟩

private theorem fork_clades (L R : Rooted) :
    (L.fork R).clades = insert (L.taxa ∪ R.taxa) (L.clades ∪ R.clades) := by
  rw [← Rooted.fork_taxa]
  rfl

private theorem root_pair (l r : Rooted) (hl : l.leaves.Nodup) (hr : r.leaves.Nodup)
    (dis : Disjoint l.taxa r.taxa) :
    ∃ t : Tree, t.taxa = l.taxa ∪ r.taxa ∧
     ∀ K, K ∈ t.splits ↔ Marks (l.taxa ∪ r.taxa) (l.clades ∪ r.clades) K := by
  induction l generalizing r with
  | leaf i =>
    have hi : i ∉ r.taxa := by simpa using dis
    let t : Tree := ⟨i,r,List.nodup_cons.mpr ⟨fun e => hi (List.mem_toFinset.mpr e),hr⟩⟩
    have he : t.taxa = insert i r.taxa := t.names
    refine ⟨t,by rw [he,Rooted.leaf_taxa,singleton_union],?_⟩
    intro K
    constructor
    · intro h
      obtain ⟨C,hc,s⟩ := Tree.cases h
      exact ⟨C,mem_union_right _ hc, by simpa only [he,Rooted.leaf_taxa,singleton_union] using s⟩
    rintro ⟨C,hc,s⟩
    have hk : C ∈ t.splits := by
      rcases mem_union.mp hc with e|e
      · simp [Rooted.clades] at e
        rw [e]; exact Tree.single (by simp [he])
      · exact Tree.cladeSplit (t := t) e
    rw [Rooted.leaf_taxa,singleton_union,← he] at s
    rcases s with rfl|rfl
    · exact hk
    · exact Tree.reverse hk
  | fork l m ih _ =>
    obtain ⟨h1,h2,ds⟩ := Rooted.sep hl
    rw [Rooted.fork_taxa,disjoint_union_left] at dis
    have nd : (Rooted.fork m r).leaves.Nodup := by
      rw [Rooted.leaves,List.nodup_append]
      exact ⟨h2,hr,fun _ i _ j e => disjoint_left.mp dis.2 (List.mem_toFinset.mpr i)
        (e.symm ▸ List.mem_toFinset.mpr j)⟩
    obtain ⟨t,ht,h⟩ := ih _ h1 nd (by rw [Rooted.fork_taxa,disjoint_union_right]; exact ⟨ds,dis.1⟩)
    rw [Rooted.fork_taxa,← union_assoc] at ht h
    refine ⟨t,by rw [Rooted.fork_taxa]; exact ht,?_⟩
    intro K
    rw [h, Rooted.fork_taxa]
    have e1 : m.taxa ∪ r.taxa = (l.taxa ∪ m.taxa ∪ r.taxa) \ l.taxa := by
      ext i
      simp only [mem_sdiff,mem_union]
      have a : i ∈ l.taxa → i ∉ m.taxa := fun p => disjoint_left.mp ds p
      have b : i ∈ l.taxa → i ∉ r.taxa := fun p => disjoint_left.mp dis.1 p
      grind
    have e2 : l.taxa ∪ m.taxa = (l.taxa ∪ m.taxa ∪ r.taxa) \ r.taxa := by
      ext i
      simp only [mem_sdiff,mem_union]
      have a : i ∈ l.taxa → i ∉ r.taxa := fun p => disjoint_left.mp dis.1 p
      have b : i ∈ m.taxa → i ∉ r.taxa := fun p => disjoint_left.mp dis.2 p
      grind
    rw [fork_clades, fork_clades, union_insert, insert_union, union_assoc l.clades m.clades r.clades]
    rw [redundant _ e1 (by intro i; simp; grind) (mem_union_left _ l.present),
        redundant _ e2 subset_union_right (mem_union_right _ (mem_union_right _ r.present))]

private def trace (X : Side) (p : Rooted) : Splits :=
  (p.clades.image (fun C => C ∩ X)).filter (fun C => C.Nonempty)

private theorem mem_trace : A ∈ trace X p ↔ (∃ C ∈ p.clades, C ∩ X = A) ∧ A.Nonempty := by
  simp [trace]

private theorem trace_none (h : p.taxa ∩ X = ∅) : trace X p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨⟨C,hc,rfl⟩,i,hi⟩ := mem_trace.mp ha
  obtain ⟨h1,h2⟩ := mem_inter.mp hi
  have he := mem_inter.mpr (And.intro ((Rooted.members hc).2 h1) h2)
  rw [h] at he
  exact notMem_empty i he

private theorem prune (hd : p.leaves.Nodup) (hne : p.taxa ∩ X ≠ ∅) :
    ∃ s : Rooted, s.leaves.Nodup ∧ s.taxa = p.taxa ∩ X ∧ s.clades = trace X p := by
  induction p with
  | leaf i =>
    have hi : i ∈ X := by
      by_contra h; exact hne (by ext j; simp; grind)
    refine ⟨.leaf i,hd,?_,?_⟩
    · ext j; simp; grind
    · ext A
      have e : ({i} : Side) ∩ X = {i} := by ext j; simp; grind
      simp [Rooted.clades,trace,e]
      rintro rfl; simp
  | fork L R ih jh =>
    obtain ⟨hl,hr,dis⟩ := Rooted.sep hd
    rw [Rooted.fork_taxa,union_inter_distrib_right] at hne ⊢
    have ht : trace X (L.fork R) =
        insert ((L.taxa ∩ X) ∪ (R.taxa ∩ X)) (trace X L ∪ trace X R) := by
      ext A
      rw [mem_trace, fork_clades,mem_insert,mem_union,mem_trace,mem_trace]
      simp only [exists_mem_insert,union_inter_distrib_right,mem_union,or_and_right,exists_or]
      have ne := ne_empty_iff_nonempty.mp hne
      grind
    rw [ht]
    by_cases a : L.taxa ∩ X = ∅
    · rw [a, empty_union] at hne
      obtain ⟨s,nd,he,hc⟩ := jh hr hne
      rw [trace_none a,a,empty_union,empty_union,← he,← hc,insert_eq_of_mem s.present]
      exact ⟨s,nd,rfl,rfl⟩
    obtain ⟨s,nd,he,hc⟩ := ih hl a
    by_cases b : R.taxa ∩ X = ∅
    · rw [trace_none b,b,union_empty,union_empty,← he,← hc,insert_eq_of_mem s.present]
      exact ⟨s,nd,rfl,rfl⟩
    obtain ⟨u,nu,hu,ku⟩ := jh hr b
    refine ⟨s.fork u,?_,by rw [Rooted.fork_taxa,he,hu],by rw [fork_clades,he,hu,hc,ku]⟩
    rw [Rooted.leaves,List.nodup_append]
    refine ⟨nd,nu,?_⟩
    intro i hi j hj e
    subst j
    have a1 : i ∈ s.taxa := List.mem_toFinset.mpr hi
    have a2 : i ∈ u.taxa := List.mem_toFinset.mpr hj
    rw [he] at a1
    rw [hu] at a2
    exact disjoint_left.mp dis (mem_inter.mp a1).1 (mem_inter.mp a2).1

private theorem marks_of_tree (t : Tree) (K : Side) :
    K ∈ t.splits ↔ Marks t.taxa t.root.clades K := by
  refine ⟨Tree.cases,?_⟩
  rintro ⟨C,hc,rfl|rfl⟩
  · exact Tree.cladeSplit hc
  · exact Tree.reverse (Tree.cladeSplit hc)

private theorem projection (sub : X ⊆ t.taxa) (K : Side) :
    K ∈ projected X t.splits ↔ Marks X (trace X t.root) K ∧ K.Nonempty ∧ K ≠ X := by
  have diff (C : Side) : (t.taxa \ C) ∩ X = X \ (C ∩ X) := by
    ext i
    simp only [mem_sdiff,mem_inter]
    have h : i ∈ X → i ∈ t.taxa := fun e => sub e
    grind
  rw [mem_projected]
  constructor
  · rintro ⟨⟨C,hc,rfl⟩,ne,ne'⟩
    refine ⟨?_,ne,ne'⟩
    obtain ⟨B,hB,rfl|rfl⟩ := Tree.cases hc
    · exact ⟨_,mem_trace.mpr ⟨⟨C,hB,rfl⟩,ne⟩,.inl rfl⟩
    rw [diff] at ne' ⊢
    have h : (B ∩ X).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro e; simp [e] at ne'
    exact ⟨_,mem_trace.mpr ⟨⟨B,hB,rfl⟩,h⟩,.inr rfl⟩
  · rintro ⟨⟨C,hc,e⟩,ne,ne'⟩
    obtain ⟨⟨B,hb,rfl⟩,_⟩ := mem_trace.mp hc
    refine ⟨?_,ne,ne'⟩
    rcases e with rfl|rfl
    · exact ⟨B,Tree.cladeSplit hb,rfl⟩
    exact ⟨_,Tree.reverse (Tree.cladeSplit hb),diff B⟩

private theorem same_splits (sub : X ⊆ t.taxa) (u : Tree) (hx : u.taxa = X)
    (eq : ∀ K, K.Nonempty → K ≠ X → (K ∈ u.splits ↔ Marks X (trace X t.root) K)) :
    u.splits = projected X t.splits := by
  ext A
  rw [projection sub]
  refine ⟨fun e => ?_, fun e => (eq A e.2.1 e.2.2).mpr e.1⟩
  obtain ⟨ne,ss⟩ := Tree.bounds e
  have h : A ≠ X := fun k => ss.2 (hx.trans k.symm).subset
  exact ⟨(eq A ne h).mp e,ne,h⟩

theorem Tree.induced (sub : X ⊆ t.taxa) (size : 2 ≤ X.card) :
    ∃ u : Tree, u.taxa = X ∧ u.splits = projected X t.splits := by
  have h : X ⊆ insert t.anchor t.root.taxa := t.names ▸ sub
  have ne : t.root.taxa ∩ X ≠ ∅ := by
    intro e
    have s : X ⊆ {t.anchor} := by
      intro i hi
      rcases mem_insert.mp (h hi) with rfl|k
      · simp
      have he := mem_inter.mpr (And.intro k hi)
      rw [e] at he
      exact False.elim (notMem_empty _ he)
    have := card_le_card s
    rw [card_singleton] at this
    omega
  obtain ⟨s,nd,hs,e⟩ := prune (List.nodup_cons.mp t.distinct).2 ne
  by_cases ha : t.anchor ∈ X
  · have fr : t.anchor ∉ s.taxa := by rw [hs]; simp [t.fresh]
    let u : Tree := ⟨t.anchor,s,List.nodup_cons.mpr ⟨fun k => fr (List.mem_toFinset.mpr k),nd⟩⟩
    have hx : u.taxa = X := by
      rw [u.names]
      change insert t.anchor s.taxa = X
      rw [hs]
      ext i
      have k : i ∈ X → i ∈ insert t.anchor t.root.taxa := fun j => h j
      simp at k ⊢
      grind
    refine ⟨u,hx,same_splits sub u hx ?_⟩
    intro K _ _
    rw [marks_of_tree,hx,← e]
  have he : s.taxa = X := by
    rw [hs,inter_eq_right.mpr]
    exact fun {i} k => (mem_insert.mp (h k)).resolve_left fun e => ha (e ▸ k)
  cases s with
  | leaf i =>
    rw [← he, Rooted.leaf_taxa,card_singleton] at size
    omega
  | fork L R =>
    obtain ⟨hl,hr,dis⟩ := Rooted.sep nd
    obtain ⟨u,hu,mark⟩ := root_pair L R hl hr dis
    rw [Rooted.fork_taxa] at he
    have hx := hu.trans he
    refine ⟨u,hx,same_splits sub u hx ?_⟩
    intro K kn kx
    rw [mark,← e,fork_clades,he]
    constructor
    · rintro ⟨C,hc,hh⟩
      exact ⟨C,mem_insert_of_mem hc,hh⟩
    rintro ⟨C,hc,hh⟩
    rcases mem_insert.mp hc with rfl|k
    · simp [kn.ne_empty,kx] at hh
    exact ⟨C,k,hh⟩

end QfmExact
