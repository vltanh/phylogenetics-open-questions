module

public import GalledMinors.CycleWidth
public import GalledMinors.Attachment
public import GalledMinors.Counts

@[expose] public section
namespace GalledMinors

noncomputable section

theorem moral_contains {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (x y : V) (hxy : Undirected A x y) : Moral A x y := by
  refine ⟨?_,Or.inl hxy⟩
  intro he
  subst y
  exact h.acyclic x (.single (Or.elim hxy id id))

theorem marriage_cases {V : Type} (A : V → V → Prop) (hc : ClosedCuts A)
    (r p q : V) (hr : Hybrid A r) (hpar : ∀ v, A v r ↔ v = p ∨ v = q)
    (H : Finset V) [DecidableEq V] (x y : V)
    (h : married A (insert r H) x y) :
    (x ∈ tripod p q r ∧ y ∈ tripod p q r) ∨
      (married A H x y ∧ (Down A r x ↔ Down A r y)) := by
  have hin (u : V) (ha : A u r) : u ∈ tripod p q r := by
    rcases (hpar u).mp ha with rfl|rfl <;> simp [tripod_mem]
  have hh : r ∈ tripod p q r := by simp [tripod_mem]
  rcases h with (h'|h')|⟨hne,v,hv,hx,hy⟩
  · by_cases he : y = r
    · subst y
      exact Or.inl ⟨hin x h',hh⟩
    · exact Or.inr ⟨Or.inl (Or.inl h'),hc r hr x y h' he⟩
  · by_cases he : x = r
    · subst x
      exact Or.inl ⟨hh,hin y h'⟩
    · exact Or.inr ⟨Or.inl (Or.inr h'),(hc r hr y x h' he).symm⟩
  · by_cases he : v = r
    · subst v
      exact Or.inl ⟨hin x hx,hin y hy⟩
    · have hv' := (Finset.mem_insert.mp hv).resolve_left he
      exact Or.inr ⟨Or.inr ⟨hne,v,hv',hx,hy⟩,
        (hc r hr x v hx he).trans (hc r hr y v hy he).symm⟩

theorem step_width {V : Type} [DecidableEq V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) (H : Finset V) (r : V)
    (k : ℕ) (hw : Width (married A H) k) : Width (married A (insert r H)) k := by
  by_cases hr : Hybrid A r
  · have hw' := width_mono (Undirected A) _ (fun _ _ h' => Or.inl h') k hw
    have hk := hybrid_width A o h r hr k hw'
    obtain ⟨p,q,hpq,hpar⟩ := hr
    have hp : A p r := (hpar p).mpr (Or.inl rfl)
    have hq : A q r := (hpar q).mpr (Or.inr rfl)
    exact add_marriage _ _ (Down A r) p q r .refl (outside_parent A o h r p hp)
      (outside_parent A o h r q hq) k hk hw (Or.inl (Or.inl hp)) (Or.inl (Or.inl hq))
      (marriage_cases A hc r p q ⟨p,q,hpq,hpar⟩ hpar H)
  · refine width_mono _ _ ?_ k hw
    rintro x y (h'|⟨hne,v,hv,hx,hy⟩)
    · exact Or.inl h'
    rcases Finset.mem_insert.mp hv with rfl|h'
    · exact False.elim (hr (h.binary_parents x y _ hx hy hne))
    · exact Or.inr ⟨hne,v,h',hx,hy⟩

theorem partial_width {V : Type} (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) (H : Finset V)
    (k : ℕ) : Width (married A H) k ↔ Width (Undirected A) k := by
  classical
  refine ⟨width_mono _ _ (fun _ _ h' => Or.inl h') k,?_⟩
  intro hw
  induction H using Finset.induction_on with
  | empty =>
    refine width_mono _ _ ?_ k hw
    simp only [married,Finset.notMem_empty,false_and,exists_false,and_false,or_false]
    exact fun _ _ h' => h'
  | @insert r H _ ih => exact step_width _ _ h hc H r k ih

theorem moral_width {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A)
    (k : ℕ) : Width (Moral A) k ↔ Width (Undirected A) k := by
  refine ⟨width_mono _ _ (moral_contains A o h) k,?_⟩
  intro hw
  refine width_mono _ _ ?_ k ((partial_width A o h hc Finset.univ k).mpr hw)
  rintro x y ⟨hne,h'|⟨v,hx,hy⟩⟩
  · exact Or.inl h'
  · exact Or.inr ⟨hne,v,Finset.mem_univ _,hx,hy⟩

theorem exact_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hc : ClosedCuts A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  unfold treewidth
  congr 1
  exact Set.ext (fun k => moral_width A o h hc k)

theorem blob_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hg : BlobGalled A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  exact exact_treewidth A o h ((blob_criterion A o h).mp hg)

theorem galled_treewidth {V : Type} [Fintype V] (A : V → V → Prop)
    (o : V) (h : Bicombining A o) (hg : Galled A) :
    treewidth (Moral A) = treewidth (Undirected A) := by
  exact exact_treewidth A o h (galled_cuts A o h hg)

theorem witness_width (n : ℕ) (hn : 0 < n) :
    BlobGalled (@Arc n) ∧
    treewidth (Moral (@Arc n)) = treewidth (Undirected (@Arc n)) ∧
    n - 1 ≤ treewidth (Moral (@Arc n)) ∧ n - 1 ≤ treewidth (Undirected (@Arc n)) := by
  obtain ⟨hb,_,_,_,hg,_,⟨C⟩,⟨D⟩⟩ := arbitrary_clique_minors n hn
  have hc := binary_bicombining _ _ hb
  exact ⟨(blob_criterion _ _ hc).mpr (galled_cuts _ _ hc hg),
    galled_treewidth _ _ hc hg,treewidth_minor _ n D,treewidth_minor _ n C⟩

theorem unbounded (k : ℕ) :
    let n := k+2
    BinaryNetwork (@Arc n) (root n (Nat.succ_pos (k+1))) ∧
    TreeChild (@Arc n) ∧ ContemporaneousTemporal (@Arc n) ∧
    Galled (@Arc n) ∧ BlobGalled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    (∀ r s, Hybrid (@Arc n) r → Hybrid (@Arc n) s → ¬ Relation.TransGen Arc r s) ∧
    treewidth (Moral (@Arc n)) = treewidth (Undirected (@Arc n)) ∧
    k < treewidth (Moral (@Arc n)) := by
  intro n
  have hn : 0 < n := by omega
  obtain ⟨hb,ht,_,hc,hg,hl,_⟩ := arbitrary_clique_minors n hn
  obtain ⟨hg',he,hk,_⟩ := witness_width n hn
  exact ⟨hb,ht,hc,hg,hg',hl,no_hybrid_ancestor,he,by omega⟩

end

end GalledMinors
