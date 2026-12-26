module
public import TransferRatio.Family
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem clear_iff : (∀ c ∈ p.erase b, Clear t b c) ↔ Visible t p b :=
  ⟨fun h c j e => h c (mem_erase.mpr ⟨e,j⟩),
    fun h c j => h c (mem_erase.mp j).2 (mem_erase.mp j).1⟩

theorem attach_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (b : Block) (hb : b ∈ p) :
    IsAF (t.mark n) (u.mark n) (attach p b n) ↔ Visible t p b ∧ Visible u p b := by
  have y : (insert b (p.erase b)).biUnion id = t.labels := by rw [insert_erase hb,hp.2.1]
  rw [attach,family ht hu (hp.ok hb) (notMem_erase _ _) y,insert_erase hb,clear_iff,clear_iff]
  exact and_iff_right hp

theorem attach_card (f : n ∉ t.labels) (h : IsAF t u p) (i : b ∈ p) :
    (attach p b n).card = p.card := by
  have k : insert n b ∉ p.erase b := fun j =>
    f (h.sub (mem_erase.mp j).2 (mem_insert_self _ _))
  rw [attach,card_insert_of_notMem k,card_erase_add_one i]

theorem free_pair (f : n ∉ t.labels) (h : b ⊆ t.labels) :
    Apart (t.mark n) {n} b := by
  intro v i j
  have e := (span_one (show n ∈ (t.mark n).labels by simp)).mp i
  have m := (span_old f h).mp j
  exact f (below m.1 (e.symm ▸ mem_singleton_self _))

theorem singleton_restriction (h : x ∈ t.labels) :
    t.restriction {x} = {{x}} := by
  ext v
  rw [mem_singleton]
  constructor
  · intro j
    have s := restricted_sub j
    obtain ⟨a,i⟩ := ne_empty_iff_nonempty.mp (restriction_mem.mp j).1
    have y := mem_singleton.mp (s i)
    exact Subset.antisymm s (singleton_subset_iff.mpr (y ▸ i))
  rintro rfl
  exact restriction_mem.mpr ⟨by simp,_,at_leaf h,inter_self _⟩

theorem free_iff (f : n ∉ t.labels) (s : t.labels = u.labels)
    (k : p.biUnion id = t.labels) :
    IsAF (t.mark n) (u.mark n) (insert {n} p) ↔ IsAF t u p := by
  have j (c) (l : c ∈ p) : c ⊆ t.labels := by
    rw [← k]
    exact fun _ v => mem_biUnion.mpr ⟨_,l,v⟩
  have m : ({n} : Block) ∉ p := fun i => f (j _ i (mem_singleton_self _))
  have a : (t.mark n).labels = (u.mark n).labels := by simp [s]
  have e : (insert {n} p).biUnion id = (t.mark n).labels := by
    rw [biUnion_insert,k,mark_labels,id_eq,singleton_union]
  change (_ ∧ _ ∧ Good _ _ _) ↔ (_ ∧ _ ∧ Good _ _ _)
  rw [good_insert m,old_good f s j]
  constructor
  · exact fun h => ⟨s,k,h.2.2.1⟩
  intro h
  refine ⟨a,e,h.2.2,⟨by simp,?_⟩,fun c l =>
    ⟨disjoint_singleton_left.mpr (fun i => f (j _ l i)),free_pair f (j _ l),
      free_pair (s ▸ f) (s ▸ j _ l)⟩⟩
  rw [singleton_restriction (show n ∈ (t.mark n).labels by simp),
    singleton_restriction (show n ∈ (u.mark n).labels by simp)]

theorem free_card (f : n ∉ t.labels) (h : IsAF t u p) :
    (insert ({n} : Block) p).card = p.card + 1 :=
  card_insert_of_notMem (fun j => f (h.sub j (mem_singleton_self _)))

theorem marked_cases (h : t.onTaxa n) (g : u.onTaxa n)
    (a : IsAF (t.mark n) (u.mark n) q) :
    ∃ p, IsAF t u p ∧ (q = insert {n} p ∨
      ∃ b ∈ p, Visible t p b ∧ Visible u p b ∧ q = attach p b n) := by
  have o : n ∈ q.biUnion id := by rw [a.2.1];simp
  obtain ⟨d,i,j⟩ := mem_biUnion.mp o
  change n ∈ d at j
  let r := q.erase d
  let B := d.erase n
  have u1 : q = insert (insert n B) r := by unfold r B;rw [insert_erase j,insert_erase i]
  have y (c) (l : c ∈ r) : n ∉ c := by
    obtain ⟨z,m⟩ := mem_erase.mp l
    exact disjoint_left.mp (a.2.2.2 d i c m (Ne.symm z)).1 j
  have s : B ∪ r.biUnion id = t.labels := by
    have z : n ∉ B ∪ r.biUnion id := by
      intro x
      rcases mem_union.mp x with x|x
      · exact (mem_erase.mp x).1 rfl
      obtain ⟨c,l,m⟩ := mem_biUnion.mp x
      exact y c l m
    have e := a.2.1
    rw [u1,biUnion_insert,id_eq,insert_union,mark_labels] at e
    have k := congrArg (fun v : Block => v.erase n) e
    simpa [erase_insert z,erase_insert h.fresh] using k
  rw [u1] at a ⊢
  by_cases b : B = ∅
  · rw [b,empty_union] at s
    rw [b] at a ⊢
    exact ⟨r,(free_iff h.fresh (h.2.trans g.2.symm) s).mp a,.inl rfl⟩
  have m : B ∉ r := by
    intro l
    obtain ⟨x,v⟩ := ne_empty_iff_nonempty.mp b
    obtain ⟨z,k⟩ := mem_erase.mp l
    have w : IsAF (t.mark n) (u.mark n) q := u1.symm ▸ a
    exact disjoint_left.mp (w.2.2.2 d i B k (Ne.symm z)).1 (mem_erase.mp v).2 v
  have c : (insert B r).biUnion id = t.labels := by rw [biUnion_insert,id_eq,s]
  obtain ⟨p,l,w⟩ := (family h g (ne_empty_iff_nonempty.mp b) m c).mp a
  have j' : insert (insert n B) r = attach (insert B r) B n := by simp [attach,erase_insert m]
  refine ⟨_,p,.inr ⟨B,mem_insert_self _ _,?_,?_,j'⟩⟩
  · rw [← clear_iff,erase_insert m];exact l
  rw [← clear_iff,erase_insert m];exact w

end TransferRatio
