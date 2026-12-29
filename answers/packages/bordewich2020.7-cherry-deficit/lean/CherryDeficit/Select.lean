module
public import CherryDeficit.Labels
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

def live (f : ℕ → Edge) (u : ℕ) (p : Edge) := decide (f p.1 = (u,p.2))

def retained (D : Diagram) (f : ℕ → Edge) (u : ℕ) :=
  (((D.slots u).zipIdx.filter (live f u)).map Prod.fst)

def properChoice (D : Diagram) (root : ℕ) (f : ℕ → Edge) :=
  ∀ v ∈ D.order, v ≠ root → (D.slots (f v).1)[(f v).2]? = some v ∧ (f v).1 ∈ D.order

variable {t : Tree} {o : List ℕ} {D : Diagram} {X : Finset ℕ}

theorem chosen_slot {a b : List Edge} (h : a <+ b) (n : b.Nodup)
    (p : Edge → Bool) (test : ∀ x ∈ b, p x ↔ x ∈ a) : b.filter p = a := by
  have eq : a.filter p = a := filter_eq_self.mpr fun x m => (test x (h.subset m)).mpr m
  have sub := h.filter p
  rw [eq] at sub
  have y : (b.filter p).length ≤ a.length := (n.filter p).length_le_of_subset (by
    intro x m
    obtain ⟨m,l⟩ := mem_filter.mp m
    exact (test _ m).mp l)
  exact (sub.eq_of_length (le_antisymm sub.length_le y)).symm

theorem slot_index {x i : ℕ} {l : List ℕ} (h : (x,i) ∈ l.zipIdx) : l[i]? = some x := by
  obtain ⟨_,hi,e⟩ := mem_zipIdx h
  simp only [zero_add,Nat.sub_zero] at hi e
  exact (getElem?_eq_getElem hi).trans (congrArg some e.symm)

theorem order_labels (h : Valid X D) (ht : On X t) : labels t ⊆ D.order := by
  intro v m; apply (valid_mem h).mpr;rw [←ht.2];exact mem_toFinset.mpr m

theorem select_rows (h : Valid X D) (ht : On X t) (m : Matches D t) :
    ∃ f, properChoice D (anchor D.order t) f ∧ ∀ u ∈ D.order, retained D f u = row D.order t u := by
  classical
  have lab := order_labels h ht
  have lift (u) (hu : u ∈ D.order) : ∃ s, s <+ (D.slots u).zipIdx ∧ row D.order t u = s.map Prod.fst := by
    apply sublist_map_iff.mp
    rw [zipIdx_map_fst]
    exact m u hu
  choose! s sub val using lift
  have atV (v) (hv : v ∈ D.order) (hn : v ≠ anchor D.order t) :
      ∃ q : Edge, q.1 ∈ D.order ∧ (v,q.2) ∈ s q.1 := by
    have vt : v ∈ labels t := by
      rw [←mem_toFinset,ht.2]; exact (valid_mem h).mp hv
    obtain ⟨u,a⟩ := incoming _ _ lab vt hn
    have hu := lab (row_mem a).1
    rw [val u hu] at a
    obtain ⟨⟨w,j⟩,p,rfl⟩ := mem_map.mp a
    exact ⟨(u,j),hu,p⟩
  choose! f donor pick using atV
  refine ⟨f,fun v hv hn => ⟨slot_index ((sub _ (donor v hv hn)).subset (pick v hv hn)),
    donor v hv hn⟩,?_⟩
  intro u hu
  have nz : (D.slots u).zipIdx.Nodup :=
    Nodup.of_map Prod.snd (by rw [zipIdx_map_snd];exact nodup_range' ..)
  have exactPick (q) (mq : q ∈ (D.slots u).zipIdx) : live f u q ↔ q ∈ s u := by
    rcases q with ⟨v,i⟩
    have h1 : v ∈ D.slots u := by
      rw [← zipIdx_map_fst 0 (D.slots u)]
      exact mem_map.mpr ⟨_,mq,rfl⟩
    have ⟨mv,lt⟩ := h.2.2.1 u ((valid_mem h).mp hu) v h1
    have hv := (valid_mem h).mpr mv
    have hn : v ≠ anchor D.order t := by
      have ut : u ∈ labels t := by rw [←mem_toFinset,ht.2];exact (valid_mem h).mp hu
      rintro rfl;exact lt.not_ge (min_leaf _ _ ut)
    have got := pick v hv hn
    simp only [live,decide_eq_true_eq]
    constructor
    · intro e;rw [e] at got;exact got
    intro y
    have a : v ∈ row D.order t u := by rw [val u hu];exact mem_map.mpr ⟨_,y,rfl⟩
    have b : v ∈ row D.order t (f v).1 := by
      rw [val _ (donor v hv hn)];exact mem_map.mpr ⟨_,got,rfl⟩
    have d := target_unique lab ht.1 b a
    rw [d] at got
    have nd := row_nodup lab ht.1 u
    rw [val u hu] at nd
    exact Prod.ext d (Prod.mk.inj (map_unique nd got y rfl)).2
  rw [retained,chosen_slot (sub u hu) nz _ exactPick,val u hu]

end CherryDeficit
