module
public import TransferRatio.Merge
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s l r : Tree} {f : ℕ → Block}

structure Within (s t : Tree) : Prop where
  ok : s.leaves.Nodup
  inc : s.clusters ⊆ t.clusters
  sub : ∀ v ∈ t.clusters, v ⊆ s.labels → v ∈ s.clusters

theorem Within.here (h : Within s t) : s.labels ∈ t.clusters := h.inc (at_root _)

theorem Within.child (h : Within (.fork l r) t) : Within l t := by
  obtain ⟨a,_,d⟩ := split_tree h.ok
  refine ⟨a,fun _ i => h.inc (mem_insert_of_mem (mem_union.mpr (.inl i))),?_⟩
  intro v i j
  have e : v ⊆ (Tree.fork l r).labels := by rw [fork_labels];exact j.trans subset_union_left
  have k := h.sub v i e
  rw [Tree.clusters,mem_insert,mem_union] at k
  rcases k with k|k|k
  · obtain ⟨x,y⟩ := r.nonempty
    exact (disjoint_left.mp d (j (k.symm ▸ mem_union_right _ y)) y).elim
  · exact k
  obtain ⟨x,y⟩ := occupied k
  exact (disjoint_left.mp d (j y) (below k y)).elim

theorem Within.flip (h : Within (.fork l r) t) : Within (.fork r l) t := by
  obtain ⟨a,b,d⟩ := split_tree h.ok
  refine ⟨join_tree b a d.symm,by rw [fork_comm];exact h.inc,?_⟩
  intro v i j
  rw [fork_comm]
  exact h.sub _ i (by rw [fork_labels,union_comm,← fork_labels];exact j)

def OpenAt (v b : Block) := (v ∩ b).Nonempty ∧ ¬b ⊆ v

theorem crosses_child (h : t.leaves.Nodup) (z : Within (.fork l r) t)
    (k : OpenAt l.labels b) : InSpan t b (l.labels ∪ r.labels) := by
  have i := z.here
  rw [fork_labels] at i
  obtain ⟨x,a⟩ := k.1
  obtain ⟨y,p⟩ := mem_inter.mp a
  have g := mem_union_left r.labels y
  refine ⟨i,⟨x,mem_inter.mpr ⟨g,p⟩⟩,?_⟩
  intro w j m
  rcases nested h i j with s|s|s
  · exact s
  · have e := z.sub _ j (by rw [fork_labels];exact s)
    rw [Tree.clusters,mem_insert,mem_union] at e
    rcases e with e|e|e
    · exact e.symm.subset
    · exact (k.2 (m.trans (below e))).elim
    exact (disjoint_left.mp (split_tree z.ok).2.2 y (below e (m p))).elim
  exact (disjoint_left.mp s g (m p)).elim

theorem open_left (h : Within (.fork l r) t) (i : InSpan t b (l.labels ∪ r.labels))
    (g : (l.labels ∩ b).Nonempty) : OpenAt l.labels b := by
  obtain ⟨x,j⟩ := r.nonempty
  exact ⟨g,fun k => disjoint_left.mp (split_tree h.ok).2.2
    (i.2.2 _ h.child.here k (mem_union_right _ j)) j⟩

theorem parent_span (h : t.leaves.Nodup) (z : Within (.fork l r) t) :
    InSpan t b (l.labels ∪ r.labels) ↔ OpenAt l.labels b ∨ OpenAt r.labels b := by
  constructor
  · intro i
    obtain ⟨x,j⟩ := i.2.1
    obtain ⟨k,w⟩ := mem_inter.mp j
    rcases mem_union.mp k with k|k
    · exact .inl (open_left z i ⟨_,mem_inter.mpr ⟨k,w⟩⟩)
    rw [union_comm] at i
    exact .inr (open_left z.flip i ⟨_,mem_inter.mpr ⟨k,w⟩⟩)
  rintro (x|x)
  · exact crosses_child h z x
  rw [union_comm]
  exact crosses_child h z.flip x

def Reports (p : Forest) (v : Block) (Q : Block → Prop) (s : Signal) :=
  ∀ b i, s = some (b,i) ↔ b ∈ p ∧ Q b ∧ i = (v ∩ b).card

theorem count_test (v b : Block) :
    (v ∩ b).card < b.card ↔ ¬b ⊆ v := by
  constructor
  · intro i k
    rw [inter_eq_right.mpr k] at i
    omega
  intro e
  exact card_lt_card ⟨inter_subset_right,fun i => e (i.trans inter_subset_left)⟩

theorem passed (h : t.leaves.Nodup) (i : v ∈ t.clusters)
    {w : Signal} (z : Reports p v (fun b => InSpan t b v) w) :
    Reports p v (OpenAt v) (passUp w) := by
  intro b n
  have g : passUp w = some (b,n) ↔ w = some (b,n) ∧ n < b.card := by
    cases w with
    | none => simp [passUp]
    | some y =>
      obtain ⟨a,k⟩ := y
      simp only [passUp]
      split <;> simp_all <;> grind
  rw [g,z]
  constructor
  · rintro ⟨⟨j,k,rfl⟩,l⟩
    exact ⟨j,⟨k.2.1,(count_test _ _).mp l⟩,rfl⟩
  rintro ⟨j,⟨y,m⟩,rfl⟩
  exact ⟨⟨j,(span_or_cover h i y).resolve_right m,rfl⟩,(count_test _ _).mpr m⟩

end TransferRatio
