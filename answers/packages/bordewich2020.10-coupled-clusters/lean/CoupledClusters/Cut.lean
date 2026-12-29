module

public import Mathlib.Order.Prod.Lex.Basic
public import CoupledClusters.Template
public import CoupledClusters.Host

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}
variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V}

def junction (N : Graph) := insert N.root (N.vertices.filter fun v => (pre N.arcs v).card = 2)
def trunk (N : Graph) := N.arcs.filter fun e => e.2 ∉ junction N

lemma junction_size (n : net N X) : (junction N).card = rank N + 1 := by
  rw [Proof.rank_eq_indegree_two n]
  exact card_insert_of_notMem (by simp [root_pre_zero n])

lemma junction_sub (n : net N X) : junction N ⊆ N.vertices :=
  insert_subset (root_mem n) (filter_subset _ _)

lemma trunk_sub (n : net N X) (s : switching N A) : trunk N ⊆ A := by
  rintro ⟨u,v⟩ he
  obtain ⟨e,m⟩ := mem_filter.mp he
  have hw : v ∈ N.vertices := (arc_vertices n e).2
  have hr : v ≠ N.root := fun eq => m (mem_insert.mpr (Or.inl eq))
  rcases nonroot_pre_count n hw hr with h|h
  · have e' := eq_of_subset_of_card_le (pre_subset s.1 v) (by rw [h,s.2 _ hw hr])
    exact mem_pre.mp (e'.symm ▸ mem_pre.mpr e)
  exact (m (mem_insert_of_mem (mem_filter.mpr ⟨hw,h⟩))).elim

lemma extend_path {E : Finset Arc} (h : E ⊆ A) (p : reaches E u v) : reaches A u v := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (h e)

lemma head_unique (n : net N X) (h : u ∈ junction N) (j : v ∈ junction N)
    (p : reaches (trunk N) u w) (q : reaches (trunk N) v w) : u = v := by
  obtain ⟨B,s⟩ := sw_exists n
  induction p with
  | refl =>
    rcases q.cases_tail with e|⟨a,_,e⟩
    · exact e
    exact ((mem_filter.mp e).2 h).elim
  | tail _ e ih =>
    rcases q.cases_tail with rfl|⟨b,r,f⟩
    · exact ((mem_filter.mp e).2 j).elim
    have eq := prev_unique n s (trunk_sub n s f) (trunk_sub n s e)
    exact ih (eq ▸ r)

lemma head_exists (n : net N X) (hv : v ∈ N.vertices) :
    ∃ u ∈ junction N, reaches (trunk N) u v := by
  obtain ⟨d,hd⟩ := n.2.2.2.2.1
  induction v using WellFounded.induction (measure d).wf with
  | h v ih =>
    by_cases h : v ∈ junction N
    · exact ⟨v,h,.refl⟩
    have hr : v ≠ N.root := fun e => h (mem_insert.mpr (Or.inl e))
    have c := nonroot_pre_count n hv hr
    obtain ⟨w,m⟩ := card_pos.mp (show 0 < (pre N.arcs v).card by omega)
    have e := mem_pre.mp m
    obtain ⟨u,hu,p⟩ := ih w (hd (w,v) e) (arc_vertices n e).1
    exact ⟨u,hu,p.tail (mem_filter.mpr ⟨e,h⟩)⟩

lemma top_num (n : net N X) :
    ∃ num : V → ℕ, num N.root = 0 ∧ Set.InjOn num (junction N) ∧
      (junction N).image num = range (rank N + 1) ∧
      ∀ u ∈ junction N, ∀ v ∈ junction N, u ≠ v → reaches N.arcs u v → num u < num v := by
  obtain ⟨d,hd⟩ := n.2.2.2.2.1
  let val := fun v => toLex (d v, Encodable.encode v)
  let prev := fun v => (junction N).filter (fun u => val u < val v)
  let num := fun v => (prev v).card
  have mono {u v} (hu : u ∈ junction N) (h : val u < val v) : num u < num v := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 h⟩,?_⟩
    intro back
    exact (lt_irrefl (val u)) (mem_filter.mp (back (mem_filter.mpr ⟨hu,h⟩))).2
  have inj : Set.InjOn num (junction N) := by
    intro u hu v hv e
    rcases lt_trichotomy (val u) (val v) with h|h|h
    · exact (ne_of_lt (mono hu h) e).elim
    · exact Encodable.encode_injective (congrArg Prod.snd (toLex.injective h))
    exact (ne_of_lt (mono hv h) e.symm).elim
  have rangeEq : (junction N).image num = range (rank N + 1) := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_iff.mpr inj,card_range,junction_size n])
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [mem_range,← junction_size n]
    exact card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl (val v) (mem_filter.mp (h hv)).2⟩
  have strict {u v} (e : u ≠ v) (p : reaches N.arcs u v) : val u < val v := by
    obtain ⟨w,h,q⟩ := p.cases_head.resolve_left e
    exact Prod.Lex.left _ _ ((hd (u,w) h).trans_le (height_le hd q))
  refine ⟨num,?_,inj,rangeEq,fun _ hu _ _ e p => mono hu (strict e p)⟩
  obtain ⟨B,s⟩ := sw_exists n
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨m,lt⟩ := mem_filter.mp hv
  have e : N.root ≠ v := fun e => lt_irrefl _ (e ▸ lt)
  exact (not_lt_of_ge (strict e (extend_path s.1 (root_reach n s (junction_sub n m)))).le) lt

structure Sections (N : Graph) where
  entry : ℕ → V
  loc : V → ℕ
  par : ℕ → Bool → V
  valid : ∀ c ≤ rank N, entry c ∈ junction N
  index : ∀ v ∈ N.vertices, loc v ≤ rank N
  back : ∀ c ≤ rank N, loc (entry c) = c
  above : ∀ v ∈ N.vertices, reaches (trunk N) (entry (loc v)) v
  exactHead : ∀ v ∈ junction N, entry (loc v) = v
  parents : ∀ j, 0 < j → j ≤ rank N → ∀ u,
    (u,entry j) ∈ N.arcs ↔ ∃ s, u = par j s
  early : ∀ j, 0 < j → j ≤ rank N → ∀ s, loc (par j s) < j
  zero : entry 0 = N.root

lemma sections_exist (n : net N X) : Nonempty (Sections N) := by
  obtain ⟨num,root,inj,img,lt⟩ := top_num n
  have get (i) (h : i ≤ rank N) : ∃ u ∈ junction N, num u = i :=
    mem_image.mp (img.symm ▸ mem_range.mpr (Nat.lt_succ_of_le h))
  let en i := if h : i ≤ rank N then (get i h).choose else N.root
  have spec (i) (h : i ≤ rank N) : en i ∈ junction N ∧ num (en i) = i := by
    simpa only [en,h,↓reduceDIte] using (get i h).choose_spec
  have inv {v} (h : v ∈ junction N) : num v ≤ rank N ∧ en (num v) = v := by
    have le := Nat.le_of_lt_succ (mem_range.mp (show num v ∈ range (rank N + 1)
      from img ▸ mem_image_of_mem num h))
    exact ⟨le,inj (spec _ le).1 h (spec _ le).2⟩
  let head := fun v => if h : v ∈ N.vertices then (head_exists n h).choose else N.root
  have valid {v} (h : v ∈ N.vertices) : head v ∈ junction N ∧ reaches (trunk N) (head v) v := by
    simpa only [head,h,↓reduceDIte] using (head_exists n h).choose_spec
  have iden {v} (h : v ∈ junction N) : head v = v :=
    head_unique n (valid (junction_sub n h)).1 h (valid (junction_sub n h)).2 .refl
  let loc := fun v => num (head v)
  have count (j) (h : 0 < j ∧ j ≤ rank N) : (pre N.arcs (en j)).card = 2 := by
    rcases mem_insert.mp (spec j h.2).1 with e|m
    · have x := (spec j h.2).2
      rw [e,root] at x
      exact (ne_of_lt h.1 x).elim
    exact (mem_filter.mp m).2
  have pair (j) (h : 0 < j ∧ j ≤ rank N) : ∃ f : Bool → V, ∀ u,
      (u,en j) ∈ N.arcs ↔ ∃ s, u = f s := by
    obtain ⟨a,b,_,e⟩ := card_eq_two.mp (count j h)
    refine ⟨fun s => if s then b else a,fun u => ?_⟩
    simp [← mem_pre,e]
  let par := fun j => if h : 0 < j ∧ j ≤ rank N then (pair j h).choose else fun _ => N.root
  have parents : ∀ j, 0 < j → j ≤ rank N → ∀ u, (u,en j) ∈ N.arcs ↔ ∃ s, u = par j s := by
    intro j p q
    simpa only [par,p,q,true_and,↓reduceDIte] using (pair j ⟨p,q⟩).choose_spec
  refine ⟨⟨en,loc,par,fun c h => (spec _ h).1,fun _ h => (inv (valid h).1).1,
    ?_,?_,?_,parents,?_,?_⟩⟩
  · intro c h
    rw [show loc (en c) = num (head (en c)) from rfl,iden (spec _ h).1,(spec _ h).2]
  · intro v hv
    change reaches _ (en (num (head v))) _
    rw [(inv (valid hv).1).2]
    exact (valid hv).2
  · intro v hv
    change en (num (head v)) = _
    rw [iden hv,(inv hv).2]
  · intro j p q s
    have e := (parents j p q (par j s)).mpr ⟨s,rfl⟩
    obtain ⟨m,path⟩ := valid (arc_vertices n e).1
    have r := extend_path (show trunk N ⊆ N.arcs from filter_subset _ _) path
    have ne : head (par j s) ≠ en j := by
      obtain ⟨height,hh⟩ := n.2.2.2.2.1
      have le := height_le hh r
      intro eq
      rw [eq] at le
      exact (not_lt_of_ge le) (hh _ e)
    exact (lt _ m _ (spec _ q).1 ne (r.tail e)).trans_eq (spec _ q).2
  · exact inj (spec 0 (Nat.zero_le _)).1 (mem_insert_self _ _)
      ((spec 0 (Nat.zero_le _)).2.trans root.symm)

end
end CoupledClustersChallenge
