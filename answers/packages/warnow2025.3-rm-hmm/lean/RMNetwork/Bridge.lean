module
public import RMNetwork.Shape
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

structure Representation {n r : ℕ} (N : Network n r) where
  A : Arbor (Fin n) (Vertex n r)
  good : A.Sound
  live : ∀ v, A.live v
  used : ∀ x, A.used x
  tips : ∀ x, A.tip x = N.leaf x
  edge : ∀ u v, A.edge u v ↔ N.arc u v
  select : Choice r → Vertex n r → Vertex n r
  pick : ∀ s, A.Pick (select s)
  arcs : ∀ s u v, (u,v) ∈ N.switchArcs s ↔ v ≠ A.root ∧ u = select s v
  all : ∀ P, A.Pick P → ∃ s, ∀ v, v ≠ A.root → P v = select s v
  unique : ∀ s t, (∀ v, v ≠ A.root → select s v = select t v) → s = t


private def asArbor {n r : ℕ} (N : Network n r) : Arbor (Fin n) (Vertex n r) where
  live _ := True
  used _ := True
  root := N.root
  tip := N.leaf
  edge := N.arc
  rank v := (univ.filter fun u => Relation.ReflTransGen N.arc u v).card

private lemma rankStep {n r : ℕ} (N : Network n r) (h : N.Valid)
    {u v : Vertex n r} (e : N.arc u v) : (asArbor N).rank u < (asArbor N).rank v := by
  let ancestors (x : Vertex n r) := univ.filter fun a => Relation.ReflTransGen N.arc a x
  have sub : ancestors u ⊆ ancestors v := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.tail e⟩
  refine card_lt_card ((ssubset_iff_of_subset sub).mpr ?_)
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩,?_⟩
  intro bad
  exact (h.2.2.1 v).2 (Relation.TransGen.tail' (mem_filter.mp bad).2 e)

private lemma inStem {n r : ℕ} {N : Network n r} {v : Vertex n r}
    (d : N.indegree v = 1) : ∃ u, (asArbor N).Stem u v := by
  obtain ⟨⟨a,b⟩,eq⟩ := card_eq_one.mp d
  have hm : (a,b) ∈ N.arcs.filter (fun e => e.2 = v) := by simp [eq]
  have f : b = v := (mem_filter.mp hm).2
  subst b
  refine ⟨a,(mem_filter.mp hm).1,?_⟩
  intro x ex
  have hx : (x,v) ∈ N.arcs.filter (fun e => e.2 = v) := mem_filter.mpr ⟨ex,rfl⟩
  rw [eq,mem_singleton] at hx
  exact congrArg Prod.fst hx

private lemma atStem {n r : ℕ} {N : Network n r} {u v : Vertex n r}
    (a : N.arc u v) (d : N.indegree v = 1) : (asArbor N).Stem u v := by
  obtain ⟨w,hw⟩ := inStem d
  rwa [hw.2 _ a]

private lemma outFork {n r : ℕ} {N : Network n r} {v : Vertex n r}
    (d : N.outdegree v = 2) : ∃ a b, (asArbor N).Fork v a b := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,diff,eq⟩ := card_eq_two.mp d
  have hx : (x,a) ∈ N.arcs.filter (fun e => e.1 = v) := by simp [eq]
  have hy : (y,b) ∈ N.arcs.filter (fun e => e.1 = v) := by simp [eq]
  have f : x = v := (mem_filter.mp hx).2
  have g : y = v := (mem_filter.mp hy).2
  subst x y
  refine ⟨a,b,fun e => diff (by rw [e]),?_⟩
  intro u
  have edge : (asArbor N).edge v u ↔ (v,u) ∈ N.arcs.filter (fun e => e.1 = v) :=
    ⟨fun h => mem_filter.mpr ⟨h,rfl⟩,fun h => (mem_filter.mp h).1⟩
  rw [edge,eq]
  simp

private lemma inMerge {n r : ℕ} (N : Network n r) (h : N.Valid) (i : Fin r) :
    (asArbor N).Merge (N.parent i false) (N.parent i true) (N.retic i) := by
  obtain ⟨degree,_,ne,parents⟩ := h.2.2.2.2.1 i
  let edge (b : Bool) := (N.parent i b, N.retic i)
  let incoming := N.arcs.filter (fun uv => uv.2 = N.retic i)
  have contain (b : Bool) : edge b ∈ incoming := mem_filter.mpr ⟨parents b,rfl⟩
  have diff : edge false ≠ edge true := fun eq => ne (congrArg Prod.fst eq)
  have eq : {edge false, edge true} = incoming := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (contain false) (singleton_subset_iff.mpr (contain true))
    · rw [card_pair diff]
      exact degree.le
  refine ⟨ne,fun v => ?_⟩
  have a : (asArbor N).edge v (N.retic i) ↔ (v,N.retic i) ∈ incoming :=
    ⟨fun h => mem_filter.mpr ⟨h,rfl⟩,fun h => (mem_filter.mp h).1⟩
  rw [a,← eq]
  simp [edge]

private lemma noIncoming {n r : ℕ} (N : Network n r) (h : N.Valid) (v : Vertex n r) :
    ¬ N.arc v N.root := by
  intro e
  have hm : (v,N.root) ∈ N.arcs.filter (fun a => a.2 = N.root) := mem_filter.mpr ⟨e,rfl⟩
  rw [card_eq_zero.mp h.1] at hm
  exact notMem_empty _ hm

private lemma plainIn {n r : ℕ} (N : Network n r) (h : N.Valid)
    {v : Vertex n r} (hv : v ≠ N.root) (hr : ¬∃ i, N.retic i = v) :
    N.indegree v = 1 := by
  obtain ⟨_,_,_,leaves,_,other,_⟩ := h
  by_cases tip : ∃ i, N.leaf i = v
  · obtain ⟨i,rfl⟩ := tip
    exact (leaves i).1
  exact (other v hv (not_exists.mp tip) (not_exists.mp hr)).1

private lemma leafShape {n r : ℕ} (N : Network n r) (h : N.Valid)
    (x : Fin n) : (asArbor N).Leaf (N.leaf x) := by
  obtain ⟨din,dout⟩ := h.2.2.2.1 x
  refine ⟨Or.inr (inStem din),⟨x,trivial,rfl⟩,?_⟩
  intro u e
  have hm : (N.leaf x,u) ∈ N.arcs.filter (fun a => a.1 = N.leaf x) :=
    mem_filter.mpr ⟨e,rfl⟩
  rw [card_eq_zero.mp dout] at hm
  exact notMem_empty _ hm

private lemma splitShape {n r : ℕ} (N : Network n r) (h : N.Valid)
    (v : Vertex n r) (base : (asArbor N).Base v) (d : N.outdegree v = 2) :
    (asArbor N).Split v := by
  have child := h.2.2.2.2.2.2.1
  obtain ⟨w,e,dw⟩ := child v (by omega)
  obtain ⟨a,b,f⟩ := outFork d
  have s := atStem e dw
  rcases (f.2 w).mp e with rfl|rfl
  · exact ⟨base,_,_,f,s⟩
  · exact ⟨base,_,_,f.symm,s⟩

private lemma joinShape {n r : ℕ} (N : Network n r) (h : N.Valid)
    (i : Fin r) : (asArbor N).Join (N.retic i) := by
  have d := (h.2.2.2.2.1 i).2.1
  obtain ⟨c,e,dc⟩ := h.2.2.2.2.2.2.1 (N.retic i) (by omega)
  refine ⟨⟨_,_,inMerge N h i⟩,c,atStem e dc,?_⟩
  intro u hu
  obtain ⟨a,eq⟩ := card_eq_one.mp d
  have hc : (N.retic i,c) ∈ N.arcs.filter (fun a => a.1 = N.retic i) :=
    mem_filter.mpr ⟨e,rfl⟩
  have he : (N.retic i,u) ∈ N.arcs.filter (fun a => a.1 = N.retic i) :=
    mem_filter.mpr ⟨hu,rfl⟩
  rw [eq,mem_singleton] at hc he
  exact congrArg Prod.snd (he.trans hc.symm)

private lemma concreteSound {n r : ℕ} (N : Network n r) (h : N.Valid) : (asArbor N).Sound := by
  refine ⟨trivial,noIncoming N h,fun _ => ⟨trivial,trivial⟩,rankStep N h,?_,?_,?_,?_⟩
  · intro v e
    have nr : v ≠ N.root := by
      rintro rfl
      exact noIncoming N h _ e
    apply atStem e
    apply plainIn N h nr
    rintro ⟨i,rfl⟩
    exact h.2.2.2.2.2.2.2 i e
  · exact fun {x} _ => ⟨trivial,leafShape N h x⟩
  · exact fun _ _ e => N.leaf.injective e
  · intro v _
    by_cases root : v = N.root
    · subst v
      exact Or.inr (Or.inl (splitShape N h _ (Or.inl rfl) h.2.1))
    by_cases tip : ∃ i, N.leaf i = v
    · obtain ⟨i,rfl⟩ := tip
      exact Or.inl (leafShape N h i)
    by_cases ret : ∃ i, N.retic i = v
    · obtain ⟨i,rfl⟩ := ret
      exact Or.inr (Or.inr (joinShape N h i))
    obtain ⟨din,dout⟩ := h.2.2.2.2.2.1 v root (not_exists.mp tip) (not_exists.mp ret)
    exact Or.inr (Or.inl (splitShape N h v (Or.inr (inStem din)) dout))

private lemma uniqueArc {n r : ℕ} (N : Network n r) (h : N.Valid) (s : Choice r)
    (v : Vertex n r) (hv : v ≠ N.root) : ∃! u, (u,v) ∈ N.switchArcs s := by
  by_cases ret : ∃ i, N.retic i = v
  · obtain ⟨i,rfl⟩ := ret
    have parent := (h.2.2.2.2.1 i).2.2.2
    refine ⟨N.parent i (s i), mem_filter.mpr ⟨parent _,?_⟩,?_⟩
    · intro j eq
      have ij := N.retic.injective (show N.retic i = N.retic j from eq)
      subst j
      rfl
    · exact fun u hu => (mem_filter.mp hu).2 i rfl
  · obtain ⟨u,stem⟩ := inStem (plainIn N h hv ret)
    refine ⟨u,mem_filter.mpr ⟨stem.1,?_⟩,?_⟩
    · exact fun i eq => (ret ⟨i,eq.symm⟩).elim
    · exact fun _ hu => stem.2 _ (mem_filter.mp hu).1

private lemma parentInjective {n r : ℕ} (N : Network n r) (h : N.Valid)
    (i : Fin r) : Function.Injective (N.parent i) := by
  have ne := (inMerge N h i).1
  intro a b eq
  cases a <;> cases b <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

theorem representation {n r : ℕ} (N : Network n r) (h : N.Valid) :
    Nonempty (Representation N) := by
  let _ : Nonempty (Vertex n r) := ⟨N.root⟩
  have good := concreteSound N h
  choose! select picked using fun s v hv => (uniqueArc N h s v hv).exists
  have arcs (s : Choice r) (u v : Vertex n r) :
      (u,v) ∈ N.switchArcs s ↔ v ≠ N.root ∧ u = select s v := by
    constructor
    · intro e
      have ne : v ≠ N.root := good.ne_root (show N.arc u v from (mem_filter.mp e).1)
      exact ⟨ne,(uniqueArc N h s v ne).unique e (picked s v ne)⟩
    · rintro ⟨ne,rfl⟩
      exact picked s v ne
  have hv (i : Fin r) : N.retic i ≠ N.root := good.ne_root (inMerge N h i).left
  have choice (s : Choice r) (i : Fin r) : select s (N.retic i) = N.parent i (s i) :=
    (mem_filter.mp (picked s (N.retic i) (hv i))).2 i rfl
  refine ⟨⟨asArbor N,good,fun _ => trivial,fun _ => trivial,fun _ => rfl,
    fun _ _ => Iff.rfl,select,?_,arcs,?_,?_⟩⟩
  · exact fun s v _ ne => (mem_filter.mp (picked s v ne)).1
  · intro P pick
    have get (i : Fin r) : ∃ b, P (N.retic i) = N.parent i b := by
      rcases ((inMerge N h i).2 _).mp (pick _ trivial (hv i)) with e|e
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    choose s hs using get
    refine ⟨s,fun v ne => ((arcs s (P v) v).mp ?_).2⟩
    refine mem_filter.mpr ⟨pick _ trivial ne,?_⟩
    intro i eq
    change v = N.retic i at eq
    subst v
    exact hs i
  · intro s t eq
    funext i
    apply parentInjective N h i
    rw [← choice,← choice]
    exact eq _ (hv i)

end RMNetwork
