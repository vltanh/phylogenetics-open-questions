module

public import HybridBudget.Lower

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {m : ℕ} {A : Fin m → Group} {J I : Finset (Fin m)} {i j l : Fin m}
    {p q s : Fin 3} {M : Network}
variable {C : Fin m → V} {B : ℕ → Fin m}

lemma no_join [Fintype V] (h : mass E = 0) (v : V) : ¬ Join E v :=
  fun j => notMem_empty _ ((card_eq_zero.mp h) ▸ mem_joins.mpr j)

lemma tree_seen {L' : ℕ → Fin M.size} (g : BinaryOn M X) (h : count M = 0)
    (lab : ∀ i v, M.taxon v = some i → L' i = v)
    (t' : t.valid X) : Displays M t ↔
    Close (Arc M) (L' t.left) (L' t.right) (L' t.out) := by
  have none := no_join ((mass_eq g).trans h)
  have id : Sel (Arc M) (Arc M) :=
    ⟨fun _ _ e => e,fun u _ e => ⟨u,e⟩,fun _ v _ p q =>
      (not_not.mp (none v) : One (Inp _ v)) p q⟩
  constructor
  · rintro ⟨A,s,a,b,c,u,l,r,o,i,j,k⟩
    have eq := equal_on_joins (switching_sel g s) id (fun _ e => (none _ e).elim)
    rw [lab _ _ l,lab _ _ r,lab _ _ o,← eq]
    exact ⟨u,i,j,k⟩
  intro p
  obtain ⟨A,s,eq⟩ := sel_switching g id
  obtain ⟨a,la⟩ := (g.2.2.1 _).mp t'.1
  obtain ⟨b,lb⟩ := (g.2.2.1 _).mp t'.2.1
  obtain ⟨c,lc⟩ := (g.2.2.1 _).mp t'.2.2.1
  rw [lab _ _ la,lab _ _ lb,lab _ _ lc,← eq] at p
  obtain ⟨u,v,w,z⟩ := p
  exact ⟨A,s,a,b,c,u,la,lb,lc,v,w,z⟩

structure Hierarchy (E : V → V → Prop) (ρ : V) (C : Fin m → V) (B : ℕ → Fin m)
    (A : Fin m → Group) (X : Finset ℕ) (T : Table) : Prop where
  groups : Modules X T A
  frame : Frame E ρ
  pick : Sel E E
  sink : ∀ i v, ¬ E (C i) v
  route : ∀ i, Path E ρ (C i)
  inj : Function.Injective C
  index : ∀ i p, B (A i p) = i
  read : ∀ t, t.valid X → B t.left ≠ B t.right →
    (Demands T t ↔ B t.left ≠ B t.out ∧ B t.right ≠ B t.out ∧
      Close E (C (B t.left)) (C (B t.right)) (C (B t.out)))

lemma macro_hierarchy (h : MacroProfile X T A M) :
    ∃ (C : Fin m → Fin M.size) (B : ℕ → Fin m), Hierarchy (Arc M) M.root C B A X T := by
  obtain ⟨modu,g,hz,uniform⟩ := h
  obtain ⟨L,d,lab⟩ := binary_labeling g
  let C (i : Fin m) := L (A i 0)
  have mem (i) : A i 0 ∈ univ.image (fun j => A j 0) :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have choose (x : ℕ) : ∃ i, x ∈ X → x ∈ groupTaxa (A i) := by
    by_cases hx : x ∈ X
    · obtain ⟨i,p,rfl⟩ := modu.cases hx
      exact ⟨i,fun _ => group_mem _ p⟩
    exact ⟨⟨0,modu.2.1⟩,fun e => (hx e).elim⟩
  choose B hb using choose
  have idx (i p) : B (A i p) = i :=
    modu.same (hb _ (modu.leaf i p)) (group_mem _ _)
  have none := no_join ((mass_eq g).trans hz)
  refine ⟨C,B,modu,d.toFrame,⟨fun _ _ e => e,fun u _ e => ⟨u,e⟩,fun _ v _ p q =>
    (not_not.mp (none v) : One (Inp _ v)) p q⟩,
    fun i _ => d.leaf (mem i),fun i => d.route (mem i),?_,idx,?_⟩
  · exact fun i j e => by_contra fun ij => modu.diff ij _ _ (d.inj (mem i) (mem j) e)
  rintro ⟨x,y,z⟩ v
  obtain ⟨i,p,rfl⟩ := modu.cases (show x ∈ X from v.1)
  obtain ⟨j,q,rfl⟩ := modu.cases (show y ∈ X from v.2.1)
  obtain ⟨l,s,rfl⟩ := modu.cases (show z ∈ X from v.2.2.1)
  simp only [idx]
  intro ij
  by_cases il : i = l
  · subst l
    exact iff_of_false
      (fun e => modu.outer ij.symm q ((modu.sn i _ e).1 ⟨group_mem _ _,group_mem _ _⟩))
      (fun a => a.1 rfl)
  by_cases jl : j = l
  · subst l
    exact iff_of_false
      (fun e => modu.outer ij p ((modu.sn j _ e).2 ⟨group_mem _ _,group_mem _ _⟩))
      (fun a => a.2.1 rfl)
  have valid : (Triplet.mk (A i 0) (A j 0) (A l 0)).valid (univ.image (fun j => A j 0)) :=
    ⟨mem _,mem _,mem _,modu.diff ij _ _,modu.diff il _ _,modu.diff jl _ _⟩
  rw [uniform i j l ij il jl p q s,tree_seen g hz lab valid]
  exact ⟨fun h => ⟨il,jl,h⟩,fun h => h.2.2⟩

lemma Hierarchy.tip (h : Hierarchy E ρ C B A X T) (i) : One (Inp E (C i)) :=
  fun _ _ a b => h.pick.one a b

lemma Hierarchy.closed (h : Hierarchy E ρ C B A X T) (z) : Closed E z := by
  intro a b e p ne
  rcases p.cases_tail with eq|⟨u,q,t⟩
  · exact (ne eq).elim
  exact (h.pick.one t e) ▸ q

lemma Hierarchy.live (h : Hierarchy E ρ C B A X T) (i : Fin m) :
    Path E (C i) (C j) ↔ i = j := by
  refine ⟨fun p => ?_,by rintro rfl;exact .refl⟩
  rcases p.cases_head with e|⟨u,d,_⟩
  · exact h.inj e
  exact (h.sink _ _ d).elim

lemma Hierarchy.group (h : Hierarchy E ρ C B A X T) {x : ℕ} (p : x ∈ X) :
    x ∈ groupTaxa (A (B x)) := by
  obtain ⟨i,q,rfl⟩ := h.groups.cases p
  rw [h.index]
  exact group_mem _ _

lemma Hierarchy.sn [Fintype V] (h : Hierarchy E ρ C B A X T) (sub : Y ⊆ X) (z) :
    SNSet (restrictTable T Y) (cluster E (C ∘ B) z Y) := by
  intro t e
  have v := e.valid (restricted T Y)
  simp only [mem_cluster,v.1,v.2.1,v.2.2.1,true_and,Function.comp_apply]
  by_cases d : B t.left = B t.right
  · rw [d]
    exact ⟨And.left,And.left⟩
  have p := ((h.read _ (v.subset sub) d).mp e.from_restrict).2.2
  constructor
  · rintro ⟨l,o⟩
    by_contra no
    exact conflict h.pick p ((h.closed z).close h.frame h.pick l o no)
  rintro ⟨r,o⟩
  by_contra no
  exact conflict h.pick p.swap ((h.closed z).close h.frame h.pick r o no)

lemma Hierarchy.sisters (h : Hierarchy E ρ C B A X T) (v : t.valid X)
    (d : B t.left = B t.right) (e : B t.left ≠ B t.out) : Demands T t := by
  have l := h.group v.1
  have r := h.group v.2.1
  rw [← d] at r
  have no : t.out ∉ groupTaxa (A (B t.left)) :=
    fun m => e (h.groups.same m (h.group v.2.2.1))
  rcases h.groups.1.2 t v with p|p|p
  · exact p
  · exact (no ((h.groups.sn _ _ p).1 ⟨l,r⟩)).elim
  exact (no ((h.groups.sn _ _ p).1 ⟨r,l⟩)).elim

lemma Hierarchy.dominates [Fintype V] {x : ℕ}
    (h : Hierarchy E ρ C B A X T) (sub : Y ⊆ X) (label : x ∈ cluster E (C ∘ B) z Y) :
    Dominates (restrictTable T Y) (cluster E (C ∘ B) z Y) x := by
  let D := cluster E (C ∘ B) z Y
  let f := retract D x
  refine ⟨label,?_⟩
  intro t e cases
  have v := e.valid (restricted T Y)
  have no : ¬ (t.left ∈ D ∧ t.right ∈ D) := by
    rintro ⟨l,r⟩
    rcases cases with p|p|p
    · exact p.2.1 r
    · exact p.1 l
    exact p.1 l
  have valid := ((h.sn sub z).distinct label e v no).subset
    (reduced_sub (fun _ w => (mem_cluster.mp w).1) label)
  apply (demand_restrict valid).mpr
  have inside : Path E z (C (B x)) := (mem_cluster.mp label).2
  have marked (i) (q : i ∈ Y) : Path E z (C (B i)) ↔ i ∈ D :=
    ⟨fun a => mem_cluster.mpr ⟨q,a⟩,fun a => (mem_cluster.mp a).2⟩
  have move (i) : C (B i) = C (B (f i)) ∨ Path E z (C (B i)) ∧ Path E z (C (B (f i))) := by
    unfold f retract
    split
    next q => exact .inr ⟨(mem_cluster.mp q).2,inside⟩
    exact .inl rfl
  by_cases eq : B t.left = B t.right
  · have same : t.left ∈ D ↔ t.right ∈ D := by
      rw [← marked _ v.1,← marked _ v.2.1,eq]
    have l : t.left ∉ D := fun y => no ⟨y,same.mp y⟩
    have r : t.right ∉ D := mt same.mpr l
    have o : t.out ∈ D := by
      rcases cases with p|p|p
      · exact (l p.1).elim
      · exact (r p.2.1).elim
      exact p.2.2
    apply h.sisters (valid.subset sub)
    · change B (f t.left) = B (f t.right)
      simp [f,retract,l,r,eq]
    change B (f t.left) ≠ B (f t.out)
    simp only [f,retract,l,o,ite_false,ite_true]
    exact fun q => l ((marked _ v.1).mp (q.symm ▸ inside))
  obtain ⟨lo,ro,p⟩ := (h.read _ (v.subset sub) eq).mp e.from_restrict
  have distinct (a b) (ha : a ∈ Y) (hb : b ∈ Y)
      (ne : B a ≠ B b) (diff : ¬ (a ∈ D ∧ b ∈ D)) : B (f a) ≠ B (f b) := by
    unfold f retract
    split <;> split
    next l r => exact (diff ⟨l,r⟩).elim
    next _ r => exact fun q => r ((marked _ hb).mp (q ▸ inside))
    next l _ => exact fun q => l ((marked _ ha).mp (q.symm ▸ inside))
    exact ne
  apply (h.read _ (valid.subset sub) (distinct _ _ v.1 v.2.1 eq no)).mpr
  have sn := h.sn sub z _ e
  refine ⟨distinct _ _ v.1 v.2.2.1 lo (fun m => no ⟨m.1,sn.1 m⟩),
    distinct _ _ v.2.1 v.2.2.1 ro (fun m => no ⟨sn.2 m,m.1⟩),?_⟩
  exact (h.closed z).transfer_outside h.frame h.pick h.pick (fun _ _ _ => Iff.rfl)
    (fun q => no ⟨(marked _ v.1).mp q.1,(marked _ v.2.1).mp q.2⟩) p (move _) (move _) (move _)

end HybridBudget
