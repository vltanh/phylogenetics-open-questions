module

public import HybridBudget.Hierarchy
public import HybridBudget.Universal

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {m : ℕ} {A : Fin m → Group} {J I : Finset (Fin m)} {i j l : Fin m}
    {p q s : Fin 3} {M : Network}
variable {C : Fin m → V} {B : ℕ → Fin m}

structure Stage (A : Fin m → Group) (B : ℕ → Fin m)
    (X Y : Finset ℕ) (I : Finset (Fin m)) : Prop where
  sub : Y ⊆ X
  part : ∀ ⦃i⦄, i ∈ I → groupTaxa (A i) ⊆ Y
  rest : ∀ ⦃x⦄, x ∈ Y → B x ∉ I → x = A (B x) 0

lemma Hierarchy.stage (h : Hierarchy E ρ C B A X T) : Stage A B X X univ :=
  ⟨Subset.rfl,fun i _ => h.groups.part i,fun _ _ e => (e (mem_univ _)).elim⟩

lemma Stage.leaf (g : Stage A B X Y I) (hi : i ∈ I) (p : Fin 3) : A i p ∈ Y :=
  g.part hi (group_mem _ _)

lemma Stage.index_unique {x y : ℕ} (g : Stage A B X Y I)
    (px : x ∈ Y) (py : y ∈ Y) (eq : B x = B y) (ne : x ≠ y) : B x ∈ I := by
  by_contra no
  have q := g.rest py (eq ▸ no)
  rw [← eq] at q
  exact ne ((g.rest px no).trans q.symm)

lemma Stage.cut (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y I)
    (inside : ∀ i, i ∈ J ↔ i ∈ I ∧ Path E z (C i)) :
    Stage A B X (cluster E (C ∘ B) z Y) J := by
  refine ⟨fun _ a => g.sub (mem_cluster.mp a).1,?_,?_⟩
  · intro i hi x hx
    obtain ⟨p,rfl⟩ := group_cases hx
    obtain ⟨t,d⟩ := (inside _).mp hi
    exact mem_cluster.mpr ⟨g.leaf t p,by simpa [h.index] using d⟩
  intro x hx n
  obtain ⟨px,q⟩ := mem_cluster.mp hx
  exact g.rest px (fun a => n ((inside _).mpr ⟨a,q⟩))

lemma Stage.reduce (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y I) (hi : i ∈ I)
    (p : Path E z (C i)) (outside : ∀ j, j ∈ J ↔ j ∈ I ∧ ¬ Path E z (C j)) :
    Stage A B X (reduced Y (cluster E (C ∘ B) z Y) (A i 0)) J := by
  have v : A i 0 ∈ cluster E (C ∘ B) z Y :=
    mem_cluster.mpr ⟨g.leaf hi _,by simpa [h.index] using p⟩
  refine ⟨Subset.trans (reduced_sub (fun _ a => (mem_cluster.mp a).1) v) g.sub,?_,?_⟩
  · intro j hj x hx
    obtain ⟨s,rfl⟩ := group_cases hx
    obtain ⟨t,n⟩ := (outside _).mp hj
    apply reduced_outer (g.leaf t _)
    simp [h.index,n]
  intro x hx n
  rcases mem_reduced.mp hx with rfl|q
  · rw [h.index]
  exact g.rest q.1 (fun t => n ((outside _).mpr ⟨t,
    fun a => q.2 (mem_cluster.mpr ⟨q.1,a⟩)⟩))

lemma Stage.empty [Fintype V] (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y ∅)
    (hn : Y.Nonempty) : Feasible Y (restrictTable T Y) 0 0 := by
  have l : Real E ρ (C ∘ B) Y := by
    refine ⟨h.frame,fun _ _ => h.route _,fun _ _ _ => h.sink _ _,
      fun _ _ => h.tip _,?_⟩
    intro x y px py eq
    have d := h.inj (show C (B x) = C (B y) from eq)
    exact by_contra (fun ne => notMem_empty _ (g.index_unique px py d ne))
  have zero : mass E ≤ 0 := by
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    exact fun _ a => mem_joins.mp a (fun _ _ p q => h.pick.one p q)
  refine realize l hn (restricted _ _) ?_ (cap_of_mass zero) zero
  intro t e
  obtain ⟨u,v⟩ := mem_restrict.mp e
  have d : B t.left ≠ B t.right :=
    fun eq => notMem_empty _ (g.index_unique v.1 v.2.1 eq v.2.2.2.1)
  exact ⟨_,h.pick,((h.read _ (v.subset g.sub) d).mp (.inl u)).2.2⟩

lemma Stage.single_cluster (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y I) (hi : i ∈ I) :
    cluster E (C ∘ B) (C i) Y = groupTaxa (A i) := by
  ext x
  rw [mem_cluster,Function.comp_apply,h.live]
  constructor
  · rintro ⟨a,b⟩
    rw [b]
    exact h.group (g.sub a)
  intro hx
  obtain ⟨p,rfl⟩ := group_cases hx
  exact ⟨g.leaf hi _,(h.index _ _).symm⟩

lemma Stage.graft [Fintype V] {p q : ℕ} (h : Hierarchy E ρ C B A X T)
    (g : Stage A B X Y I) (hi : i ∈ I) (d : Path E z (C i))
    (cut : Feasible (cluster E (C ∘ B) z Y) (restrictTable T (cluster E (C ∘ B) z Y)) k q)
    (rest : Feasible (reduced Y (cluster E (C ∘ B) z Y) (A i 0))
      (restrictTable T (reduced Y (cluster E (C ∘ B) z Y) (A i 0))) k p) :
    Feasible Y (restrictTable T Y) k (p + q) := by
  have sub : cluster E (C ∘ B) z Y ⊆ Y := fun _ a => (mem_cluster.mp a).1
  have e : A i 0 ∈ cluster E (C ∘ B) z Y :=
    mem_cluster.mpr ⟨g.leaf hi _,by simpa [h.index] using d⟩
  apply graft_budget (restricted _ _) sub (h.sn g.sub z) (h.dominates g.sub e)
  · rw [restr_restr sub]
    exact cut
  rw [restr_restr (reduced_sub sub e)]
  exact rest

lemma Stage.singles [Fintype V] (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y I)
    (hn : Y.Nonempty) : Feasible Y (restrictTable T Y) 2 (2 * I.card) := by
  induction eq : I.card using Nat.strong_induction_on generalizing Y I with
  | ind n ih =>
    by_cases ex : I.Nonempty
    · obtain ⟨i,t⟩ := ex
      have r : Stage A B X (reduced Y (cluster E (C ∘ B) (C i) Y) (A i 0)) (I.erase i) :=
        g.reduce h t .refl (by intro j;simp [h.live,and_comm,ne_comm])
      have f : Feasible (cluster E (C ∘ B) (C i) Y)
          (restrictTable T (cluster E (C ∘ B) (C i) Y)) 2 2 := by
        rw [g.single_cluster h t]
        have size : (groupTaxa (A i)).card = 3 := by
          rw [groupTaxa,card_image_of_injective _ (h.groups.inj i),card_univ,Fintype.card_fin]
        simpa [size] using universalLinear (restricted T (groupTaxa (A i)))
          ⟨A i 0,group_mem _ _⟩
      have w := card_erase_add_one t
      have l := ih _ (show (I.erase i).card < n by omega) r ⟨_,reduced_in _ _ _⟩ rfl
      exact (g.graft h t .refl f l).mono le_rfl (by omega)
    have e := not_nonempty_iff_eq_empty.mp ex
    subst I
    exact (g.empty h hn).mono (by decide) (Nat.zero_le _)

theorem capTwoExact {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 2 r ↔ 2 * m ≤ r := by
  constructor
  · intro f
    have q := (moduleCapLower hA.1 f).2
    simp [ceilDiv] at q
    omega
  intro q
  obtain ⟨C,B,g⟩ := macro_hierarchy hA
  let i : Fin m := ⟨0,hA.1.2.1⟩
  have w := g.stage.singles g ⟨A i 0,g.groups.leaf _ _⟩
  rw [restr_all hA.1.1.1,card_univ,Fintype.card_fin] at w
  exact w.mono le_rfl q

end HybridBudget
