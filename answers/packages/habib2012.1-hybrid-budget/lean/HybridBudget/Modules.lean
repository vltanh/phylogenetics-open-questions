module

public import HybridBudget.Transfer
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {m : ℕ} {A : Fin m → Group} {J I : Finset (Fin m)} {i j l : Fin m}
    {p q s : Fin 3} {M : Network}

lemma group_mem (g : Group) (p : Fin 3) : g p ∈ groupTaxa g := mem_image_of_mem _ (mem_univ _)

lemma group_cases {g : Group} {u : ℕ} (e : u ∈ groupTaxa g) : ∃ p, g p = u := by
  obtain ⟨p,_,z⟩ := mem_image.mp e
  exact ⟨p,z⟩

lemma Modules.inj (h : Modules X T A) (i : Fin m) : Function.Injective (A i) :=
  (h.2.2.1 i).1

lemma Modules.sn (h : Modules X T A) (i : Fin m) : SNSet T (groupTaxa (A i)) :=
  (h.2.2.1 i).2.1

lemma Modules.same (h : Modules X T A) {u : ℕ}
    (hi : u ∈ groupTaxa (A i)) (hj : u ∈ groupTaxa (A j)) : i = j :=
  by_contra (fun ne => disjoint_left.mp (h.2.2.2.1 i j ne) hi hj)

lemma Modules.part (h : Modules X T A) (i : Fin m) : groupTaxa (A i) ⊆ X := by
  rw [h.2.2.2.2]
  exact fun _ e => mem_biUnion.mpr ⟨i,mem_univ i,e⟩

lemma Modules.leaf (h : Modules X T A) (i : Fin m) (p : Fin 3) : A i p ∈ X :=
  h.part i (group_mem _ _)

lemma Modules.cases (h : Modules X T A) {u : ℕ} (e : u ∈ X) :
    ∃ i p, A i p = u := by
  rw [h.2.2.2.2] at e
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp e
  exact ⟨i,group_cases hi⟩

lemma Modules.outer (h : Modules X T A) (d : i ≠ j) (p : Fin 3) :
    A i p ∉ groupTaxa (A j) := fun e => d (h.same (group_mem _ _) e)

lemma Modules.diff (h : Modules X T A) (d : i ≠ j) (p q : Fin 3) :
    A i p ≠ A j q := fun e => h.outer d p (e.symm ▸ group_mem _ _)

lemma Modules.inner_demand (h : Modules X T A) (i : Fin m)
    (pq : p ≠ q) (ps : p ≠ s) (qs : q ≠ s) :
    Demands T ⟨A i p,A i q,A i s⟩ :=
  (h.2.2.1 i).2.2 _ ⟨group_mem _ _,group_mem _ _,group_mem _ _,
    (h.inj i).ne pq,(h.inj i).ne ps,(h.inj i).ne qs⟩

lemma Modules.cross_demand (h : Modules X T A) (ij : i ≠ j)
    (pq : p ≠ q) (s : Fin 3) : Demands T ⟨A i p,A i q,A j s⟩ := by
  have d : (Triplet.mk (A i p) (A i q) (A j s)).valid X :=
    ⟨h.leaf _ _,h.leaf _ _,h.leaf _ _,(h.inj i).ne pq,h.diff ij _ _,h.diff ij _ _⟩
  rcases h.1.2 _ d with v|v|v
  · exact v
  all_goals exact (h.outer ij.symm s ((h.sn i _ v).1 ⟨group_mem _ _,group_mem _ _⟩)).elim

structure Required (E : V → V → Prop) (L : ℕ → V)
    (A : Fin m → Group) (J : Finset (Fin m)) : Prop where
  internal : ∀ ⦃i⦄, i ∈ J → ∀ ⦃p q s⦄, p ≠ q → p ≠ s → q ≠ s →
    Seen E L ⟨A i p,A i q,A i s⟩
  cross : ∀ ⦃i j⦄, i ∈ J → j ∈ J → i ≠ j → ∀ ⦃p q⦄, p ≠ q → ∀ s,
    Seen E L ⟨A i p,A i q,A j s⟩

lemma Modules.required (h : Modules X T A) (d : Meets E L T) : Required E L A univ :=
  ⟨fun i _ _ _ _ pq ps qs => d.demand (h.inner_demand i pq ps qs),
    fun _ _ _ _ e _ _ z s => d.demand (h.cross_demand e z s)⟩

def Contained (E : V → V → Prop) (L : ℕ → V) (z : V) (g : Group) : Prop :=
  ∀ p, Path E z (L (g p))

lemma Required.group_inside [Fintype V] (h : Required E L A J) (g : Frame E ρ)
    (d : Closed E z) (hi : i ∈ J) (pq : p ≠ q)
    (a : Path E z (L (A i p))) (b : Path E z (L (A i q))) : Contained E L z (A i) := by
  intro s
  by_contra out
  have ps : p ≠ s := fun e => out (e ▸ a)
  have qs : q ≠ s := fun e => out (e ▸ b)
  obtain ⟨S,t,v⟩ := h.internal hi ps pq qs.symm
  exact conflict t v (d.close g t a b out)

lemma Required.single_hit [Fintype V] (h : Required E L A J) (g : Frame E ρ)
    (d : Closed E z) (hi : i ∈ J) (hj : j ∈ J) (ij : i ≠ j)
    (a : Path E z (L (A i p))) (b : Path E z (L (A j q))) : Contained E L z (A i) := by
  intro s
  by_contra out
  have ps : p ≠ s := fun e => out (e ▸ a)
  obtain ⟨S,t,v⟩ := h.cross hi hj ij ps q
  exact conflict t v (d.close g t a b out)

lemma Required.inside [Fintype V] (h : Required E L A J) (g : Frame E ρ) (d : Closed E z)
    (u : Sel E R) (f : I ⊆ J) (hi : ∀ i ∈ I, Contained E L z (A i)) :
    Required (Fixed E R (Interior E z)) L A I := by
  refine ⟨?_,?_⟩
  · intro i v p q s pq ps qs
    exact d.fixed_inside g u (hi _ v p) (hi _ v s) (h.internal (f v) pq ps qs)
  intro i j v w ij p q pq s
  exact d.fixed_inside g u (hi _ v p) (hi _ w s) (h.cross (f v) (f w) ij pq s)

lemma Required.outside [Fintype V] (h : Required E L A J) (g : Frame E ρ) (d : Closed E z)
    (u : Sel E R) (f : I ⊆ J) (ho : ∀ i ∈ I, ¬ Contained E L z (A i)) :
    Required (Fixed E R (fun v => ¬ Interior E z v)) L A I := by
  have no (i) (v : i ∈ I) (p q) (pq : p ≠ q) :
      ¬ (Path E z (L (A i p)) ∧ Path E z (L (A i q))) :=
    fun e => ho _ v (h.group_inside g d (f v) pq e.1 e.2)
  refine ⟨?_,?_⟩
  · intro i v p q s pq ps qs
    exact d.fixed_outside g u (no i v p q pq) (h.internal (f v) pq ps qs)
  intro i j v w ij p q pq s
  exact d.fixed_outside g u (no i v p q pq) (h.cross (f v) (f w) ij pq s)

end HybridBudget
