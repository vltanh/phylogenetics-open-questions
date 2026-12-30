module
public import DenseEnumeration.Block
import all DenseEnumeration.Block
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen

variable {N : Network} {B X S T : Taxa} {x y z u v : Nat} {F : Arcs}

theorem arc_ends (h : N.legal X) (he : (x,y) ∈ N.arcs) :
    x ∈ N.vertices ∧ y ∈ N.vertices := h.2.2.2.2.1 _ he

theorem parent_iff : x ∈ parents F y ↔ (x,y) ∈ F := by
  simp [parents]

theorem reach_mono {G : Arcs} (h : F ⊆ G) (p : reachable F x y) : reachable G x y :=
  ReflTransGen.mono (fun _ _ e => h e) _ _ p

def rising (N : Network) (r : Nat → Nat) := ∀ e ∈ N.arcs, r e.1 < r e.2

variable {r : Nat → Nat}

theorem rank_le (hr : rising N r) (p : reachable N.arcs x y) : r x ≤ r y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans ih (hr _ e).le

theorem root_parents (h : N.legal X) : (parents N.arcs N.root).card = 0 := by
  have t := h.2.2.2.2.2.2 N.root h.2.1
  simp only [ite_true,Prod.mk.injEq] at t
  exact t.1.1

theorem nonroot_parent (h : N.legal X) (hy : y ∈ N.vertices) (hne : y ≠ N.root) :
    (parents N.arcs y).card = 1 ∨ (parents N.arcs y).card = 2 := by
  have t := h.2.2.2.2.2.2 y hy
  simp only [hne, ↓reduceIte, Prod.mk.injEq] at t
  split at t <;> tauto

theorem is_not_root (h : N.legal X) (e : (x,y) ∈ N.arcs) : y ≠ N.root := by
  intro ee
  subst y
  have he := parent_iff.mpr e
  rw [card_eq_zero.mp (root_parents h)] at he
  exact notMem_empty _ he

private theorem root_path (h : N.legal X) (hf : F ⊆ N.arcs)
    (hp : ∀ i ∈ N.vertices, i ≠ N.root → 0 < (parents F i).card)
    (hy : y ∈ N.vertices) : reachable F N.root y := by
  obtain ⟨r,hr⟩ := h.2.2.2.2.2.1
  suffices ∀ n i, r i < n → i ∈ N.vertices → reachable F N.root i from
    this _ y (Nat.lt_succ_self _) hy
  intro n
  induction n with
  | zero => exact fun i hi _ => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i hi hv
    by_cases ht : i = N.root
    · subst i
      exact .refl
    obtain ⟨j,hj⟩ := card_pos.mp (hp i hv ht)
    have e := parent_iff.mp hj
    have lt : r j < r i := hr _ (hf e)
    exact ReflTransGen.tail (ih j (by omega) (arc_ends h (hf e)).1) e

theorem reach_root (h : N.legal X) (hy : y ∈ N.vertices) : reachable N.arcs N.root y :=
  root_path h (Subset.refl _) (fun _ hi ne => by
    have := nonroot_parent h hi ne
    omega) hy

theorem switch_root (h : N.legal X) (f : N.switch F) (hy : y ∈ N.vertices) :
    reachable F N.root y :=
  root_path h f.1 (fun _ hi ne => by rw [f.2 _ hi ne]; decide) hy

theorem split_path {R : Nat → Nat → Prop} (h : N.legal X)
    (sub : ∀ i j, R i j → (i,j) ∈ N.arcs) (hy : y ∈ N.vertices)
    (p : ReflTransGen R y x) (t : Nat) :
    (ReflTransGen R y t ∧ ReflTransGen R t x) ∨
    (y ≠ t ∧ x ≠ t ∧ walk N (N.vertices.erase t) y x) := by
  induction p with
  | refl =>
    by_cases eq : y = t
    · subst y
      exact .inl ⟨.refl,.refl⟩
    exact .inr ⟨eq,eq,.refl⟩
  | @tail i j p e ih =>
    by_cases eq : j = t
    · subst j
      exact .inl ⟨p.tail e,.refl⟩
    rcases ih with ⟨a,b⟩ | ⟨a,b,c⟩
    · exact .inl ⟨a,b.tail e⟩
    obtain ⟨hi,hj⟩ := arc_ends h (sub i j e)
    exact .inr ⟨a,eq,c.tail ⟨mem_erase.mpr ⟨b,hi⟩, mem_erase.mpr ⟨eq,hj⟩, .inl (sub i j e)⟩⟩

def barrier (N : Network) (B : Taxa) (x t : Nat) : Prop :=
  x ≠ t ∧ ∀ b ∈ B.erase t, ¬walk N (N.vertices.erase t) x b

theorem through_barrier {R : Nat → Nat → Prop} {t : Nat} (h : N.legal X)
    (hb : N.blob B) (ha : barrier N B x t)
    (sub : ∀ i j, R i j → (i,j) ∈ N.arcs) (hy : y ∈ B) (p : ReflTransGen R y x) :
    ReflTransGen R y t ∧ ReflTransGen R t x := by
  rcases split_path h sub (hb.1 hy) p t with a | ⟨a,_,w⟩
  · exact a
  exact (ha.2 y (mem_erase.mpr ⟨a,hy⟩) (walk_rev w)).elim

theorem rank_lt (hr : rising N r) (p : reachable N.arcs x y) (ne : y ≠ x) :
    r x < r y := by
  rcases ReflTransGen.cases_tail p with e | ⟨i, q, e⟩
  · contradiction
  exact lt_of_le_of_lt (rank_le hr q) (hr _ e)

theorem block_parent (h : N.legal X) (hb : N.blob B) (hr : N.root ∈ B)
    (hy : y ∈ B) (e : (x,y) ∈ N.arcs) : x ∈ B := by
  by_contra ho
  have hx := (arc_ends h e).1
  obtain ⟨t,ht⟩ := block_separator hb hx ho
  by_cases hyt : y = t
  · subst t
    obtain ⟨_,p⟩ := through_barrier h hb ht (fun _ _ f => f) hr
      (show ReflTransGen (fun i j => (i,j) ∈ N.arcs) N.root x from reach_root h hx)
    obtain ⟨r,rt⟩ := h.2.2.2.2.2.1
    exact (not_le.mpr (rt _ e)) (rank_le rt p)
  exact ht.2 y (mem_erase.mpr ⟨hyt,hy⟩) (.single
    ⟨mem_erase.mpr ⟨ht.1,hx⟩,mem_erase.mpr ⟨hyt,hb.1 hy⟩,.inl e⟩)

theorem block_ancestors (h : N.legal X) (hb : N.blob B) (hr : N.root ∈ B)
    (hy : y ∈ B) (p : reachable N.arcs x y) : x ∈ B := by
  induction p with
  | refl => exact hy
  | tail _ e ih => exact ih (block_parent h hb hr hy e)

theorem parent_unique (h : N.legal X) (f : N.switch F)
    (hy : y ∈ B) (hn : y ∉ retics N B) (e : (x,y) ∈ N.arcs) :
    (x,y) ∈ F ∧ ∀ u, (u,y) ∈ N.arcs → u = x := by
  have hv := (arc_ends h e).2
  have nr := is_not_root h e
  have one : (parents N.arcs y).card = 1 :=
    (nonroot_parent h hv nr).resolve_right (fun a => hn (mem_filter.mpr ⟨hy,a⟩))
  have eq : ∀ u, (u,y) ∈ N.arcs → u = x := fun i hi =>
    card_le_one.mp one.le _ (parent_iff.mpr hi) _ (parent_iff.mpr e)
  obtain ⟨u,hu⟩ := card_eq_one.mp (f.2 y hv nr)
  have en : (u,y) ∈ F := parent_iff.mp (hu.symm ▸ mem_singleton_self u)
  exact ⟨eq u (f.1 en) ▸ en, eq⟩

theorem ancestors_comparable (h : N.legal X) (f : N.switch F)
    (p : reachable F x z) (q : reachable F y z) : reachable F x y ∨ reachable F y x := by
  induction p with
  | refl => exact .inr q
  | @tail u v _ e ih =>
    rcases ReflTransGen.cases_tail q with hq | ⟨w,q',e'⟩
    · subst y
      exact .inl (.tail (by assumption) e)
    have eq : w = u := card_le_one.mp (f.2 v (arc_ends h (f.1 e)).2
      (is_not_root h (f.1 e))).le _ (parent_iff.mpr e') _ (parent_iff.mpr e)
    exact ih (eq ▸ q')

end DenseEnumeration
