module
public import DenseEnumeration.Paths
import all DenseEnumeration.Paths
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen

variable {N : Network} {B X S T : Taxa} {x y z u v : Nat} {F : Arcs}

abbrev route (N : Network) (B : Taxa) :=
  ReflTransGen (fun i j => (i,j) ∈ N.arcs ∧ j ∉ retics N B)

theorem route_path (p : route N B v x) : reachable N.arcs v x :=
  ReflTransGen.mono (fun _ _ e => e.1) _ _ p

/-- Inside the root block the route follows single-parent vertices.
Outside the block a separator is compulsory in every switching. -/
theorem home_path (h : N.legal X) (hb : N.blob B) (hr : N.root ∈ B)
    (f : N.switch F) (hv : v ∈ B) (hu : u ∈ B)
    (hx : x ∈ N.vertices) (p : route N B v x) (q : reachable N.arcs u x) :
    reachable F v x ∧ (reachable N.arcs u v ∨ (route N B v u ∧ reachable F u x)) := by
  obtain ⟨r,rt⟩ := h.2.2.2.2.2.1
  suffices ∀ n i, r i < n → i ∈ N.vertices → route N B v i → ∀ u ∈ B, reachable N.arcs u i →
      reachable F v i ∧ (reachable N.arcs u v ∨ (route N B v u ∧ reachable F u i))
      from this _ _ (Nat.lt_succ_self _) hx p u hu q
  intro n
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i hi vi a u hu b
    by_cases bi : i ∈ B
    · rcases cases_tail a with eq | ⟨j,a',e⟩
      · subst i
        exact ⟨.refl,.inl b⟩
      obtain ⟨sf,only⟩ := parent_unique h f bi e.2 e.1
      have lt : r j < r i := rt _ e.1
      have step := ih j (by omega) (arc_ends h e.1).1 a'
      rcases cases_tail b with eq | ⟨k,b',e'⟩
      · subst i
        have hj := (step v hv (route_path a')).1
        exact ⟨.tail hj sf,.inr ⟨a,.refl⟩⟩
      obtain ⟨w,rem⟩ := step u hu (only _ e' ▸ b')
      refine ⟨.tail w sf, ?_⟩
      exact rem.imp_right (fun c => ⟨c.1,.tail c.2 sf⟩)
    obtain ⟨t,ht⟩ := block_separator hb vi bi
    obtain ⟨a',at'⟩ := through_barrier h hb ht (fun _ _ e => e.1) hv a
    obtain ⟨b',_⟩ := through_barrier h hb ht (fun _ _ e => e) hu b
    obtain ⟨_,c⟩ := through_barrier h hb ht (fun _ _ e => f.1 e) hr (switch_root h f vi)
    have lt := rank_lt rt (route_path at') ht.1
    have vt : t ∈ N.vertices := by
      rcases cases_head at' with e | ⟨j,e,_⟩
      · exact (ht.1 e.symm).elim
      exact (arc_ends h e.1).1
    obtain ⟨w,rem⟩ := ih t (by omega) vt a' u hu b'
    exact ⟨ReflTransGen.trans w c,rem.imp_right (fun d => ⟨d.1,ReflTransGen.trans d.2 c⟩)⟩

def entry (N : Network) (B : Taxa) (u : Nat) := u = N.root ∨ u ∈ retics N B

theorem entry_in (hr : N.root ∈ B) (e : entry N B v) : v ∈ B :=
  e.elim (fun a => a.symm ▸ hr) (fun a => (mem_filter.mp a).1)

theorem entry_route (h : N.legal X) (e : entry N B u) (p : route N B v u) : u = v := by
  rcases cases_tail p with eq | ⟨i,_,e'⟩
  · exact eq
  exact (e.elim (is_not_root h e'.1) e'.2).elim

theorem route_exists (p : reachable N.arcs N.root x) : ∃ u, entry N B u ∧ route N B u x := by
  induction p with
  | refl => exact ⟨_,.inl rfl,.refl⟩
  | @tail i j _ e ih =>
    by_cases a : j ∈ retics N B
    · exact ⟨_,.inr a,.refl⟩
    obtain ⟨u,hu,r⟩ := ih
    exact ⟨u,hu,r.tail ⟨e,a⟩⟩

theorem switch_exists (h : N.legal X) : ∃ F, N.switch F := by
  classical
  have sel : ∀ i, ∃ j, i ∈ N.vertices → i ≠ N.root → (j,i) ∈ N.arcs := by
    intro i
    by_cases hi : i ∈ N.vertices ∧ i ≠ N.root
    · have c := nonroot_parent h hi.1 hi.2
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (parents N.arcs i).card from by omega)
      exact ⟨j,fun _ _ => parent_iff.mp hj⟩
    exact ⟨i,fun hv ne => (hi ⟨hv,ne⟩).elim⟩
  choose g hg using sel
  refine ⟨N.arcs.filter (fun e => g e.2 = e.1),filter_subset _ _,?_⟩
  intro i hi ne
  apply card_eq_one.mpr
  refine ⟨g i, ?_⟩
  ext j
  rw [parent_iff, mem_filter, mem_singleton]
  exact ⟨fun e => e.2.symm, fun eq => eq.symm ▸ ⟨hg i hi ne,rfl⟩⟩

theorem home_mem {a : Nat} : a ∈ home N X B v ↔ a ∈ X ∧ route N B v (N.leaf a) := by
  classical
  exact mem_filter

theorem leaf_mem (h : N.legal X) (hx : x ∈ X) : N.leaf x ∈ N.vertices :=
  h.2.2.1 (mem_image_of_mem _ hx)

theorem home_cover (h : N.legal X) (hx : x ∈ X) :
    ∃ u, entry N B u ∧ x ∈ home N X B u := by
  obtain ⟨u,e,p⟩ := route_exists (B := B) (reach_root h (leaf_mem h hx))
  exact ⟨u,e,home_mem.mpr ⟨hx,p⟩⟩

theorem entry_above (h : N.legal X) (hb : N.blob B) (hr : N.root ∈ B)
    (ev : entry N B v) (eu : entry N B u) (hx : x ∈ home N X B v)
    (q : reachable N.arcs u (N.leaf x)) : reachable N.arcs u v := by
  obtain ⟨F,f⟩ := switch_exists h
  obtain ⟨a,p⟩ := home_mem.mp hx
  rcases (home_path h hb hr f (entry_in hr ev) (entry_in hr eu) (leaf_mem h a) p q).2
    with e | ⟨e,_⟩
  · exact e
  rw [entry_route h eu e]
  exact .refl

theorem home_unique (h : N.legal X) (hb : N.blob B) (hr : N.root ∈ B)
    (ev : entry N B v) (eu : entry N B u) (hx : x ∈ home N X B v)
    (hy : x ∈ home N X B u) : v = u := by
  obtain ⟨r,rt⟩ := h.2.2.2.2.2.1
  have a := entry_above h hb hr ev eu hx (route_path (home_mem.mp hy).2)
  have b := entry_above h hb hr eu ev hy (route_path (home_mem.mp hx).2)
  by_contra ne
  exact (not_le.mpr (rank_lt rt a ne)) (rank_le rt b)

end DenseEnumeration
