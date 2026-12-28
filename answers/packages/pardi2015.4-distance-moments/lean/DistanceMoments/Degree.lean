module

public import DistanceMoments.Cuts

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}
variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}

open scoped Classical

lemma Cactus.valid.inc (n : N.valid) (m : N.joins e a b) (x : V) :
    (if N.incident e x then 1 else 0 : ℕ) =
    (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  have ne := n.ne m
  by_cases h : a = x
  · subst x;simp [m.left,ne.symm]
  by_cases g : b = x
  · subst x;simp [m.right,h]
  have k : ¬N.incident e x := fun y => (m.cases y).elim (Ne.symm h) (Ne.symm g)
  simp [h,g,k]

lemma Cactus.valid.degree_path (n : N.valid) (m : N.follows (a :: vs) es)
    (l : (a :: vs).getLast? = some b) (k : es.Nodup) (d : vs.Nodup) (x : V) :
    (∑ e ∈ es.toFinset, if N.incident e x then 1 else 0 : ℕ) + (if b = x then 1 else 0) =
    (if a = x then 1 else 0) + 2 * ∑ u ∈ vs.toFinset, if u = x then 1 else 0 := by
  induction es generalizing a vs with
  | nil =>
    cases vs with
    | nil => simp at l;subst b;simp
    | cons => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f a v ∧ N.follows (v :: vs) es at m
      obtain ⟨h,g⟩ := List.nodup_cons.mp k
      obtain ⟨u,w⟩ := List.nodup_cons.mp d
      have q := ih m.2 l g w
      rw [List.toFinset_cons,List.toFinset_cons,sum_insert (by simpa),
        sum_insert (by simpa),n.inc m.1]
      omega

def Cactus.atVertex (N : Cactus X V E H) (x : V) : Finset E :=
  univ.filter (fun f => N.incident f x)

def Cactus.atCycle (N : Cactus X V E H) (h : H) (x : V) : Finset E :=
  (N.cycle h).filter (fun f => N.incident f x)

omit [DecidableEq E] in
lemma atVertex_mem : e ∈ N.atVertex x ↔ N.incident e x := by simp [Cactus.atVertex]

omit [Fintype E] [DecidableEq E] in
lemma atCycle_mem : e ∈ N.atCycle h x ↔ e ∈ N.cycle h ∧ N.incident e x := mem_filter

omit [DecidableEq E] in
lemma cycle_subset (N : Cactus X V E H) (h : H) (x : V) :
    N.atCycle h x ⊆ N.atVertex x :=
  fun _ m => atVertex_mem.mpr (atCycle_mem.mp m).2

lemma Cactus.valid.card_vertex (n : N.valid) (k : ¬N.tip x) : (N.atVertex x).card = 3 := by
  simpa only [atVertex,k,ite_false] using n.degree x

lemma Cactus.valid.card_tip (n : N.valid) (k : N.tip x) : (N.atVertex x).card = 1 := by
  simpa only [atVertex,k,ite_true] using n.degree x

lemma Cactus.valid.card_cycle (n : N.valid) (k : N.cycleAt h x) :
    (N.atCycle h x).card = 2 := by
  obtain ⟨es,⟨_,g,a,vs,b,m⟩,_,l⟩ := n.circular h
  obtain ⟨z,d⟩ := List.nodup_cons.mp b
  have v : (vs ++ [a]).Nodup := by simpa [List.concat_eq_append] using (List.nodup_concat vs a).mpr ⟨z,d⟩
  have r := n.degree_path m (List.getLast?_concat (l := a :: vs) (a := a)) g v x
  rw [sum_boole,Nat.cast_id,l,sum_ite_eq'] at r
  have u : 0 < (N.atCycle h x).card := by
    obtain ⟨f,y,i⟩ := k
    exact card_pos.mpr ⟨f,atCycle_mem.mpr ⟨y,i⟩⟩
  unfold atCycle at *
  split_ifs at r <;> omega

lemma Cactus.valid.internal (n : N.valid) (k : N.cycleAt h x) : ¬N.tip x := by
  intro i
  have b := card_le_card (cycle_subset N h x)
  rw [n.card_cycle k,n.card_tip i] at b
  omega

lemma Cactus.valid.exterior (n : N.valid) (k : N.cycleAt h x) :
    ∃ e, N.treeEdge e ∧ N.incident e x := by
  have d : (N.atVertex x \ N.atCycle h x).card = 1 := by
    rw [card_sdiff_of_subset (cycle_subset N h x),n.card_vertex (n.internal k),n.card_cycle k]
  obtain ⟨e,m⟩ := card_pos.mp (by omega : 0 < (N.atVertex x \ N.atCycle h x).card)
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have i := atVertex_mem.mp a
  refine ⟨e,fun j c => b (atCycle_mem.mpr ⟨?_,i⟩),i⟩
  exact n.only (h := j) ⟨e,c,i⟩ k ▸ c

lemma Cactus.valid.hub (n : N.valid) (h : H) : N.cycleAt h (N.hybrid h) :=
  ⟨N.incoming h false,n.entrance h false⟩

lemma Cactus.valid.entrySet (n : N.valid) (h : H) :
    N.atCycle h (N.hybrid h) = {N.incoming h false,N.incoming h true} := by
  symm
  have u (v) := atCycle_mem.mpr (n.entrance h v)
  exact eq_of_subset_of_card_le (insert_subset (u false) (singleton_subset_iff.mpr (u true))) (by rw [n.card_cycle (n.hub h),card_pair (n.distinct h)])

lemma Cactus.valid.hubSet (n : N.valid) (h : H) :
    N.atVertex (N.hybrid h) = insert (N.bridge h) (N.atCycle h (N.hybrid h)) := by
  have m : N.bridge h ∉ N.atCycle h (N.hybrid h) := fun k =>
    (n.out h).2 h (atCycle_mem.mp k).1
  symm
  refine eq_of_subset_of_card_le (insert_subset (atVertex_mem.mpr (n.out h).1)
    (cycle_subset N _ _)) ?_
  rw [n.card_vertex (n.internal (n.hub h)),card_insert_of_notMem m,n.card_cycle (n.hub h)]

end
end DistanceMoments
