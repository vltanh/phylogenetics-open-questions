module

public import MasnHardness.Canonical

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

def comb : List (Form α) → Form α → Form α
  | [], t => t
  | x::xs, t => .fork x (comb xs t)

variable [DecidableEq α]

def collected : List (Form α) → Finset α
  | [] => ∅
  | x::xs => x.tags ∪ collected xs

def tidy (L : List (Form α)) :=
  (∀ x ∈ L, x.sound) ∧ L.Pairwise (fun i j => Disjoint i.tags j.tags)

variable {L R : List (Form α)}

lemma collect_mem : a ∈ collected L ↔ ∃ f ∈ L, a ∈ f.tags := by
  induction L with
  | nil => simp [collected]
  | cons x xs ih =>
    rw [collected,mem_union,ih]
    simp [or_and_right,exists_or]

lemma collect_append : collected (L ++ R) = collected L ∪ collected R := by
  ext x
  simp [collect_mem,or_and_right,exists_or]

lemma comb_tags : (comb L t).tags = collected L ∪ t.tags := by
  induction L with
  | nil => simp [comb,collected]
  | cons x xs ih => rw [comb,Form.tags,ih,collected,union_assoc]

lemma tidy.leaves {L : List α} (h : L.Nodup) : tidy (L.map Form.leaf) := by
  constructor
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact trivial
  · rw [List.pairwise_map]
    exact h.pairwise_of_forall_ne (fun _ _ _ _ e => by simp [Form.tags,e])

lemma tidy.append (h : tidy L) (g : tidy R) (d : Disjoint (collected L) (collected R)) :
    tidy (L ++ R) := by
  constructor
  · intro x m
    exact (List.mem_append.mp m).elim (h.1 x) (g.1 x)
  · refine List.pairwise_append.mpr ⟨h.2,g.2,?_⟩
    intro x hx y hy
    exact d.mono (fun _ a => collect_mem.mpr ⟨x,hx,a⟩)
      (fun _ a => collect_mem.mpr ⟨y,hy,a⟩)

lemma tidy.prepend (h : tidy L) (ht : t.sound) (d : Disjoint (collected L) t.tags) :
    (comb L t).sound := by
  induction L with
  | nil => exact ht
  | cons x xs ih =>
    rw [collected,disjoint_union_left] at d
    have q := List.pairwise_cons.mp h.2
    have s := h.1 x List.mem_cons_self
    have r := ih ⟨fun _ m => h.1 _ (List.mem_cons_of_mem x m),q.2⟩ d.2
    refine ⟨s,r,?_⟩
    rw [comb_tags,disjoint_union_right]
    refine ⟨Finset.disjoint_left.mpr ?_,d.1⟩
    intro a m k
    obtain ⟨y,hy,ha⟩ := collect_mem.mp k
    exact disjoint_left.mp (q.1 y hy) m ha

lemma comb_card (h : (comb L t).sound) :
    (comb L t).tags.card = (L.map (fun x => x.tags.card)).sum + t.tags.card := by
  induction L with
  | nil => simp [comb]
  | cons x xs ih =>
    rw [comb] at h ⊢
    rw [Form.tags,card_union_of_disjoint h.2.2,ih h.2.1]
    simp [Nat.add_assoc]

lemma collect_singletons (S : Finset α) :
    collected (S.toList.map Form.leaf) = S := by
  ext a
  simp [collect_mem,Form.tags]

lemma form_size (h : t.sound) : t.nodes.card + 1 = 2 * t.tags.card := by
  induction t with
  | leaf a => simp [Form.nodes,Form.tags]
  | fork l r il ir =>
    have m : Form.fork l r ∉ l.nodes ∪ r.nodes := by simp [Form.left_out,Form.right_out]
    rw [Form.tags,Form.nodes,card_insert_of_notMem m,card_union_of_disjoint (Form.parts h.2.2),
      card_union_of_disjoint h.2.2]
    have := il h.1
    have := ir h.2.1
    omega

end
end MasnHardnessChallenge
