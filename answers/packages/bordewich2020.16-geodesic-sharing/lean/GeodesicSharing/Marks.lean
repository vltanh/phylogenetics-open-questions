module
public import GeodesicSharing.Pieces
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z : V} {G S T : Network} {d : Dist} {f : Edge → ℕ} {X : Finset V}
  {E F : Finset Pair} {p : Pair} {P : Pair → Network}

theorem mem_pairs : p ∈ pairs X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧
    Encodable.encode p.1 < Encodable.encode p.2 := by
  simp [pairs,and_assoc]

theorem pair_ne (h : p ∈ pairs X) : p.1 ≠ p.2 :=
  fun e => (mem_pairs.mp h).2.2.ne (congrArg _ e)

theorem pair_lt {x y : V} (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) :
    (x,y) ∈ pairs X ∨ (y,x) ∈ pairs X := by
  rcases lt_or_gt_of_ne (show Encodable.encode x ≠ Encodable.encode y from fun e => n (Encodable.encode_injective e)) with a|a
  · exact .inl (mem_pairs.mpr ⟨i,j,a⟩)
  exact .inr (mem_pairs.mpr ⟨j,i,a⟩)

theorem term1 (h : p ∈ E) : p.1 ∈ terminals E :=
  mem_union_left _ (mem_image_of_mem _ h)

theorem term2 (h : p ∈ E) : p.2 ∈ terminals E :=
  mem_union_right _ (mem_image_of_mem _ h)

theorem on_terminals (h : ∀ p ∈ E, p.1 ∈ X ∧ p.2 ∈ X) : terminals E ⊆ X := by
  intro x m
  rcases mem_union.mp m with l|r
  · obtain ⟨_,k,rfl⟩ := mem_image.mp l
    exact (h _ k).1
  obtain ⟨_,k,rfl⟩ := mem_image.mp r
  exact (h _ k).2

theorem terminals_sub (h : E ⊆ pairs X) : terminals E ⊆ X :=
  on_terminals fun _ k => ⟨(mem_pairs.mp (h k)).1,(mem_pairs.mp (h k)).2.1⟩

theorem terminals_mono (h : E ⊆ F) : terminals E ⊆ terminals F :=
  on_terminals fun _ k => ⟨term1 (h k),term2 (h k)⟩

structure Routes (G : Network) (f : Edge → ℕ) (d : Dist) (E : Finset Pair)
    (P : Pair → Network) : Prop where
  good : ∀ p ∈ E, Good G f p.1 p.2 (P p)
  cost : ∀ p ∈ E, mass (P p) = d p.1 p.2

theorem choose_routes (f : Edge → ℕ) (h : realizes d E G) : ∃ P, Routes G f d E P := by
  have k (p : Pair) (m : p ∈ E) := Good.choose f (h.2.2 _ m)
  choose! P i j using k
  exact ⟨P,i,j⟩

def limit (E : Finset Pair) := 2 * E.card + 2 * E.card.choose 2

theorem marks (g : Positive G) (sep : Separates f G)
    (r : ∀ p ∈ E, Good G f p.1 p.2 (P p)) :
    ∃ Z : Finset V, terminals E ⊆ Z ∧ Z.card ≤ limit E ∧
      ∀ p ∈ E, ∀ q ∈ E, Marked G f Z (P p) (P q) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅,by simp [terminals],by simp,by simp⟩
  | @insert p E n ih =>
    have rp := r _ (mem_insert_self ..)
    have sub := subset_insert p E
    have re (q) (m : q ∈ E) := r q (sub m)
    obtain ⟨Z,s,h,k⟩ := ih re
    have aux (q) (m : q ∈ E) : ∃ B : Finset V, B.card ≤ 2 ∧ Marked G f B (P p) (P q) := by
      by_cases a : (P p ∩ P q).Nonempty
      · obtain ⟨u,v,_,_,i,_,_⟩ := rp.common g sep (re q m) a
        exact ⟨{u,v},(card_insert_le ..).trans (by simp),fun _ =>
          ⟨u,by simp,v,by simp,i.mid⟩⟩
      exact ⟨∅,by simp,fun t => (a t).elim⟩
    choose! B c t using aux
    let A := insert p.1 (insert p.2 (Z ∪ E.biUnion B))
    have sz : Z ⊆ A := by intro i l;simp [A,l]
    have i : p.1 ∈ A := by simp [A]
    have j : p.2 ∈ A := by simp [A]
    have both (q) (m : q ∈ insert p E) : q.1 ∈ A ∧ q.2 ∈ A := by
      rcases mem_insert.mp m with rfl|l
      · exact ⟨i,j⟩
      exact ⟨sz (s (term1 l)),sz (s (term2 l))⟩
    have row (q) (m : q ∈ insert p E) : Marked G f A (P p) (P q) := by
      rcases mem_insert.mp m with rfl|l
      · intro _
        rw [inter_self]
        exact ⟨_,i,_,j,rp⟩
      exact (t _ l).mono fun x b => by
        have a : x ∈ E.biUnion B := mem_biUnion.mpr ⟨_,l,b⟩
        simp [A,a]
    refine ⟨A,on_terminals both,?_,?_⟩
    · have lu : (E.biUnion B).card ≤ E.card * 2 :=
        card_biUnion_le.trans ((sum_le_sum c).trans (by simp))
      have l := card_union_le Z (E.biUnion B)
      have b := card_insert_le p.2 (Z ∪ E.biUnion B)
      have a := card_insert_le p.1 (insert p.2 (Z ∪ E.biUnion B))
      unfold A limit
      unfold limit at h
      rw [card_insert_of_notMem n,Nat.choose_succ_succ,Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
      omega
    intro q l u m
    rcases mem_insert.mp l with rfl|v
    · exact row _ m
    rcases mem_insert.mp m with rfl|w
    · exact (row _ l).symm
    exact (k _ v _ w).mono sz

end GeodesicSharing
