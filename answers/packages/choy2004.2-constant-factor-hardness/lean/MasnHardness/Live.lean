module

public import MasnHardness.Tower
public import MasnHardness.Shortcuts

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

namespace LiteralCase
open Arm

variable {q : ℕ} {W : Switch q} {i j k : Slot q} {r s : Layer q}
  {x y z : Arm q} {A B H : Finset (Slot q)} {S : Finset (Arm q)}
  {K : Finset (Option (Slot q))}

lemma mark_tip (i : Slot q) : (tower W).label (tip i) = some (some i) := rfl

lemma last_live (h : some i ∈ K) : last i ∈ live (tower W) K :=
  live_parent (edge_reach (tower_edge.mpr (show tip i ∈ routed W (last i) from by simp [routed])))
    (selected (mark_tip i) h)

lemma rung_live (h : some i ∈ K) (r : Layer q) (b : Bool) :
    rung i r b ∈ live (tower W) K := by
  by_cases e : r.val < depth q
  · exact live_parent (edge_reach (tower_edge.mpr
      (show rung i (advance r) false ∈ routed W (rung i r b) from by simp [routed,nextRung,e])))
      (rung_live h (advance r) false)
  · exact live_parent (edge_reach (tower_edge.mpr
      (show last i ∈ routed W (rung i r b) from by simp [routed,nextRung,e]))) (last_live h)
termination_by depth q-r.val
decreasing_by rw [adv_eq e]; omega

lemma start_live (h : some i ∈ K) : start i ∈ live (tower W) K :=
  live_parent (edge_reach (tower_edge.mpr
    (show rung i 0 false ∈ routed W (start i) from by simp [routed]))) (rung_live h _ _)

lemma receive_live (h : some j ∈ K) (i : Slot q) : receive j i ∈ live (tower W) K := by
  by_cases e : i.val < q
  · exact live_parent (edge_reach (tower_edge.mpr
      (show receive j (advance i) ∈ routed W (receive j i) from by simp [routed,nextReceive,e])))
      (receive_live h (advance i))
  · exact live_parent (edge_reach (tower_edge.mpr
      (show start j ∈ routed W (receive j i) from by simp [routed,nextReceive,e]))) (start_live h)
termination_by q-i.val
decreasing_by rw [adv_eq e];omega

lemma fan_live (h : some j ∈ K) (w : (W.wires (i,k)).1 = j)
    (m : Slot q) (g : m.val ≤ k.val) : fan i m ∈ live (tower W) K := by
  rcases g.eq_or_lt with e|e
  · obtain rfl := Fin.ext e
    subst j
    exact live_parent (edge_reach (tower_edge.mpr
      (show via W i m ∈ routed W (fan i m) from by simp [routed]))) (receive_live h _)
  · have p : m.val < q := by omega
    exact live_parent (edge_reach (tower_edge.mpr
      (show fan i (advance m) ∈ routed W (fan i m) from by simp [routed,nextFan,p])))
      (fan_live h w (advance m) (by rw [adv_eq p];omega))
termination_by q-m.val
decreasing_by rw [adv_eq p];omega

lemma join_live (h : some j ∈ K) (w : Linked W i j) (r : Layer q) :
    join i r ∈ live (tower W) K := by
  by_cases e : r.val < depth q
  · exact live_parent (edge_reach (tower_edge.mpr
      (show join i (advance r) ∈ routed W (join i r) from by simp [routed,nextJoin,e])))
      (join_live h w (advance r))
  obtain ⟨k,w⟩ := w
  exact live_parent (edge_reach (tower_edge.mpr
    (show fan i 0 ∈ routed W (join i r) from by simp [routed,nextJoin,e])))
    (fan_live h w 0 (Nat.zero_le _))
termination_by depth q-r.val
decreasing_by rw [adv_eq e];omega

def Exit (W : Switch q) (i : Slot q) : Arm q → Prop
  | .join j _ | .fan j _ => i = j
  | .receive j _ | .start j | .rung j _ _ | .last j | .tip j => Linked W i j
  | _ => False

lemma exit_follows (f : Exit W i x) (e : Edge (tower W) x y) : Exit W i y := by
  have g := tower_edge.mp e
  cases x with
  | join j r =>
    obtain rfl := (show i = j from f)
    obtain rfl := mem_singleton.mp g
    unfold nextJoin
    split <;> exact rfl
  | fan j k =>
    obtain rfl := (show i = j from f)
    rw [routed,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact ⟨k,rfl⟩
    · unfold nextFan
      split
      · exact rfl
      · exact ⟨i,W.side i⟩
  | receive j k =>
    obtain rfl := mem_singleton.mp g
    unfold nextReceive
    split <;> exact f
  | start j =>
    rw [routed,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl <;> exact f
  | rung j r b =>
    rw [routed,nextRung] at g
    split at g
    · rw [mem_insert,mem_singleton] at g
      rcases g with rfl|rfl <;> exact f
    · obtain rfl := mem_singleton.mp g
      exact f
  | last =>
    obtain rfl := mem_singleton.mp g
    exact f
  | _ => contradiction

lemma live_iff {V α : Type} [DecidableEq V] {N : Network V α} {K : Finset α} {x : V} :
    x ∈ live N K ↔ x ∈ N.vertices ∧ ∃ y a, a ∈ K ∧ N.label y = some a ∧ Reach N x y := mem_filter

lemma dead (g : Free W A) (m : i ∈ A) (r : Layer q) :
    join i r ∉ live (tower W) (chosen A) := by
  intro h
  obtain ⟨_,y,a,ha,l,p⟩ := live_iff.mp h
  have z : Exit W i y := by
    clear l
    induction p with
    | refl => exact rfl
    | tail _ e ih => exact exit_follows ih e
  cases a with
  | none =>
    have t : y = done := sign_unique l rfl
    subst y
    contradiction
  | some j =>
    have t : y = tip j := sign_unique l rfl
    subst y
    exact g _ m _ (chosen_mem.mp ha) z

end LiteralCase

end
end MasnHardnessChallenge
