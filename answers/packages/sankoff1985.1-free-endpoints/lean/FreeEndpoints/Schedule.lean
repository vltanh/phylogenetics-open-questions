module
public import FreeEndpoints.Forest
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FreeEndpoints
open Finset
open scoped Classical

variable {r : ℕ}

theorem ordinary (m : Model r) (v : Tables r)
    (ed : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (a b : Positions r) (box : validBox m a b) :
    ∃ cols, alignedBox a b cols := by
  obtain ⟨cols,h,_⟩ := least_member_of_ne_top (edit_table_correct m v ed a b box)
    (edit_table_finite m v ed a b box)
  exact ⟨cols,h⟩

theorem schedule (row : Fin r) (m : Model r) (v : Tables r)
    (ed : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (a b : Positions r) (box : validBox m a b) (n : ℕ)
    (xs : Fin r → List ℕ) (len : ∀ t, (xs t).length = n)
    (ordered : ∀ t, (xs t).Pairwise (· < ·))
    (bounds : ∀ t i, i ∈ xs t → a t ≤ i ∧ i ≤ b t) :
    ∃ cols, alignedBox a b cols ∧
      ∀ k < n, ∃ col ∈ cols, ∀ t, col t = (xs t)[k]? := by
  induction n generalizing a xs with
  | zero =>
    obtain ⟨cols,h⟩ := ordinary m v ed a b box
    exact ⟨_,h,by simp⟩
  | succ n ih =>
    have split (t : Fin r) : ∃ p ys, xs t = p :: ys := by
      cases h : xs t with
      | nil => have e := len t; simp [h] at e
      | cons p ys => exact ⟨_,_,rfl⟩
    choose p ys h using split
    have front (t) : 1 ≤ a t ∧ a t ≤ p t ∧ p t ≤ b t :=
      ⟨(box t).1,bounds t _ (by simp [h])⟩
    have pre : validBox m a (shiftDown p) := by
      intro t
      have f := front t
      have g := box t
      unfold shiftDown
      omega
    have rest : validBox m (shiftUp p) b := by
      intro t
      have f := front t
      have g := box t
      unfold shiftUp
      omega
    have ord (t) := List.pairwise_cons.mp (h t ▸ ordered t :
      (p t :: ys t).Pairwise (· < ·))
    obtain ⟨before,be⟩ := ordinary m v ed a _ pre
    have small (t) (i) (hi : i ∈ ys t) : shiftUp p t ≤ i ∧ i ≤ b t := by
      exact ⟨(ord t).1 i hi, (bounds t i (by rw [h]; exact List.mem_cons_of_mem _ hi)).2⟩
    obtain ⟨after,af,has⟩ := ih _ rest ys (fun t => by simpa [h] using len t)
      (fun t => (ord t).2) small
    refine ⟨_, (alignment_anchor_split row a p b front before after).mpr ⟨be,af⟩, ?_⟩
    intro k hk
    cases k with
    | zero => exact ⟨fun t => some (p t),by simp, fun t => by simp [h]⟩
    | succ k =>
      obtain ⟨col,mem,hit⟩ := has k (by omega)
      exact ⟨col,by simp [mem],fun t => by simpa [h] using hit t⟩

theorem auxiliary (row : Fin r) (m : Model r) (v : Tables r)
    (ed : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (folds : Fin r → List Arc)
    (valid : ∀ t, validFold (m.length t) (folds t))
    (same : ∀ t u, shape (folds t) = shape (folds u)) :
    ∃ cols, admissible m folds cols := by
  let n := (endpoints (folds row)).length
  have len (t) : (endpoints (folds t)).length = n := by
    unfold n
    rw [endpoints_length,endpoints_length,same t row]
  have bounds (t) (i) (mem : i ∈ endpoints (folds t)) : 1 ≤ i ∧ i ≤ m.length t := by
    obtain ⟨p,hp,eq⟩ := mem_endpoints_iff.mp mem
    obtain ⟨l,ord,r⟩ := (marked_valid (valid t)).1 _ hp
    omega
  obtain ⟨cols,h,all⟩ := schedule row m v ed (fun _ => 1) m.length
    (fun t => by simp) n (fun t => endpoints (folds t)) len
    (fun t => endpoints_sorted (valid t)) bounds
  exact ⟨cols,valid,same,h,fun t k hk => all k (by rwa [len] at hk)⟩

end FreeEndpoints
