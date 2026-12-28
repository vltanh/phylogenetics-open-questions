module

public import TripartitionFibres.StageModel

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
variable {n r m : ℕ}

def shift (i t : ℕ) := if t < i then t else t + 1

theorem shift_strict (i : ℕ) : StrictMono (shift i) := by
  intro a b h
  unfold shift
  split_ifs <;> omega

theorem shift_gap {i t : ℕ} : shift i t ≠ i := by unfold shift;split <;> omega

def insertV {α : Type} (f : Fin n → α) (z : α) : Fin (n+1) → α :=
  Fin.lastCases z f

@[simp] theorem insertV_last {α : Type} (f : Fin n → α) (z : α) :
    insertV f z (Fin.last _) = z := by simp [insertV]

@[simp] theorem insertV_cast {α : Type} (f : Fin n → α) (z : α) (i : Fin n) :
    insertV f z i.castSucc = f i := by simp [insertV]

def extend (w : Layout n) (i : ℕ) (hi : i ≤ 2*n)
    (ok : i = 0 ∨ ∃ a, w.pivot a ∧ w.s a < i ∧ i ≤ w.p a) : Layout (n+1) where
  pivot := insertV w.pivot (i = 0)
  s := insertV (fun j => shift i (w.s j)) i
  p := insertV (fun j => shift i (w.p j)) (2*n+1)
  span := by
    intro a
    cases a using Fin.lastCases with
    | last => simp; omega
    | cast t => simpa using shift_strict i (w.span t)
  top := by
    intro a
    cases a using Fin.lastCases with
    | last => simp;omega
    | cast t =>
      have := w.top t
      simp [shift]
      split <;> omega
  primary := by
    intro a b h
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp at h ⊢
    · rename_i t
      exact ((Fin.castSucc_lt_last t).not_gt h).elim
    · rename_i t
      have := w.top t
      unfold shift
      split <;> omega
    · exact shift_strict i (w.primary h)
  donor := by
    intro a b h
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp at h ⊢
    · exact (shift_gap h.symm).elim
    · exact (shift_gap h).elim
    · exact w.donor ((shift_strict i).injective h)
  separate := by
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp
    · omega
    · exact Ne.symm shift_gap
    · rename_i t
      have := (w.span t).trans (w.top t)
      unfold shift
      split <;> omega
    · exact (shift_strict i).injective.ne (w.separate _ _)
  total := by
    intro t ht
    by_cases htop : t = 2*n+1
    · exact Or.inr ⟨Fin.last _,by simp [htop]⟩
    by_cases he : t = i
    · exact Or.inl ⟨Fin.last _,by simp [he]⟩
    let j := if t < i then t else t - 1
    have hj : j < 2*n := by unfold j;split <;> omega
    have hy : t = shift i j := by unfold j shift;split_ifs <;> omega
    rcases w.total j hj with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact Or.inl ⟨v.castSucc,by rw [insertV_cast,← hv];exact hy⟩
    · exact Or.inr ⟨v.castSucc,by rw [insertV_cast,← hv];exact hy⟩
  front := by
    intro a ha b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp at ha ⊢
    · omega
    · subst i; simp [shift]
    · rename_i t
      have := (w.span t).trans (w.top t)
      unfold shift
      split <;> omega
    · exact shift_strict i (w.front _ ha _)
  reverse := by
    intro a b ha hb h
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp at ha hb h ⊢
    · rename_i t
      exact ((Fin.castSucc_lt_last t).not_gt h).elim
    · subst i; simp [shift]
    · exact shift_strict i (w.reverse _ _ ha hb h)
  hidden := by
    intro a ha
    cases a using Fin.lastCases with
    | last =>
      rw [insertV_last] at ha
      obtain ⟨j,hj,hle,hp⟩ := ok.resolve_left ha
      exact ⟨j.castSucc,by simp [hj],by simp,by simp [shift,hle],
        by simp [shift,not_lt.mpr hp];omega⟩
    | cast t =>
      simp only [insertV_cast] at ha
      obtain ⟨j,hj,hle,h₁,h₂⟩ := w.hidden t ha
      exact ⟨j.castSucc,by simp [hj],by simpa,by simpa using shift_strict i h₁,
        by simpa using shift_strict i h₂⟩

theorem extend_slot {x y : Layout n} {j t : ℕ} {hj ht hj' ht'}
    (hs : (extend x j hj hj').s = (extend y t ht ht').s)
    (hp : (extend x j hj hj').p = (extend y t ht ht').p) :
    j = t ∧ x.s = y.s ∧ x.p = y.p := by
  have h : j = t := by simpa [extend] using congrFun hs (Fin.last n)
  subst t
  refine ⟨rfl,funext fun i => (shift_strict j).injective ?_,
    funext fun i => (shift_strict j).injective ?_⟩
  · simpa [extend] using congrFun hs i.castSucc
  · simpa [extend] using congrFun hp i.castSucc

theorem start_block (a : Family n r (fun _ => True)) :
    Family (n+1) r (State (2*n+1)) := by
  obtain ⟨w,_,hp,hi⟩ := a
  refine ⟨fun j => extend (w j) 0 (Nat.zero_le _) (.inl rfl),?_,?_,?_⟩
  · exact fun i => ⟨Fin.last _,by simp [extend],by simp [extend],by simp [extend]⟩
  · intro i j
    simp [extend,hp i j]
  · intro i j h' h''
    exact hi i j (extend_slot h' h'').2.1 (extend_slot h' h'').2.2

theorem next_hidden (a : Family n r (State m)) : Family (n+1) (r*m) (State (m+1)) := by
  obtain ⟨w,hf,hp,hi⟩ := a
  choose j hj using hf
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Fin r × Fin m) = r*m by simp)).symm
  let pos := fun i => (e i).2.val+1
  have bound (i) : pos i ≤ 2*n := by
    have := (hj (e i).1).2.2
    have := (w (e i).1).top (j (e i).1)
    unfold pos
    omega
  have cond (i) : pos i = 0 ∨ ∃ b, (w (e i).1).pivot b ∧
      (w (e i).1).s b < pos i ∧ pos i ≤ (w (e i).1).p b := by
    obtain ⟨hb,hs,ht⟩ := hj (e i).1
    exact Or.inr ⟨_,hb,by rw [hs];unfold pos;omega,by rw [ht];unfold pos;omega⟩
  refine ⟨fun i => extend _ _ (bound i) (cond i),?_,?_,?_⟩
  · intro i
    obtain ⟨hb,hs,ht⟩ := hj (e i).1
    exact ⟨(j (e i).1).castSucc,by simp [extend,hb],
      by simp [extend,hs,shift,pos],
      by simp [extend,ht,shift,pos,show ¬ m < (e i).2.val+1 by omega]⟩
  · intro i j
    simp [extend,hp (e i).1 (e j).1,pos]
  · intro i t h' h''
    obtain ⟨he,hs,ht⟩ := extend_slot h' h''
    exact e.injective (Prod.ext (hi _ _ hs ht) (Fin.ext (Nat.succ.inj he)))

theorem expand_hidden (a : Family n r (fun _ => True)) (m : ℕ) :
    Family (n+1+m) (r * choices n m) (State (2*n+1+m)) := by
  induction m with
  | zero => simpa [choices] using start_block a
  | succ i ih =>
    rw [choices,prod_range_succ,← mul_assoc]
    exact next_hidden ih

theorem seed : Family 0 1 (fun _ => True) := by
  let w : Layout 0 := by
    refine ⟨Fin.elim0,Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_,fun t h => by omega,?_,?_,?_⟩
    all_goals intro x;exact Fin.elim0 x
  exact ⟨fun _ => w,fun _ => trivial,fun _ _ => rfl,fun i j _ _ => Subsingleton.elim i j⟩

end Layers

end TripartitionFibresChallenge
