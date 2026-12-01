import MSTCertificates.Defs

namespace MSTCertificates

/-- Literal insertion/deletion scripts. A substitution can be performed as one
deletion and one insertion, so its cost is two in this model. -/
inductive EditWalk {α : Type*} : List α → List α → ℕ → Prop where
  | refl (s : List α) : EditWalk s s 0
  | erase (u : List α) (a : α) (v : List α) : EditWalk (u ++ a :: v) (u ++ v) 1
  | insert (u : List α) (a : α) (v : List α) : EditWalk (u ++ v) (u ++ a :: v) 1
  | trans {s t u : List α} {m n : ℕ} :
      EditWalk s t m → EditWalk t u n → EditWalk s u (m + n)

theorem EditWalk.reverse {α : Type*} {s t : List α} {n : ℕ}
    (h : EditWalk s t n) : EditWalk t s n := by
  induction h with
  | refl s => exact EditWalk.refl s
  | erase u a v => exact EditWalk.insert u a v
  | insert u a v => exact EditWalk.erase u a v
  | trans _ _ ih₁ ih₂ => simpa [Nat.add_comm] using EditWalk.trans ih₂ ih₁

theorem EditWalk.to_empty {α : Type*} (s : List α) : EditWalk s [] s.length := by
  induction s with
  | nil => exact EditWalk.refl []
  | cons a s ih =>
      have h : EditWalk (a :: s) s 1 := by simpa using EditWalk.erase [] a s
      simpa [List.length_cons, Nat.add_comm] using EditWalk.trans h ih

theorem edit_connected {α : Type*} (s t : List α) : ∃ n, EditWalk s t n :=
  ⟨s.length + t.length, EditWalk.trans (EditWalk.to_empty s) (EditWalk.to_empty t).reverse⟩

noncomputable def editNatDistance {α : Type*} (s t : List α) : ℕ := by
  classical
  exact Nat.find (edit_connected s t)

noncomputable def editDistance {α : Type*} (s t : List α) : ℝ := editNatDistance s t

def signedCount {α : Type*} [DecidableEq α] (a : α) (s : List α) : ℤ :=
  (s.map (fun b => if b = a then (1 : ℤ) else -1)).sum

def leafLength (m : ℕ) (a b : ℕ) : StarLeaf m → ℕ
  | .inl _ => a
  | .inr _ => b

def homopolymerWord (m : ℕ) (a b : ℕ) : StarPoint m → List (StarLeaf m)
  | none => []
  | some x => List.replicate (leafLength m a b x) x

end MSTCertificates
