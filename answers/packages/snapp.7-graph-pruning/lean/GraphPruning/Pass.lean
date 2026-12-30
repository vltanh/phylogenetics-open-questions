module

public import GraphPruning.Defs

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

variable {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) (z : ↥(detached g) → Bool)

theorem rises (v p : Fin n) (f : Bool → Bool) (h : parentRule g z v = some (p,f)) : v < p := by
  have a := g.ordered v
  unfold parentRule at h
  cases he : g.gate v with
  | root r => simp [he] at h
  | copy j =>
    simp only [he, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simpa only [he] using a
  | select j k favored =>
    simp only [he, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rw [he] at a
    exact a.1

theorem settled (k : ℕ) (v : Fin n) (b : Bool) (hv : v.val ≤ k) :
    message g obs z (k+1) v b = message g obs z k v b := by
  induction k generalizing v b with
  | zero =>
    rw [message, message]
    convert mul_one (localEvidence g obs z v b) using 2
    apply prod_eq_one
    intro c _
    cases h : parentRule g z c with
    | none => rfl
    | some pf =>
      obtain ⟨p,f⟩ := pf
      have := rises g z c p f h
      simp [show p ≠ v by omega]
  | succ k ih =>
    rw [message, message]
    congr 1
    apply prod_congr rfl
    intro c _
    cases h : parentRule g z c with
    | none => rfl
    | some pf =>
      obtain ⟨p,f⟩ := pf
      have := rises g z c p f h
      by_cases hp : p = v
      · simp only [ite_eq_left hp]
        exact ih c (f b) (by omega)
      · simp [hp]

def feed (v c : Fin n) (b : Bool) : ℝ :=
  match parentRule g z c with
  | none => 1
  | some (p,f) => if p = v then message g obs z n c (f b) else 1

theorem recursion (v : Fin n) (b : Bool) :
    message g obs z n v b = localEvidence g obs z v b * ∏ c, feed g obs z v c b := by
  rw [← settled g obs z n v b v.isLt.le, message]
  rfl

def sourceBias (v : Fin n) : ℝ :=
  match g.gate v with
  | .root p => p
  | _ => 0

def weightAt (x : Fin n → Bool) (v : Fin n) (b : Bool) : ℝ :=
  match parentRule g z v with
  | none => bern (sourceBias g v) b
  | some (p,f) => evidenceWeight (b = f (x p))

/-- The factor at a vertex just before eliminating index k. -/
def front (k : ℕ) (x : Fin n → Bool) (v : Fin n) : ℝ :=
  if v.val < k then
    match parentRule g z v with
    | none => meanBit (sourceBias g v) (message g obs z n v)
    | some (p,f) => if p.val < k then 1 else message g obs z n v (f (x p))
  else localEvidence g obs z v (x v) * weightAt g z x v (x v)

theorem split_at (v c : Fin n) (x : Fin n → Bool) :
    front g obs z v.val x c =
      (if c = v then 1 else front g obs z (v.val + 1) x c) *
      (if c = v then localEvidence g obs z c (x c) * weightAt g z x c (x c) else 1) *
      feed g obs z v c (x v) := by
  by_cases he : c = v
  · subst c
    have hn : feed g obs z v v (x v) = 1 := by
      unfold feed
      cases h : parentRule g z v with
      | none => rfl
      | some pf =>
        obtain ⟨p,f⟩ := pf
        simp [(rises g z v p f h).ne']
    simp [hn,front]
  rw [ite_eq_right he, ite_eq_right he, mul_one]
  by_cases hc : c.val < v.val
  · unfold front feed
    rw [ite_eq_left hc, ite_eq_left (by omega : c.val < v.val + 1)]
    cases h : parentRule g z c with
    | none => simp
    | some pf =>
      obtain ⟨p,f⟩ := pf
      by_cases hp : p = v
      · subst p; simp
      · simp [hp, show (p.val < v.val+1) ↔ (p.val < v.val) by omega]
  · have hn : feed g obs z v c (x v) = 1 := by
      unfold feed
      cases h : parentRule g z c with
      | none => rfl
      | some pf =>
        obtain ⟨p,f⟩ := pf
        have := rises g z c p f h
        simp [show p ≠ v by omega]
    simp only [hn, mul_one, front, ite_eq_right hc, ite_eq_right (show ¬c.val < v.val+1 by omega)]

def rest (v : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ c, if c = v then 1 else front g obs z (v.val + 1) x c

theorem before (v : Fin n) (x : Fin n → Bool) :
    ∏ c, front g obs z v.val x c =
      rest g obs z v x * (message g obs z n v (x v) * weightAt g z x v (x v)) := by
  simp_rw [split_at g obs z v _ x, prod_mul_distrib, Fintype.prod_ite_eq', recursion g obs z v]
  unfold rest
  ring

theorem after (v : Fin n) (x : Fin n → Bool) :
    ∏ c, front g obs z (v.val + 1) x c =
      rest g obs z v x * front g obs z (v.val + 1) x v := by
  unfold rest
  rw [← Fintype.prod_ite_eq' v (front g obs z (v.val+1) x), ← prod_mul_distrib]
  apply prod_congr rfl
  intro c _
  by_cases he : c = v <;> simp [he]

def toggle (v : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun c => if c = v then !(x c) else x c

theorem involutive_toggle (v : Fin n) : Function.Involutive (toggle v) := by
  intro x
  funext c
  by_cases he : c = v <;> simp [toggle,he]

theorem same_weight (v c : Fin n) (x : Fin n → Bool) (b : Bool) (hle : v ≤ c) :
    weightAt g z (toggle v x) c b = weightAt g z x c b := by
  unfold weightAt
  cases h : parentRule g z c with
  | none => rfl
  | some pf =>
    obtain ⟨p,f⟩ := pf
    have := rises g z c p f h
    simp [toggle,show p ≠ v by omega]

theorem same_rest (v : Fin n) (x : Fin n → Bool) :
    rest g obs z v (toggle v x) = rest g obs z v x := by
  apply prod_congr rfl
  intro c _
  by_cases he : c = v
  · simp [he]
  simp only [ite_eq_right he,front]
  split
  · cases parentRule g z c with
    | none => rfl
    | some pf =>
      obtain ⟨p,f⟩ := pf
      by_cases hp : p = v
      · subst p; simp
      · simp [toggle,hp]
  · have h : toggle v x c = x c := by simp [toggle,he]
    rw [h, same_weight g z v c x _ (by omega)]

end GraphPruning.Proof
