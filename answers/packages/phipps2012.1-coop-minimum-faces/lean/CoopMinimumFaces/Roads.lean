module

public import CoopMinimumFaces.Painting

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

variable {m i j p a b c d lo hi s t : ℤ} {k l n : ℕ} {S R : Support}
  {D : Table} {h : ℤ → ℕ}

variable {E : Links} {A B : Region} {L L' : Marks} {u v w : ℕ} {r q : Road}
  {f : ℤ → Bool} {P : Family}


theorem changes_append (x : ℕ → Bool) (r q : Road) :
    changes x (r ++ q) = changes x r + changes x q := by
  simp [changes]

theorem changes_xor (x y : ℕ → Bool) (r : Road) :
    changes (fun i => x i ^^ y i) r ≤ changes x r + changes y r := by
  induction r with
  | nil => simp [changes]
  | cons e r ih =>
    suffices (if (x e.1 ^^ y e.1) = (x e.2 ^^ y e.2) then 0 else 1 : ℕ) ≤
        (if x e.1 = x e.2 then 0 else 1) + (if y e.1 = y e.2 then 0 else 1) by
      simp only [changes,List.map_cons,List.sum_cons] at *
      omega
    split_ifs <;> first | omega | grind

theorem Uses.cost (R : Uses E A u v r) (x : ℕ → Bool) :
    (if x u = x v then 0 else 1 : ℕ) ≤ changes x r := by
  induction R with
  | edge => simp [changes]
  | reverse _ ih => simpa [eq_comm] using ih
  | glue _ _ ih jh =>
    rw [changes_append]
    split_ifs at * <;> first | omega | grind

theorem Uses.wider (R : Uses E A u v r) (H : A ⊆ B) : Uses E B u v r := by
  induction R with
  | edge a b e => exact .edge (H a) (H b) e
  | reverse _ ih => exact .reverse ih
  | glue _ _ ih jh => exact .glue ih jh

theorem Uses.congr (R : Uses E A u v r) {x y : ℕ → Bool}
    (H : ∀ z ∈ A, x z = y z) : changes x r = changes y r := by
  induction R with
  | edge a b _ => simp [changes,H _ a,H _ b]
  | reverse _ ih => exact ih
  | glue _ _ ih jh => simp [changes_append,ih,jh]

theorem Uses.ends (R : Uses E A u v r) : u ∈ A ∧ v ∈ A := by
  induction R with
  | edge a b e => exact ⟨a,b⟩
  | reverse _ ih => exact ih.symm
  | glue _ _ ih jh => exact ⟨ih.1,jh.2⟩

def joinAt (m : ℤ) (S : Support) (h : ℤ → ℕ) (P : Family) : Family :=
  fun a b => if Chosen S h a b then P a (m+1) ++ P b (m+1) else P a b

theorem joined_use (H : Cap m S D h) (labels : ∀ z, 0 ≤ z → z ≤ m → L' z = L z)
    (route : ∀ ⦃a b⦄, Expose m S h a b → Uses E A (L' a) (L' b) (P a b))
    (ab : S a b) :
    Uses E A (L a) (L b) (joinAt m S h P a b) := by
  obtain ⟨au,ba,bm,_⟩ := H.support ab
  rw [← labels a au (by omega),← labels b (by omega) bm]
  unfold joinAt
  split
  · rename_i chosen
    have r := route (a := a) (b := m+1) (.inr ⟨⟨b,.inl chosen⟩,rfl⟩)
    have s := route (a := b) (b := m+1) (.inr ⟨⟨a,.inr chosen⟩,rfl⟩)
    exact r.glue s.reverse
  · rename_i h'
    exact route (.inl ⟨ab,h'⟩)

theorem joined_cost {x : ℕ → Bool} (fit : Fits (Expose m S h) f P x) (ab : S a b) :
    changes x (joinAt m S h P a b) = spread m S h f a b := by
  unfold joinAt spread
  split
  · rename_i chosen
    rw [changes_append, fit (.inr ⟨⟨b,.inl chosen⟩,rfl⟩),
      fit (.inr ⟨⟨a,.inr chosen⟩,rfl⟩)]
    simp [switch,eq_comm]
  · rename_i h'
    exact fit (.inl ⟨ab,h'⟩)

theorem Cap.collapse (H : Cap m S D h) (labels : ∀ z, 0 ≤ z → z ≤ m → L' z = L z)
    (child : Tight E A (m+1) L' (Expose m S h)) : Tight E A m L S := by
  obtain ⟨Q,route,lifts⟩ := child
  refine ⟨joinAt m S h Q,fun _ _ e => joined_use H labels route e,?_⟩
  intro f color
  obtain ⟨a,b,ha,hb,trace,split⟩ := H.two_bands color
  obtain ⟨x,hx,fit⟩ := lifts _ ha
  obtain ⟨y,hy,fit'⟩ := lifts _ hb
  let z := fun i => x i ^^ y i
  have agrees : Traces m L f z := by
    intro t ut tm
    rw [trace t ut tm,← labels _ ut tm]
    exact congrArg₂ (· ^^ ·) (hx t ut (by omega)) (hy t ut (by omega))
  refine ⟨z,agrees,?_⟩
  intro i j e
  apply le_antisymm
  · refine (changes_xor x y _).trans ?_
    rw [joined_cost fit e,joined_cost fit' e,split i j e]
  · have key := (joined_use H labels route e).cost z
    obtain ⟨u,ij,v,_⟩ := H.support e
    rw [agrees i u (by omega),agrees j (by omega) v] at key
    exact key

theorem Cap.bound_exposed (H : Cap m S D h) : Bounded (m+1) (Expose m S h) := by
  intro a b e
  rcases e with ⟨e,_⟩|⟨⟨c,e|e⟩,rfl⟩
  · have := H.support e
    omega
  · have := H.support e.1
    omega
  · have := H.support e.1
    omega

end Filling

end
end CoopMinimumFaces
