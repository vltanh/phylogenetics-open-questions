module

public import GTRQuarnets.Spanning
import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {Y I J : Type}

namespace View

variable {v w : View Y} {a b c x y : Y}

def sector (v : View Y) (x : Y) : Set Y := {t | v.same x t}

def crowd (v : View Y) (x a b c : Y) : Prop :=
  (v.same x a ∧ v.same x b) ∨ (v.same x a ∧ v.same x c) ∨ (v.same x b ∧ v.same x c)

theorem crowd_ne {a b c x y : Y} (h : v.crowd x a b c) (g : w.crowd y a b c) :
    ∃ z, v.same x z ∧ w.same y z := by
  rcases h with h | h | h <;> rcases g with g | g | g
  · exact ⟨a,h.1,g.1⟩
  · exact ⟨a,h.1,g.1⟩
  · exact ⟨b,h.2,g.1⟩
  · exact ⟨a,h.1,g.1⟩
  · exact ⟨a,h.1,g.1⟩
  · exact ⟨c,h.2,g.2⟩
  · exact ⟨b,h.1,g.2⟩
  · exact ⟨c,h.2,g.2⟩
  · exact ⟨b,h.1,g.1⟩

theorem crowded (h : ¬v.three a b c) : ∃ x, v.crowd x a b c := by
  by_cases ab : v.same a b
  · exact ⟨a,.inl ⟨v.equiv.refl _,ab⟩⟩
  by_cases ac : v.same a c
  · exact ⟨a,.inr (.inl ⟨v.equiv.refl _,ac⟩)⟩
  have bc : v.same b c := by
    by_contra bc
    exact h ⟨ab, ac, bc⟩
  exact ⟨b,.inr (.inr ⟨v.equiv.refl _,bc⟩)⟩

theorem outside_two (v : View Y) (x y : Y) : ∃ z, ¬v.same x z ∧ ¬v.same y z := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := v.branching
  by_cases xa : v.same x a
  · rcases v.choose_pair bc y with yb | yc
    · exact ⟨b,fun e => ab ((v.near xa).1 e),yb⟩
    · exact ⟨c,fun e => ac ((v.near xa).1 e),yc⟩
  by_cases ya : v.same y a
  · rcases v.choose_pair bc x with xb | xc
    · exact ⟨b,xb,fun e => ab ((v.near ya).1 e)⟩
    · exact ⟨c,xc,fun e => ac ((v.near ya).1 e)⟩
  exact ⟨a,xa,ya⟩

theorem strict_sector {u : Y}
    (opp : ∀ z, v.same x z ↔ ¬ w.same u z)
    (h : v.crowd x a b c) (g : w.crowd y a b c) :
    w.sector y ⊂ v.sector x := by
  obtain ⟨z,xz,yz⟩ := crowd_ne h g
  have uy : ¬w.same u y := fun e => (opp z).mp xz (w.equiv.trans e yz)
  constructor
  · intro s ys
    exact (opp s).2 (fun us => uy (w.equiv.trans us (w.equiv.symm ys)))
  · intro incl
    obtain ⟨s,us,ys⟩ := outside_two w u y
    exact ys (incl ((opp s).2 us))

end View

namespace Skeleton

variable (G : Skeleton Y I)

theorem opposite {i : I} {x a b c : Y} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (g : (G.view i).crowd x a b c) :
    ∃ j u, ∀ z, (G.view i).same x z ↔ ¬(G.view j).same u z := by
  have aux (s t : Y) (st : s ≠ t) (hs : (G.view i).same x s) (ht : (G.view i).same x t) :
      ∃ j u, ∀ z, (G.view i).same x z ↔ ¬(G.view j).same u z := by
    obtain ⟨j,u,opp⟩ := G.step i s t st (((G.view i).near hs).mp ht)
    exact ⟨j,u,fun z => ((G.view i).near hs).trans (opp z)⟩
  rcases g with h | h | h
  · exact aux a b ab h.1 h.2
  · exact aux a c ac h.1 h.2
  · exact aux b c bc h.1 h.2

theorem median [Finite Y] {a b c : Y} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ i, (G.view i).three a b c := by
  classical
  by_contra! none
  let P : ℕ → Prop := fun n => ∃ i x, (G.view i).crowd x a b c ∧
    ((G.view i).sector x).ncard = n
  have ex : ∃ n, P n := by
    obtain ⟨i⟩ := G.internal
    obtain ⟨x,crowd⟩ := View.crowded (none i)
    exact ⟨_,i,x,crowd,rfl⟩
  obtain ⟨i,x,crowd,eq⟩ := Nat.find_spec ex
  obtain ⟨j,u,opp⟩ := G.opposite ab ac bc crowd
  obtain ⟨y,other⟩ := View.crowded (none j)
  have lt := Set.ncard_lt_ncard (View.strict_sector opp crowd other)
  rw [eq] at lt
  exact Nat.find_min ex lt ⟨j,y,other,rfl⟩

theorem unique {i j : I} (same : ∀ x y, (G.view i).same x y ↔ (G.view j).same x y) :
    i = j := by
  by_contra ne
  obtain ⟨x,y,all⟩ := G.faces i j ne
  obtain ⟨z,xz,yz⟩ := View.outside_two (G.view i) x y
  exact (all z).elim xz (fun e => yz ((same y z).2 e))

end Skeleton

end GTRQuarnets
