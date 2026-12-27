module
public import RankedDistance.Join
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

def tighten (M : Grid) (r : ℕ) : Grid :=
  fun i j => if j = r+1 then max (M i r) (M i (r+2) - 1) else M i j

structure stairs (n : ℕ) (M : Grid) : Prop where
  base : ∀ i < n, ∀ j < n, max i j ≤ M i j
  smooth : ∀ i < n, ∀ j, j+1 < n → M i j ≤ M i (j+1) ∧ M i (j+1) ≤ M i j + 1
  initial : ∀ i < n, ∀ l ≤ i, ∀ j, j+1 < n → rise M i j → rise M l j

variable {M : Grid} {r i j k : ℕ}

theorem table_stairs (x : tree X) (y : tree Y) : stairs n (table X Y) where
  base i h j l := by
    obtain ⟨C,v⟩ := combine_exists (x.proper h) y l
    have u : finer (levelAt X i) C := fun U p => ((v.2 _).mp p).1
    have w : finer (levelAt Y j) C := fun U p => ((v.2 _).mp p).2
    have := u.card (x.proper h) v.1
    have := w.card (y.proper l) v.1
    have := (x.1.info h).2.2
    have := (y.1.info l).2.2
    rw [table,v.value]
    omega
  smooth i h j l := by
    obtain ⟨_,_,e⟩ := y.adds l
    rw [table_step x y h l e]
    split <;> omega
  initial i h u v j l p := by
    obtain ⟨a,b,e⟩ := y.adds l
    have t := v.trans_lt h
    unfold rise at *
    rw [table_step x y h l e] at p
    rw [table_step x y t l e]
    split at p
    next z =>
      obtain ⟨U,g,r,s⟩ := z
      have k : splits (levelAt X u) (levelAt Y j) a b :=
        ⟨U,x.finer v h U g,r,s⟩
      simp [k]
    omega

theorem stairs.exclusive (s : stairs n M) (j1 : j+1 < n) (k1 : k+1 < n)
    (g : gap n M j k) : ¬gap n M k j := by
  obtain ⟨i,h,a,b⟩ := g
  rintro ⟨u,v,p,q⟩
  rcases le_total i u with l|l
  · exact b (s.initial u v i l k k1 p)
  exact q (s.initial i h u l j j1 a)

theorem stairs.next (s : stairs n M) (l : r+2 < n) (h : i < n) :
    M i r ≤ M i (r+1) ∧ M i (r+1) ≤ M i r+1 ∧
    M i (r+1) ≤ M i (r+2) ∧ M i (r+2) ≤ M i (r+1)+1 :=
  ⟨(s.smooth i h r (by omega)).1,(s.smooth i h r (by omega)).2,s.smooth i h (r+1) l⟩

theorem stairs.reduce (s : stairs n M) (l : r+2 < n) : stairs n (tighten M r) where
  base i h j g := by
    have := s.base i h r (by omega)
    have := s.base i h (r+2) l
    have := s.base i h j g
    unfold tighten
    split <;> omega
  smooth i h j g := by
    have := s.next l h
    by_cases a : j = r
    · subst j
      simp [tighten,Nat.add_assoc] at *
      omega
    by_cases b : j = r+1
    · subst j
      simp [tighten,Nat.add_assoc] at *
      omega
    simpa only [tighten,ite_eq_right b,ite_eq_right (show j+1 ≠ r+1 by omega)] using
      s.smooth i h j g
  initial i h u v j g := by
    have t := v.trans_lt h
    have z := s.initial i h u v j g
    have := s.next l h
    have := s.next l t
    have t1 := imp_iff_not_or.mp (s.initial i h u v r (by omega))
    have t2 := imp_iff_not_or.mp (s.initial i h u v (r+1) l)
    by_cases a : j = r
    · subst j
      unfold rise at *
      simp [tighten,Nat.add_assoc] at *
      omega
    by_cases b : j = r+1
    · subst j
      unfold rise at *
      simp [tighten,Nat.add_assoc] at *
      omega
    simpa only [rise,tighten,ite_eq_right b,ite_eq_right (show j+1 ≠ r+1 by omega)] using z

end RankedDistance
