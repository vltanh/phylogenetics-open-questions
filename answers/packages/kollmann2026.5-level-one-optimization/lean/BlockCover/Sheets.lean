module

public import BlockCover.Table

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

open Turn
def price (c : Bool) (m n l : ℕ) : ℕ :=
  l + max (m*n*l) (if c then n*l+m else m+n)

structure Tile (m n l : ℕ) where
  i : Fin m
  j : Fin n
  k : Fin l
  turn : Turn

variable {m n l r : ℕ} {c : Bool} {A : Type}

def Sheet (c : Bool) (m n l r : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (f : A → Tile m n l), Fintype.card A = r ∧
    (∀ i j k, ∃ w, (f w).i = i ∧ (f w).j = j ∧ (f w).k = k ∧
      ((f w).turn = a ∨ (f w).turn = b)) ∧
    (∀ i, ∃ w, (f w).i = i ∧ (f w).turn = a) ∧
    (∀ j, ∃ w, (f w).j = j ∧ (f w).turn = b) ∧
    (∀ k, ∃ w, (f w).k = k ∧ ((f w).turn = ha ∨ (f w).turn = hb)) ∧
    (∀ i k, ∃ w, (f w).i = i ∧ (f w).k = k ∧ ((f w).turn = a ∨ (f w).turn = ha)) ∧
    (∀ j k, ∃ w, (f w).j = j ∧ (f w).k = k ∧
      ((f w).turn = b ∨ (f w).turn = hb ∧ c = false))

abbrev Tiles (m n l : ℕ) := Fin l ⊕ (Fin m × Fin n × Fin l)

lemma Sheet.grid (g : Fin m → Fin n → Fin l → Prop) (h : Fin l → Tile m n l)
    (u : ∀ i, ∃ j k, g i j k) (v : ∀ j, ∃ i k, ¬g i j k)
    (w : ∀ k, (h k).k = k ∧ ((h k).turn = ha ∨ (h k).turn = hb))
    (s : ∀ i k, (∃ j, g i j k) ∨ (h k).i = i ∧ (h k).turn = ha)
    (t : ∀ j k, (∃ i, ¬g i j k) ∨ (h k).j = j ∧ (h k).turn = hb ∧ c = false) :
    Sheet c m n l (l + m*n*l) := by
  let f : Tiles m n l → Tile m n l :=
    Sum.elim h (fun p => ⟨p.1,p.2.1,p.2.2,if g p.1 p.2.1 p.2.2 then a else b⟩)
  refine ⟨_,inferInstance,f,by simp [Tiles,mul_assoc],?_,?_,?_,fun k =>
    ⟨Sum.inl k,w k⟩,?_,?_⟩
  · intro i j k
    exact ⟨Sum.inr (i,j,k),rfl,rfl,rfl,by simp [f];tauto⟩
  · intro i
    obtain ⟨j,k,e⟩ := u i
    exact ⟨Sum.inr (i,j,k),rfl,by simp [f,e]⟩
  · intro j
    obtain ⟨i,k,e⟩ := v j
    exact ⟨Sum.inr (i,j,k),rfl,by simp [f,e]⟩
  · intro i k
    rcases s i k with ⟨j,e⟩|⟨z,e⟩
    · exact ⟨Sum.inr (i,j,k),rfl,rfl,Or.inl (by simp [f,e])⟩
    exact ⟨Sum.inl k,z,(w k).1,Or.inr e⟩
  intro j k
  rcases t j k with ⟨i,e⟩|⟨z,e⟩
  · exact ⟨Sum.inr (i,j,k),rfl,rfl,Or.inl (by simp [f,e])⟩
  exact ⟨Sum.inl k,z,(w k).1,Or.inr e⟩

lemma Sheet.thinA (v : 0 < n) (w : 0 < l) :
    Sheet c 1 n l (l+n*l+1) := by
  let j₀ : Fin n := ⟨0,v⟩
  let k₀ : Fin l := ⟨0,w⟩
  let f : (Fin l ⊕ Fin n × Fin l) ⊕ Unit → Tile 1 n l :=
    Sum.elim (Sum.elim (fun k => ⟨0,j₀,k,ha⟩) (fun jk => ⟨0,jk.1,jk.2,b⟩))
      (fun _ => ⟨0,j₀,k₀,a⟩)
  refine ⟨_,inferInstance,f,by simp,fun i j k => ⟨Sum.inl (Sum.inr (j,k)),
    Subsingleton.elim _ _,rfl,rfl,Or.inr rfl⟩,
    fun i => ⟨Sum.inr (),Subsingleton.elim _ _,rfl⟩,fun j =>
      ⟨Sum.inl (Sum.inr (j,k₀)),rfl,rfl⟩,
    fun k => ⟨Sum.inl (Sum.inl k),rfl,Or.inl rfl⟩,fun i k =>
      ⟨Sum.inl (Sum.inl k),Subsingleton.elim _ _,rfl,Or.inr rfl⟩,fun j k =>
      ⟨Sum.inl (Sum.inr (j,k)),rfl,rfl,Or.inl rfl⟩⟩

lemma Sheet.thinB (u : 0 < m) : Sheet c m 1 1 (1+m+1) := by
  let i₀ : Fin m := ⟨0,u⟩
  let f : (Unit ⊕ Fin m) ⊕ Unit → Tile m 1 1 :=
    Sum.elim (Sum.elim (fun _ => ⟨i₀,0,0,ha⟩) (fun i => ⟨i,0,0,a⟩)) (fun _ => ⟨i₀,0,0,b⟩)
  refine ⟨_,inferInstance,f,by simp,fun i j k => ⟨Sum.inl (Sum.inr i),rfl,
    Subsingleton.elim _ _,Subsingleton.elim _ _,Or.inl rfl⟩,
    fun i => ⟨Sum.inl (Sum.inr i),rfl,rfl⟩,fun j =>
      ⟨Sum.inr (),Subsingleton.elim _ _,rfl⟩,
    fun k => ⟨Sum.inl (Sum.inl ()),Subsingleton.elim _ _,Or.inl rfl⟩,fun i k =>
      ⟨Sum.inl (Sum.inr i),rfl,Subsingleton.elim _ _,Or.inl rfl⟩,fun j k =>
      ⟨Sum.inr (),Subsingleton.elim _ _,Subsingleton.elim _ _,Or.inl rfl⟩⟩
lemma Sheet.wide (u : 1 < m) (v : 1 < n) (w : 0 < l) : Sheet c m n l (l+m*n*l) := by
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,u⟩
  let j₀ : Fin n := ⟨0,by omega⟩
  let j₁ : Fin n := ⟨1,v⟩
  let k₀ : Fin l := ⟨0,w⟩
  let g (i : Fin m) (j : Fin n) (_ : Fin l) := i.val = 0 ↔ j.val = 0
  have ea (i k) : ∃ j, g i j k := by
    by_cases d : i.val = 0
    · exact ⟨j₀,by simp [g,d,j₀]⟩
    exact ⟨j₁,by simp [g,d,j₁]⟩
  have eb (j k) : ∃ i, ¬g i j k := by
    by_cases d : j.val = 0
    · exact ⟨i₁,by simp [g,d,i₁]⟩
    exact ⟨i₀,by simp [g,d,i₀]⟩
  refine Sheet.grid g (fun k => ⟨i₀,j₀,k,ha⟩) ?_ ?_ (fun k => ⟨rfl,Or.inl rfl⟩)
    (fun i k => Or.inl (ea i k)) (fun j k => Or.inl (eb j k))
  · intro i
    obtain ⟨j,e⟩ := ea i k₀
    exact ⟨j,k₀,e⟩
  intro j
  obtain ⟨i,e⟩ := eb j k₀
  exact ⟨i,k₀,e⟩

lemma zigzag (u : 1 < m) (w : 1 < l) : ∃ e : Fin l → Fin m, ∀ i, ∃ k, e k ≠ i := by
  let e (k : Fin l) : Fin m := if k.val = 1 then ⟨1,u⟩ else ⟨0,by omega⟩
  refine ⟨e,?_⟩
  intro i
  by_cases d : 0 = i.val
  · exact ⟨⟨1,w⟩,fun r => by have := congrArg Fin.val r;simp [e,← d] at this⟩
  exact ⟨⟨0,by omega⟩,fun r => d (by simpa [e] using congrArg Fin.val r)⟩

lemma Sheet.moveB (u : 1 < m) (w : 1 < l) : Sheet c m 1 l (l+m*1*l) := by
  obtain ⟨e,z⟩ := zigzag u w
  let k₀ : Fin l := ⟨0,by omega⟩
  refine Sheet.grid (fun i _ k => e k ≠ i) (fun k => ⟨e k,0,k,ha⟩)
    (fun i => ⟨0,z i⟩) (fun j => ⟨e k₀,k₀,by simp⟩) (fun k => ⟨rfl,Or.inl rfl⟩)
    (fun i k => ?_) (fun j k => Or.inl ⟨e k,by simp⟩)
  by_cases d : e k = i
  · exact Or.inr ⟨d,rfl⟩
  exact Or.inl ⟨0,d⟩

lemma Sheet.moveA (v : 1 < n) (w : 1 < l) : Sheet false 1 n l (l+1*n*l) := by
  obtain ⟨e,z⟩ := zigzag v w
  let k₀ : Fin l := ⟨0,by omega⟩
  refine Sheet.grid (fun _ j k => e k = j) (fun k => ⟨0,e k,k,hb⟩)
    (fun _ => ⟨e k₀,k₀,rfl⟩) (fun j => ⟨0,z j⟩) (fun k => ⟨rfl,Or.inr rfl⟩)
    (fun i k => Or.inl ⟨e k,rfl⟩) (fun j k => ?_)
  by_cases d : e k = j
  · exact Or.inr ⟨d,rfl,rfl⟩
  exact Or.inl ⟨0,d⟩

lemma Sheet.alternating (w : 1 < l) : Sheet false 1 1 l (l+1*1*l) := by
  refine Sheet.grid (fun _ _ k => k.val = 0)
    (fun k => ⟨0,0,k,if k.val = 0 then hb else ha⟩)
    (fun _ => ⟨0,⟨0,by omega⟩,rfl⟩) (fun _ => ⟨0,⟨1,w⟩,by simp⟩)
    (fun k => ⟨rfl,by simp;tauto⟩) ?_ ?_
  · intro i k
    by_cases d : k.val = 0
    · exact Or.inl ⟨0,d⟩
    exact Or.inr ⟨Subsingleton.elim _ _,by simp [d]⟩
  intro j k
  by_cases d : k.val = 0
  · exact Or.inr ⟨Subsingleton.elim _ _,by simp [d],rfl⟩
  exact Or.inl ⟨0,d⟩

lemma sheet (c : Bool) (u : 0 < m) (v : 0 < n) (w : 0 < l) :
    Sheet c m n l (price c m n l) := by
  by_cases a : m = 1
  · subst m
    by_cases e : c = true ∨ l = 1
    · rw [show price c 1 n l = l+n*l+1 by rcases e with e|e <;>
        cases c <;> simp_all [price] <;> omega]
      exact Sheet.thinA v w
    have y : c = false := by simp at e;exact e.1
    subst c
    have r : 1 < l := by omega
    rw [price,ite_eq_right (by decide),max_eq_left (by nlinarith)]
    by_cases b : n = 1
    · subst n;exact Sheet.alternating r
    exact Sheet.moveA (by omega) r
  by_cases b : n = 1 ∧ l = 1
  · obtain ⟨rfl,rfl⟩ := b
    rw [show price c m 1 1 = 1+m+1 by simp [price];split_ifs <;> omega]
    exact Sheet.thinB u
  have p : 1 < m := by omega
  have r : 1 < n ∨ 1 < l := by omega
  have g : n*l ≥ 2 := by rcases r with r|r <;> nlinarith
  rw [price,max_eq_left (by split <;> nlinarith)]
  by_cases f : n = 1
  · subst n;exact Sheet.moveB p (by omega)
  exact Sheet.wide p (by omega) w

end
end BlockCover
