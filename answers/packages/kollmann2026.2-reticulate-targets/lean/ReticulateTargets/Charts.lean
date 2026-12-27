module

public import ReticulateTargets.Table

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Kind

variable {m n l r : ℕ} {A : Type}

structure Cell (m n l : ℕ) where
  i : Fin m
  j : Fin n
  k : Fin l
  kind : Kind

def Draw (m n l r : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (f : A → Cell m n l), Fintype.card A = r ∧
    (∀ i j k, (∃ a, f a = ⟨i,j,k,regular⟩) ∨
      ((∃ a, f a = ⟨i,j,k,left⟩) ∧ ∃ a, f a = ⟨i,j,k,right⟩)) ∧
    (∀ i k, ∃ a j, f a = ⟨i,j,k,left⟩) ∧
    (∀ j k, ∃ a i, f a = ⟨i,j,k,right⟩) ∧
    (∀ i j, ∃ a k, f a = ⟨i,j,k,regular⟩)

def Cell.flip (a : Cell m n l) : Cell n m l :=
  ⟨a.j,a.i,a.k,match a.kind with | regular => regular | left => right | right => left⟩

lemma Draw.symm (d : Draw m n l r) : Draw n m l r := by
  obtain ⟨A,a,f,q,t,u,v,w⟩ := d
  refine ⟨A,a,Cell.flip ∘ f,q,?_,?_,?_,?_⟩
  · intro j i k
    rcases t i j k with ⟨x,s⟩|⟨⟨x,s⟩,⟨y,p⟩⟩
    · exact Or.inl ⟨x,congrArg Cell.flip s⟩
    exact Or.inr ⟨⟨y,congrArg Cell.flip p⟩,x,congrArg Cell.flip s⟩
  · intro j k
    obtain ⟨x,i,e⟩ := v j k
    exact ⟨x,i,congrArg Cell.flip e⟩
  · intro i k
    obtain ⟨x,j,e⟩ := u i k
    exact ⟨x,j,congrArg Cell.flip e⟩
  intro j i
  obtain ⟨x,k,e⟩ := w i j
  exact ⟨x,k,congrArg Cell.flip e⟩

abbrev Pairs (m n l : ℕ) :=
  ((Fin m × Fin n) ⊕ (Fin m × Fin l) ⊕ (Fin n × Fin l))

lemma draw_boundary (a : 0 < m) (b : 0 < n) (e : 0 < l)
    (h : l = 1 ∨ m = 1 ∧ n = 1) :
    Draw m n l (m*n + (m*l + n*l)) := by
  let iz : Fin m := ⟨0,a⟩
  let jz : Fin n := ⟨0,b⟩
  let kz : Fin l := ⟨0,e⟩
  let f : Pairs m n l → Cell m n l :=
    Sum.elim (fun ij => ⟨ij.1,ij.2,kz,regular⟩)
      (Sum.elim (fun ik => ⟨ik.1,jz,ik.2,left⟩) (fun jk => ⟨iz,jk.1,jk.2,right⟩))
  refine ⟨_,inferInstance,f,by simp [Pairs],?_,fun i k =>
    ⟨Sum.inr (Sum.inl (i,k)),_,rfl⟩,fun j k =>
    ⟨Sum.inr (Sum.inr (j,k)),_,rfl⟩,fun i j => ⟨Sum.inl (i,j),_,rfl⟩⟩
  intro i j k
  rcases h with h|⟨p,q⟩
  · have eq : k = kz := Fin.ext (by omega)
    subst k
    exact Or.inl ⟨Sum.inl (i,j),rfl⟩
  have eq : i = iz := Fin.ext (by omega)
  have eq' : j = jz := Fin.ext (by omega)
  subst i j
  exact Or.inr ⟨⟨Sum.inr (Sum.inl (iz,k)),rfl⟩,Sum.inr (Sum.inr (jz,k)),rfl⟩

lemma shifted (h : n ≤ m) (a : 1 < m) (e : 1 < l) :
    ∃ w : Fin l → Fin n → Fin m, (∀ k, Function.Injective (w k)) ∧
      ∀ i j, ∃ k, w k j ≠ i := by
  let rot (i : Fin m) : Fin m :=
    if h : i.val + 1 < m then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
  have inj : Function.Injective rot := by
    intro i j q
    unfold rot at q
    split at q <;> split at q <;> apply Fin.ext <;> simp only [Fin.mk.injEq] at q <;> omega
  have free (i) : rot i ≠ i := by
    unfold rot
    split <;> intro q <;> have e := congrArg Fin.val q <;> dsimp at e <;> omega
  let emb (j : Fin n) : Fin m := Fin.castLE h j
  have ie : Function.Injective emb := fun _ _ q => Fin.ext (congrArg (Fin.val (n := m)) q)
  let w (k : Fin l) (j : Fin n) := if k.val = 0 then emb j else rot (emb j)
  refine ⟨w,?_,?_⟩
  · intro k i j q
    by_cases f : k.val = 0
    · exact ie (by simpa [w,f] using q)
    exact ie (inj (by simpa [w,f] using q))
  intro i j
  by_cases f : emb j = i
  · subst i
    exact ⟨⟨1,e⟩,by simpa [w] using free (emb j)⟩
  exact ⟨⟨0,by omega⟩,by simpa [w] using f⟩

abbrev GridRows (m n l : ℕ) :=
  (Fin m × Fin n × Fin l) ⊕ (Fin m × Fin l)

lemma draw_layers (h : n ≤ m) (a : 1 < m) (b : 0 < n) (e : 1 < l) :
    Draw m n l (m*(n*l)+m*l) := by
  obtain ⟨w,inj,shift⟩ := shifted h a e
  have : Nonempty (Fin n) := ⟨⟨0,b⟩⟩
  let g k := Function.invFun (w k)
  have fix k j : g k (w k j) = j := Function.leftInverse_invFun (inj k) j
  let f : GridRows m n l → Cell m n l :=
    Sum.elim (fun p => ⟨p.1,p.2.1,p.2.2,if w p.2.2 p.2.1 = p.1 then right else regular⟩)
      (fun p => ⟨p.1,g p.2 p.1,p.2,left⟩)
  refine ⟨_,inferInstance,f,by simp [GridRows],?_,fun i k => ⟨Sum.inr (i,k),_,rfl⟩,?_,?_⟩
  · intro i j k
    by_cases c : w k j = i
    · subst i
      exact Or.inr ⟨⟨Sum.inr (w k j,k),by simp [f,fix]⟩,
        Sum.inl (w k j,j,k),by simp [f]⟩
    exact Or.inl ⟨Sum.inl (i,j,k),by simp [f,c]⟩
  · intro j k
    exact ⟨Sum.inl (w k j,j,k),w k j,by simp [f]⟩
  intro i j
  obtain ⟨k,c⟩ := shift i j
  exact ⟨Sum.inl (i,j,k),k,by simp [f,c]⟩

lemma grid_draw (a : 0 < m) (b : 0 < n) (e : 0 < l) : Draw m n l (GridValue m n l) := by
  by_cases one : l = 1
  · have q : GridValue m n l = m*n + (m*l + n*l) := by
      simp [GridValue,one];omega
    rw [q]
    exact draw_boundary a b e (Or.inl one)
  by_cases thin : m = 1 ∧ n = 1
  · rw [show GridValue m n l = m*n + (m*l + n*l) by
      simp [GridValue,one,thin.1,thin.2];omega]
    exact draw_boundary a b e (Or.inr thin)
  rcases le_total n m with h|h
  · rw [show GridValue m n l = m*(n*l)+m*l by
      simp [GridValue,one,thin,max_eq_left h];ring]
    exact draw_layers h (by omega) b (by omega)
  rw [show GridValue m n l = n*(m*l)+n*l by
    simp [GridValue,one,thin,max_eq_right h];ring]
  exact (draw_layers h (by omega) a (by omega)).symm

end
end ReticulateTargets
