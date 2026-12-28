module

public import SparseMasn.Traces

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

variable {T U T' U' : Tree n}

theorem SameTree.refl (T : Tree n) : SameTree T T := by
  induction T with
  | empty => exact .empty
  | leaf i => exact .leaf i
  | join _ _ ih jh => exact .join ih jh

theorem SameTree.nonempty (p : SameTree T U) (ne : T ≠ .empty) : U ≠ .empty := by
  intro t
  subst U
  cases p
  contradiction

theorem SameTree.count (p : SameTree T U) : T.leafCount = U.leafCount := by
  induction p <;> simp_all [Tree.leafCount]; omega

@[simp] theorem Tree.empty_left : Tree.combine .empty T = T := by cases T <;> rfl
@[simp] theorem Tree.empty_right : Tree.combine T .empty = T := by cases T <;> rfl

theorem Tree.combine_of_ne (ht : T ≠ .empty) (hu : U ≠ .empty) :
    T.combine U = .join T U := by cases T <;> cases U <;> simp_all [Tree.combine]

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}

variable {p p' : Fin v → Fin v} {A B : Set (Fin v)} {T U : Tree n}
    {k : Finset (Fin n)} {i j : Fin n} {z : Fin v} {τ : Option (Fin v)}


def Branch (N : Network n v) (p : Fin v → Fin v) (k : Finset (Fin n))
    (τ : Option (Fin v)) (r : ℕ) (x a : Fin v) : Tree n :=
  if p a = x then N.switched p k τ r a else .empty

variable {r : ℕ}

theorem sw_leaf (e : N.label x = some i) (t : some x ≠ τ) :
    N.switched p k τ (r+1) x = if i ∈ k then .leaf i else .empty := by
  simp [switched,t,e]

theorem sw_one (d : N.Valid) (ch : N.children x = [a]) (t : some x ≠ τ) :
    N.switched p k τ (r+1) x = N.Branch p k τ r x a := by
  have e := no_label d (show N.Edge x a by simp [Edge,ch])
  by_cases v : p a = x <;> simp [switched,t,ch,e,Branch,v]

theorem sw_two (d : N.Valid) (ch : N.children x = [a,b]) (t : some x ≠ τ) :
    N.switched p k τ (r+1) x = (N.Branch p k τ r x a).combine (N.Branch p k τ r x b) := by
  have e := no_label d (show N.Edge x a by simp [Edge,ch])
  by_cases v : p a = x <;> by_cases w : p b = x <;> simp [switched,t,ch,e,Branch,v,w]

def Found (N : Network n v) (p : Fin v → Fin v) (τ : Option (Fin v))
    (x : Fin v) (T : Tree n) : Prop :=
  ∃ A, N.Trace p x T A ∧ Avoids τ A

theorem Found.empty : N.Found p τ x .empty := ⟨∅,.empty _,by simp [Avoids]⟩

theorem Found.extend (found : N.Found p τ a T) (e : N.Selected p x a)
    (k : some x ≠ τ) : N.Found p τ x T := by
  by_cases ne : T = .empty
  · subst T
    exact .empty
  obtain ⟨A,h,u⟩ := found
  exact ⟨_,.step e ne h,by simpa [Avoids] using And.intro k u⟩

theorem step_found (d : N.Valid) : N.Found p τ x (N.switched p k τ r x) := by
  induction r generalizing x with
  | zero => exact .empty
  | succ r ih =>
    by_cases t : some x = τ
    · rw [switched, ite_eq_left t]
      exact .empty
    have branch : ∀ a, N.Edge x a → N.Found p τ x (N.Branch p k τ r x a) := by
      intro a e
      unfold Branch
      split
      · exact (@ih a).extend ⟨e,by assumption⟩ t
      · exact .empty
    rcases children_cases d x with h|⟨a,h⟩|⟨a,b,h,ne⟩
    · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ((d.2.2.2.2.2.1 x).mpr h)
      rw [sw_leaf hi t]
      split
      · exact ⟨_,.leaf hi,by simp [Avoids,t]⟩
      · exact .empty
    · rw [sw_one d h t]
      exact branch a (by simp [Edge,h])
    · rw [sw_two d h t]
      by_cases za : N.Branch p k τ r x a = .empty
      · rw [za,Tree.empty_left]
        exact branch b (by simp [Edge,h])
      by_cases zb : N.Branch p k τ r x b = .empty
      · rw [zb,Tree.empty_right]
        exact branch a (by simp [Edge,h])
      have fa : p a = x := by by_contra bad; simp [Branch,bad] at za
      have fb : p b = x := by by_contra bad; simp [Branch,bad] at zb
      rw [Tree.combine_of_ne za zb]
      simp only [Branch,ite_eq_left fa,ite_eq_left fb] at za zb ⊢
      obtain ⟨A,u,ua⟩ := @ih a
      obtain ⟨B,v,vb⟩ := @ih b
      refine ⟨_,.fork ⟨by simp [Edge,h],fa⟩ ⟨by simp [Edge,h],fb⟩ ne za zb u v,?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl|j|j
      · exact t
      · exact ua _ j
      · exact vb _ j

theorem Displays.found (d : N.Valid) (z : N.Displays x τ T) :
    ∃ p, N.Choice p ∧ N.Found p τ x T := by
  obtain ⟨p,h,k,s⟩ := z
  obtain ⟨A,u,j⟩ := step_found (p := p) (τ := τ) (x := x) (r := v) (k := k) d
  exact ⟨p,h,A,u.permute s,j⟩

theorem switched_none (d : N.Valid) (none : ∀ y, N.Sees p x y →
    ∀ i, N.label y = some i → i ∉ k) : N.switched p k τ r x = .empty := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    by_cases t : some x = τ
    · rw [switched,ite_eq_left t]
    have branch : ∀ a, N.Edge x a → N.Branch p k τ r x a = .empty := by
      intro a e
      unfold Branch
      split
      · rename_i z
        exact ih (fun y h => none y ((Reaches.edge
          (show N.Selected p x a from ⟨e,z⟩)).trans h))
      · rfl
    rcases children_cases d x with h|⟨a,h⟩|⟨a,b,h,ne⟩
    · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ((d.2.2.2.2.2.1 x).mpr h)
      rw [sw_leaf hi t,ite_eq_right (none x (.refl _) i hi)]
    · rw [sw_one d h t,branch a (by simp [Edge,h])]
    · rw [sw_two d h t,branch a (by simp [Edge,h]),branch b (by simp [Edge,h]),
        Tree.empty_left]

end Network

end SparseMasn
