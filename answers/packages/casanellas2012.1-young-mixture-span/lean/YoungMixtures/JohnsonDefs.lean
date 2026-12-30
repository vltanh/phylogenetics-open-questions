import YoungMixtures.Defs

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

abbrev State (α : Type) := {s : Finset α // s.card = 2}

section States
variable {α : Type} [Fintype α]

def statePerm (g : Equiv.Perm α) : Equiv.Perm (State α) where
  toFun s := ⟨s.val.map g.toEmbedding,by simpa using s.property⟩
  invFun s := ⟨s.val.map g.symm.toEmbedding,by simpa using s.property⟩
  left_inv s := by
    apply Subtype.ext
    ext a
    simp
  right_inv s := by
    apply Subtype.ext
    ext a
    simp

def statePermHom : Equiv.Perm α →* Equiv.Perm (State α) where
  toFun := statePerm
  map_one' := by ext s a; simp [statePerm, Equiv.Perm.one_def]
  map_mul' g h := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    change s.val.map (g * h).toEmbedding = (s.val.map h.toEmbedding).map g.toEmbedding
    rw [Finset.map_map]
    rfl

def group : Subgroup (Equiv.Perm (State α)) := statePermHom.range

def overlap (a b : State α) : Fin 3 :=
  ⟨(a.val ∩ b.val).card, by
    have h : (a.val ∩ b.val).card ≤ a.val.card := Finset.card_le_card Finset.inter_subset_left
    have ha := a.property
    omega⟩

end States

abbrev Ground (q : ℕ) := Fin 6 ⊕ Fin q
abbrev JState (q : ℕ) := State (Ground q)

def edge (q : ℕ) (a b : Fin 6) (h : a ≠ b) : JState q :=
  ⟨{Sum.inl a,Sum.inl b},Finset.card_pair (by simpa using h)⟩

instance jStateNonempty (q : ℕ) : Nonempty (JState q) := ⟨edge q 0 1 (by decide)⟩

/-- All sixteen ordered three-edge incidence types, on six ground symbols. -/
def representative (q : ℕ) : Fin 16 → Fin 3 → JState q :=
  ![![edge q 0 1 (by decide), edge q 0 1 (by decide), edge q 0 1 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 1 (by decide), edge q 0 2 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 1 (by decide), edge q 2 3 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 0 1 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 0 2 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 0 3 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 1 2 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 1 3 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 2 3 (by decide)],
    ![edge q 0 1 (by decide), edge q 0 2 (by decide), edge q 3 4 (by decide)],
    ![edge q 0 1 (by decide), edge q 2 3 (by decide), edge q 0 1 (by decide)],
    ![edge q 0 1 (by decide), edge q 2 3 (by decide), edge q 0 2 (by decide)],
    ![edge q 0 1 (by decide), edge q 2 3 (by decide), edge q 0 4 (by decide)],
    ![edge q 0 1 (by decide), edge q 2 3 (by decide), edge q 2 3 (by decide)],
    ![edge q 0 1 (by decide), edge q 2 3 (by decide), edge q 2 4 (by decide)],
    ![edge q 0 1 (by decide), edge q 2 3 (by decide), edge q 4 5 (by decide)]]

/-- The eight-term relation in representative order. -/
def weights : Fin 16 → ℤ := ![0,0,0,0,0,0,-1,1,1,-1,0,1,-1,0,-1,1]

section Relation
variable {K : Type} [Field K]

/-- The complete additional linear equation, on eight of the sixteen orbits. -/
def relation (q : ℕ) : Tensor (JState q) (Fin 3) K →ₗ[K] K where
  toFun f := ∑ r, (weights r : K) * f (representative q r)
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp [Finset.mul_sum,mul_left_comm,mul_assoc]

end Relation

end YoungMixtures.Johnson
