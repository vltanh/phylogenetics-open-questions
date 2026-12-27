module

public import SignedParsimony.Pairs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def meetBits (x y : Assignment) : Assignment := fun v => x v && y v

def joinBits (x y : Assignment) : Assignment := fun v => x v || y v

def margin (x y : Assignment) (f : Assignment → ℤ) : ℤ :=
  f x + f y - (f (meetBits x y) + f (joinBits x y))

def submodular (f : Assignment → ℤ) := ∀ x y, 0 ≤ margin x y f

variable {E : Energy} {u v : ℕ} {x y : Assignment}

lemma unary_balance (F : Bool → ℤ) (a b : Bool) :
    F a + F b = F (a && b) + F (a || b) := by cases a <;> cases b <;> simp [add_comm]

lemma delta_bound (x y : Assignment) (e : Arc) :
    delta (meetBits x y) e + delta (joinBits x y) e ≤ delta x e + delta y e := by
  unfold delta meetBits joinBits
  cases x e.1 <;> cases x e.2 <;> cases y e.1 <;> cases y e.2 <;> decide

lemma submod_eval (hw : ∀ e ∈ E.edges, 0 ≤ E.weight e) : submodular E.eval := by
  intro x y
  have hu : (∑ v ∈ E.vertices, E.unary v (x v)) + (∑ v ∈ E.vertices, E.unary v (y v)) =
      (∑ v ∈ E.vertices, E.unary v (meetBits x y v)) +
      (∑ v ∈ E.vertices, E.unary v (joinBits x y v)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => unary_balance (E.unary i) _ _
  have he := sum_le_sum (s:=E.edges) fun e h =>
    mul_le_mul_of_nonneg_left (delta_bound x y e) (hw e h)
  simp only [mul_add,sum_add_distrib] at he
  unfold margin
  simp only [eval_edges]
  omega

lemma project_submodular (m : MetricRepresentation E) :
    ∃ p, submodular (fun z => E.eval (flipped p z)) := by
  obtain ⟨p,H,c,_,hw,_,eq⟩ := m
  refine ⟨p,?_⟩
  intro x y
  obtain ⟨l,al,el⟩ := (eq x).1
  obtain ⟨r,ar,er⟩ := (eq y).1
  have e1 := (eq (meetBits x y)).2 (meetBits l r)
    (fun v hv => by rw [meetBits,meetBits,al v hv,ar v hv])
  have e2 := (eq (joinBits x y)).2 (joinBits l r)
    (fun v hv => by rw [joinBits,joinBits,al v hv,ar v hv])
  have h := submod_eval hw l r
  unfold margin at *
  dsimp
  omega

def spot (u : ℕ) : Assignment := fun v => decide (v = u)

lemma unary_flip_margin (p : Assignment) (v : ℕ) :
    margin x y (fun z => E.unary v (flipped p z v)) = 0 := by
  exact sub_eq_zero.mpr (unary_balance (fun b => E.unary v ((p v).xor b)) (x v) (y v))

lemma inactive_pair (p x y : Assignment) (f : Arc)
    (h : x f.1 = y f.1 ∨ x f.2 = y f.2) :
    margin x y (fun z => delta (flipped p z) f) = 0 := by
  rcases h with h|h
  · have he := unary_balance
      (fun b => if ((p f.1).xor (y f.1)) = ((p f.2).xor b) then (0 : ℤ) else 1)
      (x f.2) (y f.2)
    simp only [margin,delta,flipped,meetBits,joinBits,h,Bool.and_self,Bool.or_self]
    exact sub_eq_zero.mpr he
  have he := unary_balance
    (fun b => if ((p f.1).xor b) = ((p f.2).xor (y f.2)) then (0 : ℤ) else 1)
    (x f.1) (y f.1)
  simp only [margin,delta,flipped,meetBits,joinBits,h,Bool.and_self,Bool.or_self]
  exact sub_eq_zero.mpr he

lemma isolated_pair (p : Assignment) (e f : Arc) (he : e.1 < e.2) (hf : f.1 < f.2)
    (ne : f ≠ e) : margin (spot e.1) (spot e.2) (fun z => delta (flipped p z) f) = 0 := by
  apply inactive_pair
  have h : (f.1 ≠ e.1 ∧ f.1 ≠ e.2) ∨ (f.2 ≠ e.1 ∧ f.2 ≠ e.2) := by
    by_contra! k
    exact ne (Prod.ext (by omega) (by omega))
  rcases h with h|h
  · exact .inl (by simp [spot,h])
  exact .inr (by simp [spot,h])

lemma active_pair (p : Assignment) (e : Arc) (ne : e.1 ≠ e.2) :
    margin (spot e.1) (spot e.2) (fun z => delta (flipped p z) e) =
      if p e.1 = p e.2 then 2 else -2 := by
  simp [margin,delta,flipped,meetBits,joinBits,spot,ne,Ne.symm ne]
  cases p e.1 <;> cases p e.2 <;> decide

lemma sum_margin {α : Type} (s : Finset α) (x y : Assignment) (f : α → Assignment → ℤ) :
    margin x y (fun z => ∑ a ∈ s, f a z) = ∑ a ∈ s, margin x y (f a) := by
  simp [margin,sum_add_distrib,sum_sub_distrib]

lemma eval_margin (p x y : Assignment) :
    margin x y (fun z => E.eval (flipped p z)) =
      ∑ e ∈ E.edges, E.weight e * margin x y (fun z => delta (flipped p z) e) := by
  have hu := sum_eq_zero (s:=E.vertices) fun v _ =>
    unary_flip_margin (E:=E) (x:=x) (y:=y) p v
  simp only [margin,sum_sub_distrib,sum_add_distrib] at hu
  unfold margin
  simp only [eval_edges,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  omega

lemma balancing_of_submodular {p : Assignment}
    (h : submodular (fun z => E.eval (flipped p z))) :
    ∀ e ∈ E.edges, p e.1 ≠ p e.2 ↔ E.weight e < 0 := by
  intro e he
  have lt := (pair_mem.mp (edge_mem.mp he).1).2
  have nz := (edge_mem.mp he).2
  have eq := h (spot e.1) (spot e.2)
  rw [eval_margin,sum_eq_single_of_mem e he,active_pair p e lt.ne] at eq
  · split at eq
    next h => exact iff_of_false (not_not.mpr h) (by omega)
    next h => exact iff_of_true h (by omega)
  intro f hf ne
  rw [isolated_pair p e f lt (pair_mem.mp (edge_mem.mp hf).1).2 ne,mul_zero]

end SignedParsimony
