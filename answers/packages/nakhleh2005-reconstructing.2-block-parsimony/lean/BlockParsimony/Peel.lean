module

public import BlockParsimony.Fibres

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {A V : Type} {g : Net V} {vs : List V} {v : V}

theorem Net.Ordered.free (h : g.Ordered vs) : g.sink ∉ vs := by
  induction vs with
  | nil => simp
  | cons u t ih =>
    rw [Net.Ordered] at h
    simp [Ne.symm h.1, ih h.2.2.2]

theorem Net.Ordered.incoming (h : g.Ordered vs) (hv : v ∈ vs) (b : Bool) :
    g.parent v b ∈ vs ∨ g.parent v b = g.sink := by
  induction vs with
  | nil => simp at hv
  | cons u t ih =>
    rw [Net.Ordered] at h
    rcases List.mem_cons.mp hv with rfl|hh
    · exact (h.2.2.1 b).imp_left (List.mem_cons_of_mem v)
    · exact (ih h.2.2.2 hh).imp_left (List.mem_cons_of_mem u)

theorem Net.Ordered.tail {l : List V} (h : g.Ordered (l ++ vs)) :
    g.Ordered vs := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.2.2

theorem Net.Ordered.separate {l : List V} (h : g.Ordered (l ++ vs))
    (hv : v ∈ vs) : v ∉ l := by
  induction l with
  | nil => simp
  | cons u t ih =>
    rw [List.cons_append,Net.Ordered] at h
    intro e
    rcases List.mem_cons.mp e with rfl|hh
    · exact h.2.1 (List.mem_append.mpr (Or.inr hv))
    · exact ih h.2.2.2 hh

theorem Net.Ordered.induce (h : g.Ordered vs) (P : V → Prop)
    (step : ∀ u ∈ vs, (∀ b, g.parent u b ∈ vs → P (g.parent u b)) → P u) :
    ∀ u ∈ vs, P u := by
  induction vs with
  | nil => simp
  | cons v t ih =>
    rw [Net.Ordered] at h
    have proceed (u) (hu : u ∈ t) (b) (hb : g.parent u b ∈ v :: t) :
        g.parent u b ∈ t :=
      (h.2.2.2.incoming hu b).resolve_right (fun e => by
        rw [e] at hb
        exact (Net.Ordered.free (g:=g) (vs:=v::t) h) hb)
    have ht := ih h.2.2.2 fun u hu h' =>
      step u (List.mem_cons_of_mem _ hu) (fun b hb => h' b (proceed u hu b hb))
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact step u (by simp) fun b hb =>
        ht _ ((h.2.2.1 b).resolve_right (fun e => by
          rw [e] at hb
          exact (Net.Ordered.free (g:=g) (vs:=u::t) h) hb))
    · exact ht _ hu

variable {m : LiftCost A} {d : A → A → ℕ} {q : Table V A} {s : Switch V} {x : V → A}

theorem bill_cons (h : g.Ordered (v::vs)) (d : A → A → ℕ) (q : Table V A)
    (s : Switch V) (x : V → A) :
    bill g d (v::vs) q s x = bill g d vs q s x + (q v (x v) + arc g d s x v) := by
  rw [Net.Ordered] at h
  unfold bill
  rw [List.toFinset_cons,sum_insert (by simpa using h.2.1)]
  omega

theorem bill_update (h : g.Ordered vs) (x : V → A) (v : V)
    (hv : v ∉ vs) (he : v ≠ g.sink) (z : A) :
    bill g d vs q s (Function.update x v z) = bill g d vs q s x := by
  unfold bill
  rw [Function.update_of_ne he.symm]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  replace hu := List.mem_toFinset.mp hu
  have h₁ : u ≠ v := by rintro rfl; exact hv hu
  have h₂ : g.parent u (s u) ≠ v := by
    rcases h.incoming hu (s u) with h|h
    · exact fun e => hv (e ▸ h)
    · exact fun e => he (e.symm.trans h)
  unfold arc
  rw [Function.update_of_ne h₁,Function.update_of_ne h₂]

theorem bill_add (h : g.Ordered vs) (hu : v ∈ vs ∨ v = g.sink) (F : A → ℕ)
    (d : A → A → ℕ) (q : Table V A) (s : Switch V) (x : V → A) :
    bill g d vs (fun u b => q u b + if v = u then F b else 0) s x =
      bill g d vs q s x + F (x v) := by
  unfold bill
  have split (u : V) :
      q u (x u) + (if v = u then F (x u) else 0) + arc g d s x u =
      q u (x u) + arc g d s x u + (if v = u then F (x u) else 0) := by omega
  simp only [split,sum_add_distrib]
  rw [sum_ite_eq]
  rcases hu with hu|hu
  · have he : v ≠ g.sink := fun e => h.free (e ▸ hu)
    simp [he,hu,add_assoc]
  · subst v
    simp [h.free]
    omega

theorem push_value (hm : Transforms m d) (h : g.Ordered (v::vs))
    (q : Table V A) (s : Switch V) (x : V → A) :
    bill g d vs (push g m s v q) s x = bill g d vs q s x +
      mn (fun a => q v a + if g.parent v (s v) = g.sink then 0 else
        d a (x (g.parent v (s v)))) := by
  let u := g.parent v (s v)
  let F := fun b => if u = g.sink then mn (q v) else m (q v) b
  have he : push g m s v q = fun a b => q a b + if u = a then F b else 0 := by
    funext a b
    by_cases e : u = a
    · subst a
      simp [push,F,u]
    · simp [push,F,u] at e ⊢
      simp [e]
  rw [he,bill_add h.2.2.2 (h.2.2.1 (s v))]
  dsimp [F,u]
  by_cases hu : g.parent v (s v) = g.sink
  · simp [hu]
  · simp [hu,hm _ _]

variable [Nonempty A]

theorem push_exact (hm : Transforms m d) (h : g.Ordered (v::vs))
    (q : Table V A) (s : Switch V) :
    mn (bill g d vs (push g m s v q) s) = mn (bill g d (v::vs) q s) := by
  have hp : g.parent v (s v) ≠ v := by
    rcases h.2.2.1 (s v) with he|he
    · exact fun e => h.2.1 (e ▸ he)
    · exact fun e => h.1 (e.symm.trans he)
  apply Nat.le_antisymm
  · refine le_mn fun x => (mn_le _ x).trans ?_
    rw [push_value hm h,bill_cons h]
    exact Nat.add_le_add_left (mn_le _ (x v)) _
  · refine le_mn fun x => ?_
    obtain ⟨a,ha⟩ := attain (fun a => q v a +
      if g.parent v (s v) = g.sink then 0 else d a (x (g.parent v (s v))))
    refine (mn_le _ (Function.update x v a)).trans ?_
    rw [bill_cons h,push_value hm h,bill_update h.2.2.2 _ _ h.2.1 h.1,← ha]
    simp [arc,Function.update_of_ne hp]

theorem peel_exact {l : List V} (hm : Transforms m d)
    (h : g.Ordered (l ++ vs)) (q : Table V A) (s : Switch V) :
    mn (bill g d vs (peel g m s q l) s) = mn (bill g d (l ++ vs) q s) := by
  induction l generalizing q with
  | nil => rfl
  | cons v l ih =>
    rw [List.cons_append] at h ⊢
    rw [peel,ih h.2.2.2,push_exact hm h]

end
end BlockParsimony
