module

public import CoopVerify.Basic

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {G : Graph} {e : Edge} {a b x y z u v : Vertex} {w p q r : ℝ≥0}

lemma Link.flip (f : Link G x y w) : Link G y x w := by
  obtain ⟨e,t,k,s⟩ := f
  exact ⟨_,t,k,s.symm⟩

lemma Link.walk (f : Link G x y w) : PathWeight G x y w := by
  simpa using PathWeight.cons f (.nil _)

lemma Connected.symm (h : Connected G x y) : Connected G y x := by
  obtain ⟨_,p⟩ := h
  exact ⟨_,p.reverse⟩

lemma Connected.trans (h : Connected G x y) (k : Connected G y z) : Connected G x z := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := k
  exact ⟨_,p.append q⟩

def Ends (e : Edge) (x y : Vertex) :=
  (e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x)

lemma IsBridge.separates (h : IsBridge G e) (t : Ends e x y) :
    ¬ Connected (G.filter (· ≠ e)) x y := by
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.2
  exact fun c => h.2 c.symm

lemma PathWeight.avoid (e : Edge) (h : PathWeight G x y w) :
    Connected (G.filter (· ≠ e)) x y ∨
      ∃ a b p, Ends e a b ∧ PathWeight G x a p ∧ p + e.length ≤ w := by
  induction h with
  | nil => exact .inl ⟨_,.nil _⟩
  | @cons x y z w q f _ ih =>
    obtain ⟨g,t,k,s⟩ := f
    by_cases eq : g = e
    · subst g
      exact .inr ⟨x,y,0,s,.nil _,by rw [zero_add,k];exact le_self_add⟩
    rcases ih with p|⟨a,b,r,j,p,d⟩
    · have f : Link (G.filter (· ≠ e)) x y w :=
        ⟨g,List.mem_filter.mpr ⟨t,decide_eq_true eq⟩,k,s⟩
      exact .inl (Connected.trans ⟨_,f.walk⟩ p)
    exact .inr ⟨a,b,w+r,j,.cons ⟨g,t,k,s⟩ p,by rw [add_assoc];gcongr⟩

lemma Ends.switch (f : Ends e x y) (t : Ends e u v) : u = x ∧ v = y ∨ u = y ∧ v = x := by
  unfold Ends at f t
  grind

lemma IsDistance.away (f : Ends e x y) (l : 0 < e.length)
    (h : IsDistance G a x p) (k : IsDistance G a y q) (d : p ≤ q) :
    Connected (G.filter (· ≠ e)) a x := by
  refine (h.1.avoid e).resolve_right ?_
  rintro ⟨u,v,r,t,b,z⟩
  have rp := (lt_add_of_pos_right r l).trans_le z
  rcases f.switch t with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact (not_lt_of_ge (h.2 b)) rp
  exact (not_lt_of_ge (k.2 b)) (rp.trans_le d)

lemma Ends.reverse (f : Ends e x y) : Ends e y x := Or.symm f

lemma IsBridge.different (h : IsBridge G e) (f : Ends e x y) (l : 0 < e.length)
    (s : IsDistance G a x p) (t : IsDistance G a y q) : p ≠ q := by
  intro eq
  exact h.separates f ((s.away f l t eq.le).symm.trans (t.away f.reverse l s eq.ge))

lemma IsBridge.rise (h : IsBridge G e) (f : Ends e x y) (l : 0 < e.length)
    (s : IsDistance G a x p) (t : IsDistance G a y q)
    (b : IsDistance G a z r) (g : Link G y z w)
    (n : x ≠ z) (m : y ≠ z) (d : p < q) : q ≤ r := by
  by_contra! bad
  have c : Connected (G.filter (· ≠ e)) a z := by
    refine (b.1.avoid e).resolve_right ?_
    rintro ⟨u,v,k,j,o,kq⟩
    rcases f.switch j with ⟨eq,_⟩|⟨eq,_⟩
    · subst u
      have c : Link G x y e.length := ⟨e,h.1,rfl,f⟩
      exact (not_lt_of_ge (t.2 (o.append c.walk))) (kq.trans_lt bad)
    subst u
    exact (not_lt_of_ge (t.2 o)) ((le_self_add.trans kq).trans_lt bad)
  obtain ⟨j,i,k,o⟩ := g
  have diff : j ≠ e := by
    intro eq
    subst j
    rcases f.switch (show Ends e y z from o) with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact m rfl
    exact n rfl
  have u : Link (G.filter (· ≠ e)) y z w :=
    ⟨j,List.mem_filter.mpr ⟨i,decide_eq_true diff⟩,k,o⟩
  exact h.separates f ((s.away f l t d.le).symm.trans (c.trans ⟨_,u.flip.walk⟩))

def around (G : Graph) (y : Vertex) : List Vertex :=
  ((G.filter (·.left = y)).map Edge.right) ++ ((G.filter (·.right = y)).map Edge.left)

lemma Link.in_around (f : Link G y x w) : x ∈ (around G y).toFinset := by
  obtain ⟨e,t,_,s⟩ := f
  rw [List.mem_toFinset,around,List.mem_append]
  rcases s with ⟨m,k⟩|⟨m,k⟩
  · exact .inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨t,decide_eq_true m⟩,k⟩)
  exact .inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨t,decide_eq_true k⟩,m⟩)

lemma two_neighbors (g : degree G y = 2) (f : Link G y x w) (k : Link G y z p)
    (n : x ≠ z) (b : Link G y a q) : a = x ∨ a = z := by
  have c : (around G y).toFinset.card ≤ 2 := by
    exact le_trans (List.toFinset_card_le _) (by simpa only [around,List.length_append,List.length_map,degree] using g.le)
  have sub : ({x,z} : Finset Vertex) ⊆ (around G y).toFinset :=
    insert_subset f.in_around (singleton_subset_iff.mpr k.in_around)
  have eq := eq_of_subset_of_card_le sub (c.trans (by simp [n]))
  have m := b.in_around
  rw [←eq,mem_insert,mem_singleton] at m
  exact m

lemma fall (g : degree G y = 2) (f : Link G y x w) (k : Link G y z p)
    (n : x ≠ z) (m : a ≠ y) (s : IsDistance G a x q) (t : IsDistance G a y r)
    {d : ℝ≥0} (b : IsDistance G a z d) (l : r < q) : d ≤ r := by
  cases t.1.reverse with
  | nil => exact (m rfl).elim
  | @cons _ u _ c h e o =>
    rcases two_neighbors g f k n e with rfl|rfl
    · have := s.2 o.reverse
      exact (not_lt_of_ge (this.trans le_add_self) l).elim
    exact (b.2 o.reverse).trans le_add_self

lemma directions {n : ℕ} (s : Fin n → ℝ≥0) (size : 2 ≤ n)
    (neq : ∀ i : ℕ, ∀ h : i+1 < n, s ⟨i,by omega⟩ ≠ s ⟨i+1,h⟩)
    (step : ∀ i : ℕ, ∀ h : i+2 < n,
       let x := s ⟨i,by omega⟩
       let y := s ⟨i+1,by omega⟩
       let z := s ⟨i+2,h⟩
       (x < y → y ≤ z) ∧ (y < x → z ≤ y)) :
    StrictMono s ∨ StrictAnti s := by
  cases n with
  | zero => omega
  | succ n =>
    rcases (neq 0 size).lt_or_gt with w|w
    · left
      apply Fin.strictMono_iff_lt_succ.mpr
      rintro ⟨i,h⟩
      change s ⟨i,by omega⟩ < s ⟨i+1,by omega⟩
      induction i with
      | zero => exact w
      | succ i ih =>
        exact lt_of_le_of_ne ((step i (by omega)).1 (ih (by omega))) (neq _ _)
    right
    apply Fin.strictAnti_iff_succ_lt.mpr
    rintro ⟨i,h⟩
    change s ⟨i+1,by omega⟩ < s ⟨i,by omega⟩
    induction i with
    | zero => exact w
    | succ i ih =>
      exact lt_of_le_of_ne ((step i (by omega)).2 (ih (by omega))) (neq _ _).symm

lemma sorted (G : Graph) (C : BridgeChain G) (a : Vertex)
    (ha : a ∉ C.points)
    (d : Vertex → ℝ≥0) (hd : ∀ v ∈ C.points, IsDistance G a v (d v)) :
    (∀ i j : Fin C.points.length, i < j → d (C.points.get i) < d (C.points.get j)) ∨
    (∀ i j : Fin C.points.length, i < j → d (C.points.get j) < d (C.points.get i)) := by
  have dist := fun i => hd _ (C.points.get_mem i)
  suffices h : StrictMono (d ∘ C.points.get) ∨ StrictAnti (d ∘ C.points.get) from
    h.imp (fun g _ _ u => g u) (fun g _ _ u => g u)
  apply directions _ C.size
  · intro i hi
    obtain ⟨e,_,b,l,s⟩ := C.steps _ hi
    exact b.different (show Ends e _ _ from s) l (dist _) (dist _)
  intro i hi
  obtain ⟨e,t,b,l,s⟩ := C.steps i (by omega)
  obtain ⟨f,h,_,_,r⟩ := C.steps _ hi
  let x : Fin C.points.length := ⟨i,by omega⟩
  let y : Fin C.points.length := ⟨i+1,by omega⟩
  let z : Fin C.points.length := ⟨i+2,hi⟩
  have n : C.points.get x ≠ C.points.get z := by
    rw [Ne,C.distinct.get_inj_iff]
    simp [x,z,Fin.ext_iff]
  have m : C.points.get y ≠ C.points.get z := by
    rw [Ne,C.distinct.get_inj_iff]
    simp [y,z,Fin.ext_iff]
  have p : Link G (C.points.get x) (C.points.get y) e.length := ⟨e,t,rfl,s⟩
  have q : Link G (C.points.get y) (C.points.get z) f.length := ⟨f,h,rfl,r⟩
  have j : a ≠ C.points.get y := fun eq => ha (eq ▸ C.points.get_mem y)
  exact ⟨b.rise s l (dist x) (dist y) (dist z) q n m,
    fall (C.degreeTwo _ hi (by omega)) p.flip q n j (dist x) (dist y) (dist z)⟩

end
end CoopVerify
