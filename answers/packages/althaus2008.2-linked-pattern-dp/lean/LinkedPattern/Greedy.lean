module

public import LinkedPattern.Method
public import LinkedPattern.Order

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X A : Type*} [DecidableEq X] [DecidableEq A] {x y : X} {T S Q : Finset X}
  {E F : List (X × X)} {C : List (X → A)} {d : ℕ}


theorem prim_exists {S : Finset X} (C : List (X → A)) (sub : S ⊆ T) (ne : S.Nonempty) :
    ∃ d, Prim C T S d := by
  by_cases e : T ⊆ S
  · have z := Subset.antisymm sub e
    subst S;exact ⟨_,.done⟩
  have h := sdiff_nonempty.mpr e
  obtain ⟨⟨x,y⟩,m,l⟩ := exists_min_image (S ×ˢ (T \ S))
    (fun e => hamming C e.1 e.2) (ne.product h)
  obtain ⟨hx,k⟩ := mem_product.mp m
  obtain ⟨hy,f⟩ := mem_sdiff.mp k
  have hi := card_lt_card (ssubset_insert f)
  have st : insert y S ⊆ T := insert_subset_iff.mpr ⟨hy,sub⟩
  have sz := card_le_card st
  obtain ⟨w,t⟩ := prim_exists C st (insert_nonempty _ _)
  exact ⟨_,.add hx hy f (fun u a v b z => l (u,v)
    (mem_product.mpr ⟨a,mem_sdiff.mpr ⟨b,z⟩⟩)) t⟩
termination_by T.card - S.card
decreasing_by simpa only using (show T.card - (insert y S).card < T.card - S.card by
  dsimp at hi;omega)

def Link (e : X × X) (x y : X) := e = (x,y) ∨ e = (y,x)

omit [DecidableEq X] in
theorem Link.flip {e : X × X} (h : Link e x y) : Link e y x := Or.symm h

inductive Visit (S : Finset X) (E : List (X × X)) : X → Prop
  | root {x : X} (m : x ∈ S) : Visit S E x
  | go {x y : X} {e : X × X} (r : Visit S E x) (m : e ∈ E) (h : Link e x y) : Visit S E y

def Spans (T S : Finset X) (E : List (X × X)) : Prop :=
  (∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T) ∧ ∀ y ∈ T, Visit S E y

def Across (S : Finset X) (e : X × X) :=
  (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)

theorem entrance (r : Visit S E y) (n : y ∉ S) :
    ∃ e ∈ E, Across S e ∧ ∀ Q, S ⊆ Q → Visit Q (E.erase e) y →
      Visit Q (E.erase e) e.1 ∧ Visit Q (E.erase e) e.2 := by
  induction r with
  | root m => exact (n m).elim
  | @go x y edge r m h ih =>
    by_cases a : x ∈ S
    · refine ⟨edge,m,?_,?_⟩
      · rcases h with rfl|rfl
        · exact .inl ⟨a,n⟩
        exact .inr ⟨a,n⟩
      intro Q sub v
      rcases h with rfl|rfl
      · exact ⟨.root (sub a),v⟩
      exact ⟨v,.root (sub a)⟩
    obtain ⟨e,p,c,u⟩ := ih a
    have ne : edge ≠ e := by
      rintro rfl
      rcases h with rfl|rfl <;> simp [Across,n,a] at c
    exact ⟨e,p,c,fun Q sub v => u Q sub (v.go ((List.mem_erase_of_ne ne).mpr m) h.flip)⟩

theorem drop_cross (r : Spans T S E) (y : X) (inT : y ∈ T) (n : y ∉ S) :
    ∃ e ∈ E, Across S e ∧ Spans T (insert y S) (E.erase e) := by
  obtain ⟨e,p,c,u⟩ := entrance (r.2 y inT) n
  have a := u (insert y S) (subset_insert _ _) (.root (mem_insert_self _ _))
  refine ⟨e,p,c,fun z m => r.1 z (List.mem_of_mem_erase m),fun v h => ?_⟩
  have m := r.2 v h
  clear h
  induction m with
  | root k => exact .root (mem_insert_of_mem k)
  | @go x z e' _ b g ih =>
    by_cases j : e' = e
    · subst e'
      rcases g with rfl|rfl
      · exact a.2
      exact a.1
    exact ih.go ((List.mem_erase_of_ne j).mpr b) g

def weight (C : List (X → A)) (E : List (X × X)) :=
  (E.map (fun e => hamming C e.1 e.2)).sum

theorem edge_decomp {e : X × X} (p : e ∈ E) (C : List (X → A)) :
    weight C E = hamming C e.1 e.2 + weight C (E.erase e) :=
  ((List.perm_cons_erase p).map (fun v : X × X => hamming C v.1 v.2)).sum_eq

omit [DecidableEq X] in
theorem ham_symm (C : List (X → A)) (x y : X) : hamming C x y = hamming C y x := by
  unfold hamming
  congr 1
  apply List.map_inj_left.mpr
  intro a _
  simp [costChange,eq_comm]

theorem prim_cut (greedy : Prim C T S d) (r : Spans T S E) : d ≤ weight C E := by
  induction greedy generalizing E with
  | done => exact Nat.zero_le _
  | @add S x y d hx hy fresh least rest ih =>
    obtain ⟨e,p,a,b⟩ := drop_cross r y hy fresh
    rw [edge_decomp p C]
    refine Nat.add_le_add ?_ (ih b)
    rcases a with ⟨l,q⟩|⟨l,q⟩
    · exact least _ l _ (r.1 _ p).2 q
    rw [ham_symm C e.1]
    exact least _ l _ (r.1 _ p).1 q

def trail (x : X) : List X → X → List (X × X)
  | [], z => [(x,z)]
  | y :: ys, z => (x,y) :: trail y ys z

def circ : List X → List (X × X)
  | [] => []
  | x :: xs => trail x xs x

omit [DecidableEq X] in
theorem circ_len (l : List X) : (circ l).length = l.length := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have len (a b : X) : (trail a xs b).length = xs.length + 1 := by
      induction xs generalizing a with
      | nil => rfl
      | cons z w ih => rw [trail,List.length_cons,ih];rfl
    exact len _ _

omit [DecidableEq X] in
theorem circ_endpoints {z : List X} (eq : ∀ y ∈ z, y ∈ T) :
    ∀ e ∈ circ z, e.1 ∈ T ∧ e.2 ∈ T := by
  cases z with
  | nil => simp [circ]
  | cons x xs =>
    have last := eq _ List.mem_cons_self
    rw [circ]
    generalize h : x = y at last
    have p (a : X) (l : List X) (m : ∀ y ∈ a :: l, y ∈ T) :
        ∀ e ∈ trail a l y, e.1 ∈ T ∧ e.2 ∈ T := by
      induction l generalizing a with
      | nil => simpa only [trail,List.forall_mem_singleton] using And.intro (m _ List.mem_cons_self) last
      | cons u w ih =>
        rw [trail,List.forall_mem_cons]
        exact ⟨⟨m _ List.mem_cons_self,m _ (by simp)⟩,
          ih u (fun i j => m i (List.mem_cons_of_mem _ j))⟩
    subst y
    exact p _ _ eq

def Stable (P : X → Prop) (E : List (X × X)) := ∀ e ∈ E, P e.1 ↔ P e.2

omit [DecidableEq X] in
theorem trail_stable {P : X → Prop} (a b : X) (s : List X) (h : Stable P (trail a s b)) :
    (P a ↔ P b) ∧ ∀ y ∈ s, P y ↔ P b := by
  induction s generalizing a with
  | nil => exact ⟨h _ List.mem_cons_self,by simp⟩
  | cons y ys ih =>
    have k : P a ↔ P y := h (a,y) List.mem_cons_self
    obtain ⟨u,w⟩ := ih y (fun e m => h e (List.mem_cons_of_mem _ m))
    exact ⟨k.trans u,List.forall_mem_cons.mpr ⟨u,w⟩⟩

theorem trail_erase {P : X → Prop} (a b : X) (s : List X) (e : X × X)
    (h : Stable P ((trail a s b).erase e)) (z : P a ↔ P b) :
    ∀ y ∈ s, P y ↔ P b := by
  induction s generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [trail] at h
    by_cases c : (a,y) = e
    · subst e
      rw [List.erase_cons_head] at h
      exact List.forall_mem_cons.mpr (trail_stable _ _ _ h)
    rw [List.erase_cons_tail (by simpa using c)] at h
    have k : P a ↔ P y := h (a,y) List.mem_cons_self
    have p := k.symm.trans z
    exact List.forall_mem_cons.mpr ⟨p,ih y (fun g m => h g (List.mem_cons_of_mem _ m)) p⟩

theorem circ_delete {s : List X} (eq : s.toFinset = T) (mx : x ∈ T) (e : X × X) :
    Spans T {x} ((circ s).erase e) := by
  have mem (y : X) : y ∈ s ↔ y ∈ T := by rw [←eq,List.mem_toFinset]
  refine ⟨fun g m => circ_endpoints (fun z => (mem z).mp) g (List.mem_of_mem_erase m),?_⟩
  cases s with
  | nil => exact (List.not_mem_nil ((mem x).mpr mx)).elim
  | cons a l =>
    let F := (trail a l a).erase e
    have h : Stable (Visit {x} F) F := by
      rintro ⟨u,v⟩ m
      exact ⟨fun r => r.go m (.inl rfl),fun r => r.go m (.inr rfl)⟩
    have p (z : X) (u : z ∈ T) : Visit {x} F z ↔ Visit {x} F a := by
      rcases List.mem_cons.mp ((mem z).mpr u) with rfl|m
      · rfl
      exact trail_erase _ _ _ _ h Iff.rfl _ m
    exact fun z u => (p z u).mpr ((p x mx).mp (.root (mem_singleton_self x)))

theorem circ_le {s : List X} (eq : s.toFinset = T) (mx : x ∈ T) (prim : Prim C T {x} d) :
    s.length * d + weight C (circ s) ≤ s.length * weight C (circ s) := by
  let w := weight C (circ s)
  have g (e : X × X) (m : e ∈ circ s) : d + hamming C e.1 e.2 ≤ w := by
    have h := prim_cut prim (circ_delete eq mx e)
    unfold w
    rw [edge_decomp m C,add_comm d]
    exact Nat.add_le_add_left h _
  have k (l : List (X × X)) (sub : l ⊆ circ s) :
      l.length * d + weight C l ≤ l.length * w := by
    induction l with
    | nil => simp [weight]
    | cons e r ih =>
      have h := g e (sub List.mem_cons_self)
      have v := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [List.length_cons,Nat.succ_mul,weight,List.map_cons,List.sum_cons] at v ⊢
      omega
  simpa only [circ_len] using k (circ s) (fun _ m => m)

omit [DecidableEq X] in
theorem weight_cons (col : X → A) (C : List (X → A)) (E : List (X × X)) :
    weight (col :: C) E = (E.map (fun e => costChange (col e.1) (col e.2))).sum + weight C E := by
  induction E with
  | nil => rfl
  | cons e f ih =>
    simp only [weight,hamming,List.map_cons,List.sum_cons] at *
    omega

omit [DecidableEq X] in
theorem circ_weight (C : List (X → A)) (s : List X) :
    weight C (circ s) = (C.map (fun col => lap col s)).sum := by
  induction C with
  | nil => simp [weight,hamming]
  | cons col C ih =>
    rw [weight_cons,ih,List.map_cons,List.sum_cons]
    clear ih
    congr 1
    cases s with
    | nil => rfl
    | cons a l =>
      have e (x y : X) : ((trail x l y).map (fun v => costChange (col v.1) (col v.2))).sum =
          walk col (col x) l (col y) := by
        induction l generalizing x with
        | nil => simp [trail,walk]
        | cons z w jh =>
          simp only [trail,List.map_cons,List.sum_cons,walk,jh]
      exact e _ _

variable [Fintype A] [Nonempty A] {N : Network X}

omit [DecidableEq X] [Nonempty A] in
theorem lap_sum {s : List X} (u : ∀ (col : X → A) (k : Bool), lap col s ≤ 2 * displayCost N col k)
    (p : List Bool) (len : p.length = C.length) :
    (C.map (fun col => lap col s)).sum ≤ 2 * (C.zipWith (displayCost N) p).sum := by
  induction C generalizing p with
  | nil => simp
  | cons col C ih =>
    cases p with
    | nil => simp at len
    | cons k p =>
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (u col k) (ih p (by simpa using len))

theorem mst_bound (mx : x ∈ T) (prim : Prim C T {x} d)
    (h : N.admissible T) (p : List Bool) (len : p.length = C.length) :
    T.card * d ≤ 2 * (T.card - 1) * (C.zipWith (displayCost N) p).sum := by
  obtain ⟨s,nd,eq,u⟩ := common_order h A
  have m := circ_le eq mx prim
  have l : s.length = T.card := by rw [←eq,List.toFinset_card_of_nodup nd]
  rw [l,circ_weight] at m
  have b := lap_sum u p len
  have pos : 0 < T.card := card_pos.mpr ⟨x,mx⟩
  let L := (C.map (fun col => lap col s)).sum
  have t : T.card * d ≤ (T.card-1) * L := by
    rw [show T.card = T.card-1+1 by omega] at m
    rw [Nat.succ_mul (T.card-1) L] at m
    rw [show T.card-1+1 = T.card by omega] at m
    exact Nat.le_of_add_le_add_right m
  rw [mul_comm 2, mul_assoc]
  exact t.trans (Nat.mul_le_mul_left _ b)

end
end LinkedPattern
