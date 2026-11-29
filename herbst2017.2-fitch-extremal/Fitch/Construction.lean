import Fitch.Character

namespace Fitch
variable {α : Type*} [DecidableEq α]

def constant (b : α) : (h : Nat) → Character α h
  | 0 => .leaf b
  | h+1 => .fork (constant b h) (constant b h)

theorem constant_spec {a b : α} {u : Finset α} (hb : b ∈ u) (hne : a ≠ b) (h : Nat) :
    valid u (constant b h) ∧ states (constant b h) = {b} ∧ copies a (constant b h) = 0 := by
  induction h with
  | zero => simp [constant, valid, states, copies, hb, hne]
  | succ h ih =>
    obtain ⟨V,S,C⟩ := ih
    simp [constant, valid, states, merge, copies, V, S, C]

theorem pad {a : α} {u : Finset α} {h : Nat} (t : Character α h)
    (V : valid u t) (S : states t = {a}) (D : Finset α) (hd : D ⊆ u) (ha : a ∉ D) :
    ∃ z : Character α (h+D.card), valid u z ∧ states z = insert a D ∧
      copies a z = copies a t := by
  induction D using Finset.induction_on with
  | empty => exact ⟨t, V, by simpa using S, rfl⟩
  | @insert b D hb ih =>
    have Dsub : D ⊆ u := Finset.insert_subset_iff.mp hd |>.2
    have aD : a ∉ D := fun mem => ha (Finset.mem_insert_of_mem mem)
    have ab : a ≠ b := fun e => ha (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨z, vz, sz, cz⟩ := ih Dsub aD
    obtain ⟨vc,sc,cc⟩ := constant_spec (Finset.insert_subset_iff.mp hd).1 ab (h+D.card)
    rw [Finset.card_insert_of_not_mem hb, Nat.add_succ]
    refine ⟨.fork z (constant b (h+D.card)), ⟨vz,vc⟩, ?_, by simp [copies,cz,cc]⟩
    simp [states, merge, sz, sc, Ne.symm ab, hb, Finset.insert_comm]
    ext z
    simp [or_comm, or_left_comm, or_assoc]

/-- Two singleton witnesses can be lifted to sibling subtrees by using
disjoint spare letters, one per added level on each side. -/
private theorem splice {a : α} {u : Finset α} (au : a ∈ u) {h x y : Nat}
    (hx : x < h) (hy : y < h) (room : h-1-x+(h-1-y) ≤ u.card-1)
    (l : Character α x) (vl : valid u l) (sl : states l = {a})
    (r : Character α y) (vr : valid u r) (sr : states r = {a}) :
    ∃ t : Character α h, valid u t ∧ states t = {a} ∧
      copies a t = copies a l + copies a r := by
  let pool := u.erase a
  have pc : pool.card = u.card-1 := Finset.card_erase_of_mem au
  obtain ⟨B,bp,bc⟩ := Finset.exists_subset_card_eq
    (s := pool) (n := h-1-x) (by omega)
  obtain ⟨C,cp,cc⟩ := Finset.exists_subset_card_eq
    (s := pool \ B) (n := h-1-y) (by rw [Finset.card_sdiff bp]; omega)
  have cp' : C ⊆ pool := cp.trans Finset.sdiff_subset
  have dis : ∀ z ∈ C, z ∉ B := fun z hz => (Finset.mem_sdiff.mp (cp hz)).2
  have am : a ∉ pool := by simp [pool]
  have pu : pool ⊆ u := Finset.erase_subset _ _
  have leftPad := pad l vl sl B (bp.trans pu) (fun ha => am (bp ha))
  have rightPad := pad r vr sr C (cp'.trans pu) (fun ha => am (cp' ha))
  have liftL : x+B.card = h-1 := by omega
  have liftR : y+C.card = h-1 := by omega
  rw [liftL] at leftPad
  rw [liftR] at rightPad
  obtain ⟨l',vL,sL,cL⟩ := leftPad
  obtain ⟨r',vR,sR,cR⟩ := rightPad
  have inter : (insert a B) ∩ (insert a C) = {a} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e | b, e' | c⟩ <;> first | assumption | exact False.elim (dis z c b)
    · intro e; exact ⟨Or.inl e, Or.inl e⟩
  have out : ∃ t : Character α ((h-1)+1), valid u t ∧ states t = {a} ∧
      copies a t = copies a l + copies a r :=
    ⟨.fork l' r', ⟨vL,vR⟩, by simp [states, merge, sL,sR,inter], by simp [copies,cL,cR]⟩
  have heights : (h-1)+1 = h := by omega
  exact heights ▸ out

theorem attainable {p : Nat} (hp : 2 ≤ p) {u : Finset α} (hu : u.card = 2*p-1)
    {a : α} (ha : a ∈ u) (h n : Nat) (budget : profile p h ≤ p*n) :
    ∃ t : Character α h, valid u t ∧ states t = {a} ∧ copies a t ≤ n := by
  induction h using Nat.strong_induction_on generalizing n with
  | h h ih =>
    have hp0 : 0 < p := by omega
    let t0 : Character α 0 := .leaf a
    have v0 : valid u t0 := ha
    have s0 : states t0 = {a} := rfl
    have c0 : copies a t0 = 1 := by simp [t0, copies]
    by_cases zero : h = 0
    · subst h
      rw [profile_zero] at budget
      refine ⟨t0,v0,s0, ?_⟩
      rw [c0]
      cases n with
      | zero => simp at budget; omega
      | succ => omega
    by_cases small : h ≤ p
    · have bh := profile_block hp0 0 h small
      simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at bh
      have two : 2 ≤ n := by
        cases n with
        | zero => simp at budget; omega
        | succ m => cases m with
          | zero => simp at budget; omega
          | succ => omega
      obtain ⟨t,v,s,c⟩ := splice ha (h:=h) (x:=0) (y:=0) (by omega) (by omega) (by omega)
        t0 v0 s0 t0 v0 s0
      exact ⟨t,v,s, by omega⟩
    obtain ⟨x,y,m,hx,hy,xy,px,psum⟩ := profile_split hp (by omega : p < h)
    have mn : m ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ hp0
      omega
    have rem : profile p y ≤ p*(n-m) := by
      have sum : p*m+p*(n-m)=p*n := by rw [← Nat.mul_add, show m+(n-m)=n by omega]
      omega
    obtain ⟨l,vl,sl,cl⟩ := ih x hx m (Nat.le_of_eq px)
    obtain ⟨r,vr,sr,cr⟩ := ih y hy (n-m) rem
    obtain ⟨t,v,s,c⟩ := splice ha hx hy (by omega) l vl sl r vr sr
    exact ⟨t,v,s,by omega⟩

/-- A budget permits a singleton call exactly when it clears the explicit
integer numerator. This quantifies over genuine leaf characters. -/
theorem odd_exact {p : Nat} (hp : 2 ≤ p) {u : Finset α} (hu : u.card = 2*p-1)
    {a : α} (ha : a ∈ u) (h n : Nat) :
    (∃ t : Character α h, valid u t ∧ states t = {a} ∧ copies a t ≤ n) ↔
      2^(h/p)*(p+h%p) ≤ p*n := by
  constructor
  · rintro ⟨t,v,s,c⟩
    have hL := profile_lower hp hu t v (a:=a) (by simp [s])
    simp only [s, Finset.card_singleton, Nat.add_sub_cancel] at hL
    exact hL.trans (Nat.mul_le_mul_left p c)
  · exact attainable hp hu ha h n

end Fitch
