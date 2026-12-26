module
public import FlatRecognition.Orders
@[expose] public noncomputable section
namespace FlatRecognition
open List
open scoped Classical
variable {α : Type} {w p q : List α} {x y z : α}

def cost (w : List α) : List α → ℕ
  | [] => 0
  | x::xs => cost w xs + xs.countP fun y => decide ([x,y] <+ w)

theorem list_size [Fintype α] (hw : isOrder w) : w.length = Fintype.card α := by
  classical
  rw [←toFinset_card_of_nodup hw.1,show w.toFinset = Finset.univ from
    Finset.ext (fun x => by simp [hw.2 x]), Finset.card_univ]

theorem cost_start (h : p <+ w) : cost w p = p.length.choose 2 := by
  induction p with
  | nil => simp [cost]
  | cons x p ih =>
    rw [cost,ih ((sublist_cons_self x p).trans h),length_cons,Nat.choose_succ_succ,
      Nat.choose_one_right,add_comm]
    congr 1
    apply countP_eq_length.mpr
    intro y hy
    exact decide_eq_true (((singleton_sublist.mpr hy).cons_cons x).trans h)

theorem cost_end (hw : w.Nodup) (h : p <+ w.reverse) : cost w p = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [cost,ih ((sublist_cons_self x p).trans h),zero_add]
    apply countP_eq_zero.mpr
    intro y hy e
    have t := sublist_reverse_iff.mp (((singleton_sublist.mpr hy).cons_cons x).trans h)
    exact oneWay hw (of_decide_eq_true e) (by simpa using t)

theorem local_pair (l r : List α) (x y : α) : [x,y] <+ l ++ x::y::r :=
  sublist_append_of_sublist_right (((nil_sublist r).cons_cons y).cons_cons x)

theorem only_swap (l r : List α) (a b : α)
    (h : [x,y] <+ l ++ a::b::r) :
    [x,y] <+ l ++ b::a::r ∨ x = a ∧ y = b := by
  induction l with
  | nil =>
    simp only [nil_append,sublist_cons_iff,cons.injEq] at *
    grind
  | cons t l ih =>
    rw [cons_append,sublist_cons_iff] at h
    rcases h with h|⟨s,e,k⟩
    · exact (ih h).imp (fun u => u.cons t) id
    rcases cons.inj e with ⟨rfl,rfl⟩
    exact .inl ((singleton_sublist.mpr (((Perm.swap b a r).append_left l).mem_iff.mp
      (singleton_sublist.mp k))).cons_cons _)

theorem cost_step (hw : w.Nodup) (l r : List α) (h : [x,y] <+ w) :
    cost w (l ++ x::y::r) = cost w (l ++ y::x::r) + 1 := by
  induction l with
  | nil =>
    have g : ¬[y,x] <+ w := oneWay hw h
    simp [cost,h,g]
    omega
  | cons t l ih =>
    rw [cons_append,cons_append,cost,cost,ih,
      ((Perm.swap y x r).append_left l).countP_eq]
    omega

theorem move_order (hp : isOrder p) (h : adjacent p q) : isOrder q := by
  obtain ⟨l,r,x,y,_,rfl,rfl⟩ := h
  exact perOrder hp ((Perm.swap x y r).append_left l)

theorem move_cost (hw : isOrder w) (h : adjacent p q) : cost w p ≤ cost w q + 1 := by
  obtain ⟨l,r,x,y,e,rfl,rfl⟩ := h
  rcases both (hw.2 x) (hw.2 y) e with g|g
  · exact (cost_step hw.1 l r g).le
  have := cost_step hw.1 l r g
  omega

theorem move_preserve (hw : isOrder w) (h : adjacent p q)
    (hd : cost w p = cost w q + 1) (a : [x,y] <+ p) (b : [y,x] <+ w) :
    [x,y] <+ q := by
  obtain ⟨l,r,i,j,_,rfl,rfl⟩ := h
  rcases only_swap l r i j a with g|⟨rfl,rfl⟩
  · exact g
  have := cost_step hw.1 l r b
  omega

theorem remaining (hw : isOrder w) (p : List α) (t : List (List α))
    (ha : successive (p::t)) (he : (p::t).getLast? = some w.reverse) :
    cost w p ≤ t.length := by
  induction t generalizing p with
  | nil =>
    simp at he
    rw [he,cost_end hw.1 (Sublist.refl _)]
    exact Nat.zero_le _
  | cons q t ih =>
    rw [successive] at ha
    rw [getLast?_cons_cons] at he
    exact (move_cost hw ha.1).trans (Nat.succ_le_succ (ih q ha.2 he))

theorem must_swap (hw : isOrder w) (p q : List α) (t : List (List α))
    (ha : successive (p::q::t)) (he : (p::q::t).getLast? = some w.reverse)
    (hc : cost w p = (q::t).length) : cost w p = cost w q + 1 ∧ cost w q = t.length := by
  rw [successive] at ha
  rw [getLast?_cons_cons] at he
  rw [length_cons] at hc
  have := remaining hw q t ha.2 he
  have := move_cost hw ha.1
  omega

theorem path_order (p : List α) (t : List (List α)) (hp : isOrder p)
    (ha : successive (p::t)) (b : q ∈ p::t) : isOrder q := by
  induction t generalizing p with
  | nil => simpa using (mem_singleton.mp b).symm ▸ hp
  | cons x t ih =>
    rcases mem_cons.mp b with rfl|b
    · exact hp
    rw [successive] at ha
    exact ih x (move_order hp ha.1) ha.2 b

def Before (p : List α) (u : α → Bool) := p.Pairwise fun x y => u x = false → u y = false

theorem before_split {u : α → Bool} (h : Before p u) :
    ∃ l r, p = l++r ∧ (∀ x ∈ l, u x = true) ∧ (∀ y ∈ r, u y = false) := by
  induction p with
  | nil => exact ⟨[],[],by simp⟩
  | cons a p ih =>
    rcases pairwise_cons.mp h with ⟨k,f⟩
    cases e : u a
    · exact ⟨[],a::p,rfl,by simp,by simpa [e] using (fun i hi => k i hi e)⟩
    obtain ⟨l,r,g,hl,hr⟩ := ih f
    exact ⟨a::l,r,by simp [g],by simpa [e] using hl,hr⟩

theorem left_first (hp : isOrder p) {u : α → Bool} (h : Before p u)
    (hx : u x = true) (hy : u y = false) : [x,y] <+ p := by
  rcases both (hp.2 x) (hp.2 y) (by rintro rfl; simp_all) with g|g
  · exact g
  have := pairwise_iff_forall_sublist.mp h g hy
  simp [hx] at this

theorem path_front (hw : isOrder w) (p : List α) (t : List (List α))
    (hp : isOrder p) (ha : successive (p::t)) (he : (p::t).getLast? = some w.reverse)
    (hc : cost w p = t.length) {u v : α → Bool} (a : Before p u)
    (b : ∃ q ∈ p::t, Before q v) : Front w u v := by
  apply front_iff.mpr
  intro x y e f g
  have sub := left_first hp a g.1 f.2
  clear a
  induction t generalizing p with
  | nil =>
    simp at b
    exact oneWay hp.1 sub (left_first hp b f.1 g.2)
  | cons q t ih =>
    rcases b with ⟨z,hz,b⟩
    rcases mem_cons.mp hz with rfl|hz
    · exact oneWay hp.1 sub (left_first hp b f.1 g.2)
    have ⟨hd,hq⟩ := must_swap hw p q t ha he hc
    rw [successive] at ha
    rw [getLast?_cons_cons] at he
    exact ih q (move_order hp ha.1) ha.2 he hq ⟨z,hz,b⟩ (move_preserve hw ha.1 hd sub e)

theorem path_free (hw : isOrder w) (p : List α) (t : List (List α))
    (hp : isOrder p) (ha : successive (p::t)) (he : (p::t).getLast? = some w.reverse)
    (hc : cost w p = t.length) {u v : α → Bool} (a : ∃ q ∈ p::t, Before q u)
    (b : ∃ q ∈ p::t, Before q v) : pairOK w u v := by
  induction t generalizing p with
  | nil =>
    apply front_ok
    exact path_front hw p [] hp ha he hc (by simpa using a) b
  | cons q t ih =>
    obtain ⟨m,hm,d⟩ := a
    rcases mem_cons.mp hm with rfl|hm
    · exact front_ok (path_front hw _ _ hp ha he hc d b)
    obtain ⟨n,hn,f⟩ := b
    rcases mem_cons.mp hn with rfl|hn
    · exact ok_sym (front_ok (path_front hw _ _ hp ha he hc f ⟨m,hm,d⟩))
    have ⟨_,hq⟩ := must_swap hw p q t ha he hc
    rw [successive] at ha
    rw [getLast?_cons_cons] at he
    exact ih q (move_order hp ha.1) ha.2 he hq ⟨m,hm,d⟩ ⟨n,hn,f⟩

end FlatRecognition
