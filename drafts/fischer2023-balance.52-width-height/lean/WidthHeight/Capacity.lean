module

public import MaximumWidth.Extremum
import Mathlib.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace WidthHeight
open MaximumWidth

-- BEGIN SHARED DEFINITIONS
/-- Largest possible leaf count at height at most h, with j internal
vertices at depth k. The theorem below assumes k < h. -/
def capacity (h k j : ℕ) : ℕ := 2^k + (2^(h-k)-1)*j

def comb : ℕ → Binary
  | 0 => .leaf
  | e+1 => .fork (comb e) .leaf

/-- Extend one deepest root-to-leaf path by e edges. -/
def stretch : Binary → ℕ → Binary
  | .leaf, e => comb e
  | .fork a b, e =>
      if height b ≤ height a then .fork (stretch a e) b
      else .fork a (stretch b e)
-- END SHARED DEFINITIONS

theorem height_add_one_le_leaves (t : Binary) : height t+1 ≤ leaves t := by
  induction t with
  | leaf => decide
  | fork a b ia ib =>
    have pa := leaves_pos a
    have pb := leaves_pos b
    simp only [height, leaves]
    omega

theorem leaves_le_height_capacity (t : Binary) : leaves t ≤ 2^(height t) := by
  induction t with
  | leaf => decide
  | fork a b ia ib =>
    have aBound : 2^(height a) ≤ 2^(max (height a) (height b)) :=
      (pow_right_mono₀ (by decide : 1 ≤ (2:ℕ))) (le_max_left _ _)
    have bBound : 2^(height b) ≤ 2^(max (height a) (height b)) :=
      (pow_right_mono₀ (by decide : 1 ≤ (2:ℕ))) (le_max_right _ _)
    simp only [leaves, height, pow_succ, Nat.mul_two]
    omega

theorem leaves_le_capacity_at_height (t : Binary) (h : ℕ) (ht : height t ≤ h) :
    leaves t ≤ 2^h :=
  (leaves_le_height_capacity t).trans
    ((pow_right_mono₀ (by decide : 1 ≤ (2:ℕ))) ht)

/-- A nonfull tree can be enlarged by a single leaf without exceeding h.
The construction splits an existing leaf, so height never decreases. -/
theorem grow_free (h : ℕ) (t : Binary) (ht : height t ≤ h) (room : leaves t < 2^h) :
    ∃ u : Binary, leaves u=leaves t+1 ∧ height t≤height u ∧ height u≤h := by
  induction h generalizing t with
  | zero =>
    have p := leaves_pos t
    norm_num at room
    omega
  | succ h ih =>
    cases t with
    | leaf =>
      refine ⟨.fork .leaf .leaf, rfl, ?_, ?_⟩ <;> simp [height]
    | fork a b =>
      have ha : height a≤h := by simp only [height] at ht; omega
      have hb : height b≤h := by simp only [height] at ht; omega
      have ca := leaves_le_capacity_at_height a h ha
      have cb := leaves_le_capacity_at_height b h hb
      simp only [leaves, pow_succ, Nat.mul_two] at room
      by_cases ra : leaves a < 2^h
      · obtain ⟨u, nu, old, new⟩ := ih a ha ra
        refine ⟨.fork u b, ?_, ?_, ?_⟩
        · simp [leaves, nu, Nat.add_right_comm]
        · simp only [height]; omega
        · simp only [height]; omega
      · have rb : leaves b < 2^h := by omega
        obtain ⟨u, nu, old, new⟩ := ih b hb rb
        refine ⟨.fork a u, ?_, ?_, ?_⟩
        · simp [leaves, nu, Nat.add_assoc]
        · simp only [height]; omega
        · simp only [height]; omega

theorem capacity_fork (h k a b : ℕ) :
    capacity (h+1) (k+1) (a+b) = capacity h k a + capacity h k b := by
  simp [capacity, pow_succ, Nat.mul_add, Nat.mul_two,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem capacity_root (h : ℕ) : capacity h 0 1 = 2^h := by
  have p := Nat.two_pow_pos h
  simp only [capacity, pow_zero, Nat.sub_zero, Nat.mul_one]
  omega

/-- The sharp upper leaf budget for a prescribed positive-depth frontier.
The inequality is valid also for an empty frontier. -/
theorem leaf_capacity (t : Binary) (h k : ℕ) (ht : height t≤h) (kh : k<h) :
    leaves t ≤ capacity h k (live t k) := by
  induction t generalizing h k with
  | leaf =>
    have p := Nat.two_pow_pos k
    simp only [leaves, live, capacity, Nat.mul_zero, Nat.add_zero]
    omega
  | fork a b ia ib =>
    cases k with
    | zero =>
      simpa only [live, capacity_root] using leaves_le_capacity_at_height (.fork a b) h ht
    | succ k =>
      cases h with
      | zero => omega
      | succ h =>
        have ha : height a≤h := by simp only [height] at ht; omega
        have hb : height b≤h := by simp only [height] at ht; omega
        have ba := ia h k ha (by omega)
        have bb := ib h k hb (by omega)
        simpa only [leaves, live, capacity_fork] using Nat.add_le_add ba bb

/-- Below the upper budget, an allowed one-leaf split exists. Splits at
depth k are forbidden; all other splits below h preserve live(t,k). -/
theorem grow_preserving_frontier (t : Binary) (h k : ℕ)
    (ht : height t≤h) (kh : k<h)
    (room : leaves t < capacity h k (live t k)) :
    ∃ u : Binary, leaves u=leaves t+1 ∧ height t≤height u ∧
      height u≤h ∧ live u k=live t k := by
  induction t generalizing h k with
  | leaf =>
    cases k with
    | zero => simp [leaves, live, capacity] at room
    | succ k =>
      refine ⟨.fork .leaf .leaf, rfl, ?_, ?_, ?_⟩
      · simp [height]
      · simp only [height]; omega
      · simp [live]
  | fork a b ia ib =>
    cases k with
    | zero =>
      have r : leaves (.fork a b)<2^h := by simpa only [live,capacity_root] using room
      obtain ⟨u,nu,old,new⟩ := grow_free h (.fork a b) ht r
      cases u with
      | leaf =>
        have pa := leaves_pos a
        have pb := leaves_pos b
        simp only [leaves] at nu
        omega
      | fork x y => exact ⟨.fork x y,nu,old,new,rfl⟩
    | succ k =>
      cases h with
      | zero => omega
      | succ h =>
        have ha : height a≤h := by simp only [height] at ht; omega
        have hb : height b≤h := by simp only [height] at ht; omega
        have ca := leaf_capacity a h k ha (by omega)
        have cb := leaf_capacity b h k hb (by omega)
        simp only [leaves,live,capacity_fork] at room
        by_cases ra : leaves a < capacity h k (live a k)
        · obtain ⟨u,nu,old,new,front⟩ := ia h k ha (by omega) ra
          refine ⟨.fork u b,?_,?_,?_,?_⟩
          · simp [leaves,nu,Nat.add_right_comm]
          · simp only [height]; omega
          · simp only [height]; omega
          · simp [live,front]
        · have rb : leaves b < capacity h k (live b k) := by omega
          obtain ⟨u,nu,old,new,front⟩ := ib h k hb (by omega) rb
          refine ⟨.fork a u,?_,?_,?_,?_⟩
          · simp [leaves,nu,Nat.add_assoc]
          · simp only [height]; omega
          · simp only [height]; omega
          · simp [live,front]

/-- Every intervening integral leaf budget is attained, not only the two
endpoints. This is an induction on the actual number of leaf splits. -/
theorem fill_preserving_frontier (t : Binary) (h k extra : ℕ)
    (ht : height t≤h) (kh : k<h) :
    leaves t+extra ≤ capacity h k (live t k) →
    ∃ u : Binary, leaves u=leaves t+extra ∧ height t≤height u ∧
      height u≤h ∧ live u k=live t k := by
  induction extra with
  | zero => exact fun _ => ⟨t,by omega,le_rfl,ht,rfl⟩
  | succ e ih =>
    intro budget
    obtain ⟨u,nu,old,new,front⟩ := ih (by omega)
    have room : leaves u < capacity h k (live u k) := by rw [front]; omega
    obtain ⟨v,nv,up,bound,front'⟩ := grow_preserving_frontier u h k new kh room
    exact ⟨v,by omega,old.trans up,bound,front'.trans front⟩

theorem trim_live (t : Binary) (k : ℕ) : live (trim (k+1) t) k=live t k := by
  induction k generalizing t with
  | zero => cases t <;> rfl
  | succ k ih => cases t <;> simp [trim,live,ih]

theorem trim_height (t : Binary) (d : ℕ) : height (trim d t)≤d := by
  induction d generalizing t with
  | zero => simp [trim,height]
  | succ d ih =>
    cases t with
    | leaf => simp [trim,height]
    | fork a b =>
      have ha := ih a
      have hb := ih b
      simp only [trim,height]
      omega

theorem trim_leaves (t : Binary) (d : ℕ) : leaves (trim d t)≤leaves t := by
  induction d generalizing t with
  | zero => simpa [trim,leaves] using Nat.succ_le_of_lt (leaves_pos t)
  | succ d ih =>
    cases t with
    | leaf => simp [trim,leaves]
    | fork a b => simpa [trim,leaves] using Nat.add_le_add (ih a) (ih b)

/-- A path below the cut uses at least one additional leaf per edge. -/
theorem trim_depth_loss (t : Binary) (d : ℕ) :
    height t+leaves (trim d t) ≤ leaves t+d := by
  induction d generalizing t with
  | zero => simpa [trim,leaves] using height_add_one_le_leaves t
  | succ d ih =>
    cases t with
    | leaf => simp [height,trim,leaves]
    | fork a b =>
      have ba := ih a
      have bb := ih b
      have ta := trim_leaves a d
      have tb := trim_leaves b d
      simp only [height,trim,leaves]
      omega

theorem frontier_height (t : Binary) (k : ℕ) (pos : 0<live t k) : k+1≤height t := by
  by_contra! below
  have z := width_above_height t (k+1) below
  rw [width_succ] at z
  omega

/-- The old minimum-frontier constructor can be chosen at its cut height. -/
theorem minimum_frontier_at_height (k j : ℕ) (pos : 0<j) (fits : j≤2^k) :
    ∃ t : Binary, live t k=j ∧ leaves t=levelCost k j ∧ height t=k+1 := by
  obtain ⟨u,front,_,size⟩ := minimal_frontier k j fits
  let t := trim (k+1) u
  have jt : live t k=j := (trim_live u k).trans front
  have hi := trim_leaves u (k+1)
  obtain ⟨_,weightBound,leafBound⟩ := frontier_bounds t k
  have exactSize : leaves t=levelCost k j := by
    rw [jt] at weightBound leafBound
    dsimp [levelCost]
    change leaves t≤leaves u at hi
    rw [size] at hi
    unfold levelCost at hi
    omega
  have hh := trim_height u (k+1)
  have lo := frontier_height t k (by rwa [jt])
  exact ⟨t,jt,exactSize,by change height t≤k+1 at hh; omega⟩

theorem comb_spec (e : ℕ) : leaves (comb e)=e+1 ∧ height (comb e)=e := by
  induction e with
  | zero => exact ⟨rfl,rfl⟩
  | succ e ih => simp [comb,leaves,height,ih.1,ih.2,Nat.add_assoc]

theorem stretch_spec (t : Binary) (e : ℕ) :
    leaves (stretch t e)=leaves t+e ∧ height (stretch t e)=height t+e ∧
      ∀ k<height t, live (stretch t e) k=live t k := by
  induction t with
  | leaf =>
    obtain ⟨n,h⟩ := comb_spec e
    refine ⟨?_,?_,?_⟩
    · simpa [stretch,leaves,Nat.add_comm] using n
    · simpa [stretch,height] using h
    · intro k hk; simp [height] at hk
  | fork a b ia ib =>
    by_cases choose : height b≤height a
    · have resulting : height b≤height (stretch a e) := by rw [ia.2.1]; omega
      refine ⟨?_,?_,?_⟩
      · simp [stretch,choose,leaves,ia.1,Nat.add_right_comm]
      · simp [stretch,choose,height,max_eq_left choose,max_eq_left resulting,
          ia.2.1,Nat.add_right_comm]
      · intro k hk
        cases k with
        | zero => simp [stretch,choose,live]
        | succ k =>
          have smaller : k<height a := by simp only [height,max_eq_left choose] at hk; omega
          simp [stretch,choose,live,ia.2.2 k smaller]
    · have other : height a≤height b := by omega
      have resulting : height a≤height (stretch b e) := by rw [ib.2.1]; omega
      refine ⟨?_,?_,?_⟩
      · simp [stretch,choose,leaves,ib.1,Nat.add_assoc]
      · simp [stretch,choose,height,max_eq_right other,max_eq_right resulting,
          ib.2.1,Nat.add_right_comm]
      · intro k hk
        cases k with
        | zero => simp [stretch,choose,live]
        | succ k =>
          have smaller : k<height b := by simp only [height,max_eq_right other] at hk; omega
          simp [stretch,choose,live,ib.2.2 k smaller]

/-- Exact leaf-height-frontier feasibility, for all finite rooted binary
trees. Both directions concern actual Binary trees, not a profile promise. -/
theorem exact_height_frontier (n h k j : ℕ) (pos : 0<j) (kh : k<h) :
    (∃ t : Binary, leaves t=n ∧ height t=h ∧ width t (k+1)=2*j) ↔
      j≤2^k ∧ levelCost k j+(h-k-1)≤n ∧ n≤capacity h k j := by
  constructor
  · rintro ⟨t,nt,ht,wt⟩
    have jt : live t k=j := by rw [width_succ] at wt; omega
    have cap := leaf_capacity t h k (by omega) kh
    obtain ⟨fits,_,_⟩ := frontier_bounds t k
    have cutFront : live (trim (k+1) t) k=j := (trim_live t k).trans jt
    obtain ⟨_,low,cutBudget⟩ := frontier_bounds (trim (k+1) t) k
    have loss := trim_depth_loss t (k+1)
    rw [jt] at fits cap
    rw [cutFront] at low cutBudget
    unfold levelCost
    exact ⟨fits,by omega,by omega⟩
  · rintro ⟨fits,low,high⟩
    obtain ⟨t,jt,nt,ht⟩ := minimum_frontier_at_height k j pos fits
    let e := h-k-1
    let u := stretch t e
    have stretched := stretch_spec t e
    have ju : live u k=j := (stretched.2.2 k (by omega)).trans jt
    have hu : height u=h := by change height (stretch t e)=h; rw [stretched.2.1,ht]; dsimp [e]; omega
    have nu : leaves u=levelCost k j+e := by change leaves (stretch t e)=_; rw [stretched.1,nt]
    have small : leaves u≤n := by rw [nu]; exact low
    obtain ⟨v,nv,old,new,jv⟩ := fill_preserving_frontier u h k (n-leaves u)
      (by omega) kh (by rw [ju]; omega)
    refine ⟨v,by omega,by omega,?_⟩
    rw [width_succ,jv,ju]

end WidthHeight
