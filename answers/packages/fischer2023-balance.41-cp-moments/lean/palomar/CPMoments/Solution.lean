module
public import Mathlib

@[expose] public noncomputable section

namespace CPMoments
section
open scoped BigOperators
inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def branchWeight (M : Model) (s i : ℕ) : ℕ :=
  match M with
  | .uniform => 1
  | .yule => Nat.choose (s-2) (i-1)

def Tree.weight (M : Model) : Tree → ℕ
  | .leaf => 1
  | .fork l r => branchWeight M (l.size+r.size) l.size * l.weight M * r.weight M

def total (M : Model) (n : ℕ) : ℕ := ∑ t ∈ allTrees n, t.weight M
def average (M : Model) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  (∑ t ∈ allTrees n, (t.weight M : ℝ) * f t) / total M n
def h (x : ℕ) := 1+x.choose 2
def combine (x y : ℕ) := h (max x y)+min x y
def Tree.rank : Tree → ℕ
  | .leaf => 1
  | .fork l r => combine l.rank r.rank
def support (s : ℕ) := (allTrees s).image Tree.rank
def cuts (d : ℕ) := (Finset.Icc 1 d).biUnion support
abbrev Moments := ℕ → ℝ
def on (M : Model) (s : ℕ) (B : ℕ → Prop) (f : ℕ → ℕ) (j : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ allTrees s, if B t.rank then (t.weight M : ℝ)*(f t.rank : ℝ)^j else 0
def raw (M : Model) (s j : ℕ) := average M s (fun t => (t.rank : ℝ)^j)
def variance (M : Model) (s : ℕ) := raw M s 2 - (raw M s 1)^2
def prob (M : Model) (s x : ℕ) := average M s (fun t => if t.rank=x then 1 else 0)
def power (x j : ℕ) : ℝ := (x : ℝ)^j
def star (u v : Moments) (j : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (j+1), (j.choose d : ℝ)*u d*v (j-d)
def joint (M : Model) (i j : ℕ) (cond : ℕ → ℕ → Prop) (k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ allTrees i, ∑ b ∈ allTrees j, if cond a.rank b.rank then
    (a.weight M : ℝ)*b.weight M*(combine a.rank b.rank : ℝ)^k else 0
def boundary (M : Model) (i j x b k : ℕ) : ℝ :=
  let p := on M i (·=x) id 0
  let q := on M j (·=x) id 0
  star (power (h x)) (fun d => p*on M j (·≤b) id d + q*on M i (·≤b) id d) k -
   (if b=x then p*q*power (h x+x) k else 0)
def g (x : ℕ) := h x+1
def catRank (n : ℕ) := g^[n-5] 12
def pseudoRank (n : ℕ) := g^[n-5] 8
def thirdRank (n : ℕ) := g^[n-5] 6
def pcat (M : Model) (n : ℕ) := prob M n (catRank n)
def ppseudo (M : Model) (n : ℕ) := prob M n (pseudoRank n)
def remainder (M : Model) (n j : ℕ) : ℝ :=
  raw M n j-pcat M n*(catRank n : ℝ)^j-ppseudo M n*(pseudoRank n : ℝ)^j
end

section
open scoped BigOperators

theorem h_succ (x : ℕ) : h (x+1) = h x + x := by
  simp only [h, Nat.choose_succ_succ, Nat.choose_one_right]
  change 1 + (x+x.choose 2) = 1+x.choose 2+x
  omega

theorem h_monotone : Monotone h :=
  monotone_nat_of_le_succ fun n => by rw [h_succ]; omega

theorem h_strict {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : h x < h y := by
  have hb := h_monotone (show x+1 ≤ y by omega)
  rw [h_succ] at hb
  omega

theorem size_positive (t : Tree) : 1 ≤ t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp only [Tree.size]; omega

theorem rank_positive (t : Tree) : 1 ≤ t.rank := by
  cases t with
  | leaf => decide
  | fork l r => simp only [Tree.rank, combine, h]; omega

theorem combine_parent_cut {a c x b : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : b ≤ x) :
    combine a c ≤ h x+b ↔ max a c < x ∨ (max a c = x ∧ min a c ≤ b) := by
  let m := max a c
  let s := min a c
  have hsm : s ≤ m := by dsimp [s,m]; omega
  have hs : 1 ≤ s := by dsimp [s]; omega
  change h m+s ≤ h x+b ↔ m < x ∨ (m = x ∧ s ≤ b)
  rcases lt_trichotomy m x with hl | he | hg
  · have hbound := h_monotone (show m+1 ≤ x by omega)
    rw [h_succ] at hbound
    simp only [hl,true_or,iff_true]
    omega
  · rw [he]
    simp
  · have hbound := h_monotone (show x+1 ≤ m by omega)
    rw [h_succ] at hbound
    omega

theorem size_of_mem {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    match n with
    | 0 => simp [allTrees] at ht
    | 1 =>
      have he : t = .leaf := by simpa [allTrees] using ht
      simp [he,Tree.size]
    | n+2 =>
      rw [allTrees] at ht
      obtain ⟨i,_,him⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨⟨l,r⟩,hprod,rfl⟩ := Finset.mem_image.mp him
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp hprod
      have hv := i.isLt
      have hleft := ih (i.val+1) (by omega) hl
      have hright := ih (n+1-i.val) (by omega) hr
      simp only [Tree.size,hleft,hright]
      omega

theorem mem_at_size (t : Tree) : t ∈ allTrees t.size := by
  induction t with
  | leaf => simp [Tree.size,allTrees]
  | fork l r hl hr =>
    have hL := size_positive l
    have hR := size_positive r
    let n := l.size+r.size-2
    have htotal : (Tree.fork l r).size = n+2 := by
      simp only [Tree.size,n]; omega
    rw [htotal,allTrees]
    let i : Fin (n+1) := ⟨l.size-1,by dsimp [n]; omega⟩
    have hleft : i.val+1 = l.size := by dsimp [i]; omega
    have hright : n+1-i.val = r.size := by dsimp [n,i]; omega
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨(l,r),?_,rfl⟩⟩
    exact Finset.mem_product.mpr ⟨hleft.symm ▸ hl, hright.symm ▸ hr⟩

theorem sum_forks (n : ℕ) (f : Tree → ℝ) :
    (∑ t ∈ allTrees (n+2), f t) =
      ∑ i : Fin (n+1), ∑ a ∈ allTrees (i.val+1), ∑ b ∈ allTrees (n+1-i.val), f (.fork a b) := by
  classical
  let pieces := fun i : Fin (n+1) => ((allTrees (i.val+1)).product
    (allTrees (n+1-i.val))).image (fun p => Tree.fork p.1 p.2)
  have hd : ((Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint pieces := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨c,d⟩,hcd,he⟩ := Finset.mem_image.mp hj
    injection he with h₁ h₂
    change c = a at h₁
    have ha := size_of_mem (Finset.mem_product.mp hab).1
    have hc := size_of_mem (Finset.mem_product.mp hcd).1
    change a.size = i.val + 1 at ha
    change c.size = j.val + 1 at hc
    apply hij
    apply Fin.ext
    rw [← h₁,hc] at ha
    omega
  rw [allTrees, Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image (fun a _ b _ he => by
    obtain ⟨al,ar⟩ := a
    obtain ⟨bl,br⟩ := b
    injection he with hl hr
    change al = bl at hl
    change ar = br at hr
    subst bl
    subst br
    rfl)]
  exact Finset.sum_product _ _ _
end

section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem star_on (M : Model) (i j : ℕ) (P Q : ℕ → Prop) (f g : ℕ → ℕ) (k : ℕ) :
    star (on M i P f) (on M j Q g) k =
      ∑ a ∈ (allTrees i).filter (fun t => P t.rank),
        ∑ b ∈ (allTrees j).filter (fun t => Q t.rank),
          (a.weight M : ℝ) * b.weight M * ((f a.rank : ℝ) + g b.rank)^k := by
  classical
  let A := (allTrees i).filter (fun t => P t.rank)
  let B := (allTrees j).filter (fun t => Q t.rank)
  have ha (d : ℕ) : on M i P f d = ∑ a ∈ A, (a.weight M : ℝ)*(f a.rank : ℝ)^d := by
    simp [on, A, Finset.sum_filter]
  have hb (d : ℕ) : on M j Q g d = ∑ b ∈ B, (b.weight M : ℝ)*(g b.rank : ℝ)^d := by
    simp [on, B, Finset.sum_filter]
  simp only [star, ha, hb]
  trans ∑ d ∈ Finset.range (k+1), ∑ a ∈ A, ∑ b ∈ B,
    ((k.choose d : ℝ)*((a.weight M : ℝ)*(f a.rank : ℝ)^d))*
      ((b.weight M : ℝ)*(g b.rank : ℝ)^(k-d))
  · apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum (s := A), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = (a.weight M : ℝ)*b.weight M *
        ∑ d ∈ Finset.range (k+1), (f a.rank : ℝ)^d * (g b.rank : ℝ)^(k-d) * k.choose d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by rw [← add_pow]

theorem star_on_as_pairs (M : Model) (i j : ℕ) (P Q : ℕ → Prop) (f g : ℕ → ℕ)
    (k : ℕ) :
    star (on M i P f) (on M j Q g) k =
      ∑ a ∈ allTrees i, ∑ b ∈ allTrees j,
        if P a.rank ∧ Q b.rank then
          (a.weight M : ℝ) * b.weight M * ((f a.rank : ℝ) + g b.rank)^k
        else 0 := by
  classical
  rw [star_on, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a.rank <;> simp [h, Finset.sum_filter]

theorem rank_mem_cuts {D n : ℕ} (hn : 1 ≤ n) (hD : n ≤ D)
    {t : Tree} (ht : t ∈ allTrees n) : t.rank ∈ cuts D :=
  Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_Icc.mpr ⟨hn, hD⟩, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩

theorem openGap (M : Model) (D i j lo hi k : ℕ) (hi0 : 1 ≤ i) (hj0 : 1 ≤ j)
    (hsmall : min i j ≤ D) (hgap : ∀ a ∈ cuts D, ¬ (lo < a ∧ a < hi)) :
    joint M i j (fun a b => lo < max a b ∧ max a b < hi) k =
      star (on M i (fun r => lo < r ∧ r < hi) h) (on M j (· ≤ lo) id) k +
      star (on M j (fun r => lo < r ∧ r < hi) h) (on M i (· ≤ lo) id) k := by
  classical
  rw [star_on_as_pairs, star_on_as_pairs, Finset.sum_comm (s := allTrees j)]
  simp only [← Finset.sum_add_distrib]
  unfold joint
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hsplit : ¬ (lo < a.rank ∧ a.rank < hi) ∨ ¬ (lo < b.rank ∧ b.rank < hi) := by
    rcases min_le_iff.mp hsmall with hA | hB
    · exact Or.inl (hgap _ (rank_mem_cuts hi0 hA ha))
    · exact Or.inr (hgap _ (rank_mem_cuts hj0 hB hb))
  by_cases he : lo < max a.rank b.rank ∧ max a.rank b.rank < hi
  · by_cases hab : a.rank ≤ b.rank
    · have hmax := max_eq_right hab
      have hmin := min_eq_left hab
      have hbGap : lo < b.rank ∧ b.rank < hi := by simpa only [hmax] using he
      have haLo : a.rank ≤ lo := by
        rcases hsplit with hA | hB
        · omega
        · exact (hB hbGap).elim
      have yes : (lo < b.rank ∧ b.rank < hi) ∧ a.rank ≤ lo := ⟨hbGap,haLo⟩
      have no : ¬ ((lo < a.rank ∧ a.rank < hi) ∧ b.rank ≤ lo) := by omega
      rw [if_pos he, if_pos yes, if_neg no]
      simp only [combine, hmax, hmin, Nat.cast_add, id, zero_add]
      ring
    · have hab' := le_of_not_ge hab
      have hmax := max_eq_left hab'
      have hmin := min_eq_right hab'
      have haGap : lo < a.rank ∧ a.rank < hi := by simpa only [hmax] using he
      have hbLo : b.rank ≤ lo := by
        rcases hsplit with hA | hB
        · exact (hA haGap).elim
        · omega
      have yes : (lo < a.rank ∧ a.rank < hi) ∧ b.rank ≤ lo := ⟨haGap,hbLo⟩
      have no : ¬ ((lo < b.rank ∧ b.rank < hi) ∧ a.rank ≤ lo) := by omega
      rw [if_pos he, if_pos yes, if_neg no]
      simp only [combine, hmax, hmin, Nat.cast_add, id, add_zero]
  · have ha : ¬ ((lo < a.rank ∧ a.rank < hi) ∧ b.rank ≤ lo) := by omega
    have hb : ¬ ((lo < b.rank ∧ b.rank < hi) ∧ a.rank ≤ lo) := by omega
    rw [if_neg he, if_neg ha, if_neg hb, add_zero]

theorem star_scale_add (u v w : Moments) (p q : ℝ) (k : ℕ) :
    star u (fun d => p*v d+q*w d) k = p*star u v k + q*star u w k := by
  unfold star
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem star_fixed (M : Model) (n c k : ℕ) (P : ℕ → Prop) :
    star (power c) (on M n P id) k =
      ∑ t ∈ allTrees n, if P t.rank then (t.weight M : ℝ) * ((c : ℝ) + t.rank)^k else 0 := by
  have hleaf : allTrees 1 = {Tree.leaf} := by rw [allTrees]
  have hone : on M 1 (fun _ => True) (fun _ => c) = power c := by
    funext d
    simp [on, hleaf, power, Tree.weight]
  rw [← hone, star_on_as_pairs]
  simp [hleaf, Tree.weight]

private theorem power_zero_weight (M : Model) (n x : ℕ) :
    on M n (· = x) id 0 = ∑ t ∈ allTrees n, if t.rank = x then (t.weight M : ℝ) else 0 := by
  simp [on]

private theorem point_contribution (M : Model) (i j x k : ℕ) (P : ℕ → Prop) :
    on M i (· = x) id 0 * star (power (h x)) (on M j P id) k =
      ∑ a ∈ allTrees i, ∑ c ∈ allTrees j, if a.rank=x ∧ P c.rank then
        (a.weight M : ℝ)*c.weight M*((h x : ℝ)+c.rank)^k else 0 := by
  rw [star_fixed, power_zero_weight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases ha : a.rank=x <;> by_cases hc : P c.rank <;> simp [ha,hc] <;> ring

private theorem diagonal_contribution (M : Model) (i j x k : ℕ) :
    on M i (· = x) id 0 * on M j (· = x) id 0 * power (h x+x) k =
      ∑ a ∈ allTrees i, ∑ c ∈ allTrees j, if a.rank=x ∧ c.rank=x then
        (a.weight M : ℝ)*c.weight M*((h x : ℝ)+x)^k else 0 := by
  rw [power_zero_weight, power_zero_weight, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases ha : a.rank=x <;> by_cases hc : c.rank=x <;> simp [ha,hc,power]

private theorem boundary_pair (a c x b k : ℕ) (W : ℝ) (hb : b ≤ x) :
    (if max a c=x ∧ min a c≤b then W*(combine a c : ℝ)^k else 0) =
      (if a=x ∧ c≤b then W*((h x : ℝ)+c)^k else 0) +
      (if c=x ∧ a≤b then W*((h x : ℝ)+a)^k else 0) -
      (if b=x ∧ a=x ∧ c=x then W*((h x : ℝ)+x)^k else 0) := by
  by_cases ha : a=x
  · subst a
    by_cases hc : c=x
    · subst c
      by_cases ht : b=x
      · subst b
        simp [combine]
      · have hlt : ¬ x ≤ b := by omega
        simp [ht,hlt]
    · by_cases hcB : c≤b
      · simp [combine,max_eq_left (hcB.trans hb),min_eq_right (hcB.trans hb),hc,hcB]
      · rcases le_total x c with hxc | hcx
        · simp [max_eq_right hxc,hc,hcB]
        · simp [max_eq_left hcx,min_eq_right hcx,hc,hcB]
  · by_cases hc : c=x
    · subst c
      by_cases haB : a≤b
      · simp [combine,max_eq_right (haB.trans hb),min_eq_left (haB.trans hb),ha,haB]
      · rcases le_total a x with hax | hxa
        · simp [max_eq_right hax,min_eq_left hax,ha,haB]
        · simp [max_eq_left hxa,ha,haB]
    · rcases le_total a c with h | h
      · simp [max_eq_right h,ha,hc]
      · simp [max_eq_left h,ha,hc]

theorem pointBoundary (M : Model) (i j x b k : ℕ) (hb : b ≤ x) :
    joint M i j (fun a c => max a c=x ∧ min a c≤b) k = boundary M i j x b k := by
  dsimp only [boundary]
  rw [star_scale_add, point_contribution, point_contribution, diagonal_contribution,
    Finset.sum_comm (s := allTrees j)]
  by_cases hx : b=x
  · simp only [hx, true_and, if_true] at *
    simp only [joint, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun c _ =>
      by simpa [mul_comm,mul_left_comm,mul_assoc] using boundary_pair a.rank c.rank x x k ((a.weight M : ℝ)*c.weight M) le_rfl
  · simp only [if_neg hx, sub_zero, ← Finset.sum_add_distrib]
    unfold joint
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun c _ =>
      by simpa [hx,mul_comm,mul_left_comm,mul_assoc] using boundary_pair a.rank c.rank x b k ((a.weight M : ℝ)*c.weight M) hb

theorem finiteMoments (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    raw M n 1 = on M n (fun _ => True) id 1 / total M n ∧
      variance M n = on M n (fun _ => True) id 2 / total M n -
        (on M n (fun _ => True) id 1 / total M n)^2 := by
  simp [raw, variance, average, on]

theorem parentCut (M : Model) (n x b k : ℕ) (hn : 2 ≤ n) (hx : 1 ≤ b ∧ b ≤ x) :
    on M n (· ≤ h x + b) id k =
      ∑ i ∈ Finset.Ico 1 n, (branchWeight M n i : ℝ) *
        (joint M i (n-i) (fun a c => max a c < x) k + boundary M i (n-i) x b k) := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  unfold on
  rw [sum_forks, Finset.sum_Ico_eq_sum_range]
  have hm : m+2-1 = m+1 := by omega
  rw [hm, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hs : m+2-(1+i.val)=m+1-i.val := by omega
  rw [hs, Nat.add_comm 1 i.val, ← pointBoundary _ _ _ _ _ _ hx.2]
  unfold joint
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  have hsize : a.size+c.size = m+2 := by
    rw [size_of_mem ha,size_of_mem hc]
    omega
  rw [size_of_mem ha] at hsize
  simp only [Tree.rank, Tree.weight, size_of_mem ha, hsize, Nat.cast_mul, id]
  have he := combine_parent_cut (x:=x) (b:=b) (rank_positive a) (rank_positive c) hx.2
  by_cases hlt : max a.rank c.rank < x
  · have hne : max a.rank c.rank ≠ x := ne_of_lt hlt
    simp [he,hlt,hne,mul_assoc]
  · by_cases hEq : max a.rank c.rank=x ∧ min a.rank c.rank≤b
    · simp [he,hlt,hEq,mul_assoc]
    · simp only [he,hlt,hEq,false_or,if_false,add_zero,mul_zero]
end

section
def Tree.height : Tree → ℕ
  | .leaf => 0
  | .fork l r => max l.height r.height + 1

def catHeight (j : ℕ) : ℕ := g^[j] 1

theorem catHeight_succ (j : ℕ) : catHeight (j+1) = g (catHeight j) := by
  simp only [catHeight, Function.iterate_succ_apply']

theorem g_monotone : Monotone g :=
  fun _ _ hle => Nat.add_le_add_right (h_monotone hle) 1

theorem catHeight_pos (j : ℕ) : 1 ≤ catHeight j := by
  cases j with
  | zero => decide
  | succ n => rw [catHeight_succ]; unfold g h; omega

theorem catHeight_mono : Monotone catHeight := by
  apply monotone_nat_of_le_succ
  intro n
  rw [catHeight_succ]
  have hx := catHeight_pos n
  have hstep := h_succ (catHeight n-1)
  rw [Nat.sub_add_cancel hx] at hstep
  have hbase : 1 ≤ h (catHeight n-1) := by simp [h]
  unfold g
  omega

theorem rank_height_interval (t : Tree) :
    catHeight t.height ≤ t.rank ∧ t.rank < catHeight (t.height+1) := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    let d := max l.height r.height
    change catHeight (d+1) ≤ combine l.rank r.rank ∧
      combine l.rank r.rank < catHeight (d+1+1)
    have hlo : catHeight d ≤ max l.rank r.rank := by
      rcases le_total l.height r.height with h | h
      · dsimp [d]; rw [max_eq_right h]; exact hr.1.trans (le_max_right _ _)
      · dsimp [d]; rw [max_eq_left h]; exact hl.1.trans (le_max_left _ _)
    have hlhi := hl.2.trans_le (catHeight_mono (Nat.add_le_add_right (le_max_left l.height r.height) 1))
    have hrhi := hr.2.trans_le (catHeight_mono (Nat.add_le_add_right (le_max_right l.height r.height) 1))
    have hhi : max l.rank r.rank + 1 ≤ catHeight (d+1) := by
      change l.rank < catHeight (d+1) at hlhi
      change r.rank < catHeight (d+1) at hrhi
      omega
    have hlo' := h_monotone hlo
    have hhi' := h_monotone hhi
    rw [h_succ] at hhi'
    have hmin : 1 ≤ min l.rank r.rank := by
      have := rank_positive l
      have := rank_positive r
      omega
    rw [catHeight_succ d, catHeight_succ (d+1)]
    unfold combine g
    omega

def graftOne (t : Tree) : Tree := .fork t .leaf

theorem graftOne_rank (t : Tree) : (graftOne t).rank = g t.rank := by
  have ht := rank_positive t
  simp only [graftOne, Tree.rank, combine, g, max_eq_left ht, min_eq_right ht]

theorem iterated_graft_size_rank (t : Tree) (j : ℕ) :
    (graftOne^[j] t).size = t.size+j ∧ (graftOne^[j] t).rank = g^[j] t.rank := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',graftOne_rank,ih.2]
    constructor
    · simp [graftOne,Tree.size,ih.1,Nat.add_assoc]
    · rfl

def cherry : Tree := .fork .leaf .leaf

def leadingSeeds : Tree × Tree × Tree :=
  (graftOne (graftOne (graftOne cherry)), graftOne (.fork cherry cherry),
    .fork (graftOne cherry) cherry)

theorem leading_seeds :
    leadingSeeds.1.size = 5 ∧ leadingSeeds.2.1.size = 5 ∧ leadingSeeds.2.2.size = 5 ∧
    leadingSeeds.1.rank = 12 ∧ leadingSeeds.2.1.rank = 8 ∧ leadingSeeds.2.2.rank = 6 := by
  decide

theorem leading_ranks_attained (n : ℕ) (hn : 5 ≤ n) :
    catRank n ∈ support n ∧ pseudoRank n ∈ support n ∧ thirdRank n ∈ support n := by
  have H (t : Tree) (hsize : t.size=5) (r : ℕ) (hrank : t.rank=r) :
      g^[n-5] r ∈ support n := by
    let u := graftOne^[n-5] t
    have hu := iterated_graft_size_rank t (n-5)
    have hsizeU : u.size = t.size+(n-5) := hu.1
    have hs : u.size=n := by omega
    -- The orientation is immaterial to rank, but supplies a member of the plane enumeration.
    have hm : u ∈ allTrees n := hs ▸ mem_at_size u
    exact Finset.mem_image.mpr ⟨u,hm,by simpa [u,hrank] using hu.2⟩
  obtain ⟨ha,hb,hc,hr,hs,ht⟩ := leading_seeds
  exact ⟨H _ ha _ hr, H _ hb _ hs, H _ hc _ ht⟩

theorem leading_ranks_strict (n : ℕ) :
    thirdRank n < pseudoRank n ∧ pseudoRank n < catRank n := by
  suffices E : ∀ j, 1 ≤ g^[j] 6 ∧ g^[j] 6 < g^[j] 8 ∧ g^[j] 8 < g^[j] 12 by
    exact (E (n-5)).2
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    have hf : 1 ≤ g^[j] 8 := by omega
    exact ⟨by unfold g h; omega, Nat.add_lt_add_right (h_strict ih.1 ih.2.1) 1,
      Nat.add_lt_add_right (h_strict hf ih.2.2) 1⟩
end

section
open scoped BigOperators

private theorem prob_numerator_mul (M : Model) (n a j : ℕ) :
    (∑ t ∈ allTrees n, if t.rank = a then (t.weight M : ℝ)*(t.rank : ℝ)^j else 0) /
      total M n = prob M n a * (a : ℝ)^j := by
  unfold prob average
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.rank = a <;> simp [ht]

theorem raw_two_atoms (M : Model) (n j a b : ℕ) (hab : a ≠ b) :
    raw M n j =
      prob M n a * (a : ℝ)^j + prob M n b * (b : ℝ)^j +
        on M n (fun r => r ≠ a ∧ r ≠ b) id j / total M n := by
  classical
  have hsum : (∑ t ∈ allTrees n, (t.weight M : ℝ)*(t.rank : ℝ)^j) =
      (∑ t ∈ allTrees n, if t.rank = a then (t.weight M : ℝ)*(t.rank : ℝ)^j else 0) +
      (∑ t ∈ allTrees n, if t.rank = b then (t.weight M : ℝ)*(t.rank : ℝ)^j else 0) +
       on M n (fun r => r ≠ a ∧ r ≠ b) id j := by
    simp only [on, id, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ha : t.rank = a
    · have hb : t.rank ≠ b := fun h => hab (ha.symm.trans h)
      simp [ha, hab]
    · by_cases hb : t.rank = b <;> simp [ha, hb, hab.symm]
  unfold raw average
  rw [hsum, add_div, add_div, prob_numerator_mul, prob_numerator_mul]

theorem finiteRemainder_of_rank_cut (M : Model) (n j : ℕ)
    (horder : pseudoRank n < catRank n)
    (hcut : ∀ r ∈ support n, r ≤ thirdRank n ∨ r = pseudoRank n ∨ r = catRank n) :
    0 ≤ remainder M n j ∧ remainder M n j ≤ (thirdRank n : ℝ)^j := by
  classical
  let B := fun r => r ≠ catRank n ∧ r ≠ pseudoRank n
  have hR : remainder M n j = on M n B id j / total M n := by
    unfold remainder pcat ppseudo
    rw [raw_two_atoms M n j _ _ (Nat.ne_of_gt horder)]
    ring
  have hzero : 0 ≤ on M n B id j := by
    unfold on
    apply Finset.sum_nonneg
    intro t _
    split_ifs <;> positivity
  rw [hR]
  refine ⟨div_nonneg hzero (Nat.cast_nonneg _),?_⟩
  by_cases hN : total M n = 0
  · simp [hN]
  have hpos : (0 : ℝ) < total M n := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_iff₀ hpos).2
  unfold on
  simp only [total, Nat.cast_sum, Finset.mul_sum, id]
  apply Finset.sum_le_sum
  intro t ht
  by_cases hb : B t.rank
  · have hr : t.rank ≤ thirdRank n := by
      have hs : t.rank ∈ support n := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rcases hcut t.rank hs with h | h | h
      · exact h
      · exact (hb.2 h).elim
      · exact (hb.1 h).elim
    rw [ite_eq_left hb, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr) _) (Nat.cast_nonneg _)
  · rw [ite_eq_right hb]
    positivity

theorem variance_residual_identity (M : Model) (n : ℕ) :
    variance M n - pcat M n*(1-pcat M n)*(catRank n : ℝ)^2 =
      -2*pcat M n*ppseudo M n*catRank n*pseudoRank n +
      ppseudo M n*(1-ppseudo M n)*(pseudoRank n : ℝ)^2 + remainder M n 2 -
      2*(pcat M n*catRank n + ppseudo M n*pseudoRank n)*remainder M n 1 -
      (remainder M n 1)^2 := by
  unfold remainder variance
  ring
end

end CPMoments
