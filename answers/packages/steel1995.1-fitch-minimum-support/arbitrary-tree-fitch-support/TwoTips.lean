module
public import SupportPlans

@[expose] public section
namespace FitchExtremum
open Finset

def shallow : Shape → ℕ
  | .tip => 0
  | .fork l s => min (shallow l) (shallow s) + 1

def perfect : ℕ → Shape
  | 0 => .tip
  | d+1 => .fork (perfect d) (perfect d)

@[simp] theorem shallow_perfect (d : ℕ) : shallow (perfect d) = d := by
  induction d <;> simp_all [shallow,perfect]

@[simp] theorem leaves_perfect (d : ℕ) : leaves (perfect d) = 2^d := by
  induction d <;> simp_all [leaves,perfect,pow_succ,Nat.mul_two]

theorem minimum_leaves (t : Shape) : 2^(shallow t) ≤ leaves t := by
  induction t with
  | tip => decide
  | fork l s il ir =>
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (min_le_left (shallow l) (shallow s))
    have b := Nat.pow_le_pow_right (n:=2) (by decide) (min_le_right (shallow l) (shallow s))
    simp only [shallow,pow_succ,leaves]
    omega

theorem minimum_leaves_eq (t : Shape) (e : leaves t = 2^(shallow t)) : t = perfect (shallow t) := by
  induction t with
  | tip => rfl
  | fork l s il ir =>
    let d := min (shallow l) (shallow s)
    have a : 2^d ≤ 2^(shallow l) := Nat.pow_le_pow_right (by decide) (min_le_left ..)
    have b : 2^d ≤ 2^(shallow s) := Nat.pow_le_pow_right (by decide) (min_le_right ..)
    have x := minimum_leaves l
    have y := minimum_leaves s
    change leaves l + leaves s = 2^(d+1) at e
    rw [pow_succ] at e
    have dl : shallow l=d := Nat.pow_right_injective (by decide : 1 < 2) (show 2^shallow l=2^d by omega)
    have ds : shallow s=d := Nat.pow_right_injective (by decide : 1 < 2) (show 2^shallow s=2^d by omega)
    change Shape.fork l s = Shape.fork (perfect d) (perfect d)
    exact congrArg₂ Shape.fork ((il (by omega)).trans (congrArg perfect dl))
      ((ir (by omega)).trans (congrArg perfect ds))

theorem plan_one_lower {r t u k} (hr : 0 < r) (p : Plan r t u k) :
    k=1 → shallow t + 1 ≤ u := by
  induction p with
  | tip => simp [shallow]
  | left _ _ ih => simp only [shallow]; omega
  | right _ _ ih => simp only [shallow]; omega
  | both p q _ _ => have := p.bounds hr; have := q.bounds hr; omega

theorem shortest_plan {r} (t : Shape) (h : shallow t < r) :
    Plan r t (shallow t+1) 1 := by
  induction t with
  | tip => exact .tip
  | fork l s il ir =>
    cases le_total (shallow l) (shallow s) with
    | inl le =>
      simp only [shallow,min_eq_left le] at h ⊢
      exact .left (il (by omega)) h
    | inr le =>
      simp only [shallow,min_eq_right le] at h ⊢
      exact .right (ir (by omega)) h

private theorem root_allocation {r l s k m} (hr : 0 < r) (p : Plan r (.fork l s) m k) (single : m=1) :
    ∃ u v i j, Plan r l u i ∧ Plan r s v j ∧ k=i+j ∧ u+v ≤ r+1 := by
  cases p with
  | left h _ => have := h.bounds hr; omega
  | right h _ => have := h.bounds hr; omega
  | both p q => exact ⟨_,_,_,_,p,q,rfl,by omega⟩

/-- Two copies suffice exactly when the two shortest paths fit in the non-target alphabet. -/
theorem two_iff (r : ℕ) (hr : 0 < r) (l s : Shape) :
    (∃ k ≤ 2, Plan r (.fork l s) 1 k) ↔ shallow l + shallow s < r := by
  constructor
  · rintro ⟨k,le,p⟩
    obtain ⟨u,v,i,j,pu,pv,e,m⟩ := root_allocation hr p rfl
    have := pu.bounds hr
    have := pv.bounds hr
    have := plan_one_lower hr pu (by omega)
    have := plan_one_lower hr pv (by omega)
    omega
  · intro d
    have p := Plan.both (shortest_plan l (r:=r) (by omega)) (shortest_plan s (r:=r) (by omega))
    have eq : max 1 ((shallow l+1)+(shallow s+1)-r) = 1 := by omega
    exact ⟨2,le_rfl,eq ▸ p⟩

theorem literal_two_iff {α : Type*} [Fintype α] [DecidableEq α] (a : α) (l s : Shape) :
    (∃ c : Coloring α (.fork l s), message c={a} ∧ count a c ≤ 2) ↔
      shallow l + shallow s < Fintype.card α :=
  (singleton_iff a _ _).trans (two_iff _ (Fintype.card_pos_iff.mpr ⟨a⟩) _ _)

def boundary (r : ℕ) := 2^(r/2) + 2^((r+1)/2)
def critical (r : ℕ) := Shape.fork (perfect (r/2)) (perfect ((r+1)/2))

@[simp] theorem leaves_critical (r : ℕ) : leaves (critical r) = boundary r := by
  simp [leaves,critical,boundary]

theorem boundary_strict : StrictMono boundary := by
  apply strictMono_nat_of_lt_succ
  intro r
  have h : (r+1+1)/2 = r/2 + 1 := by omega
  simp only [boundary,h,pow_succ]
  have : 0 < 2^(r/2) := by positivity
  omega

private theorem balanced_cost (a b : ℕ) (ab : a ≤ b) :
    boundary (a+b) ≤ 2^a+2^b ∧ (boundary (a+b) = 2^a+2^b → b ≤ a+1) := by
  induction b generalizing a with
  | zero =>
    obtain rfl : a=0 := by omega
    decide
  | succ b ih =>
    by_cases same : a=b+1
    · subst a
      have lo : ((b+1)+(b+1))/2 = b+1 := by omega
      have hi : ((b+1)+(b+1)+1)/2 = b+1 := by omega
      simp [boundary,lo,hi]
    by_cases adjacent : a=b
    · subst a
      have lo : (b+(b+1))/2 = b := by omega
      have hi : (b+(b+1)+1)/2 = b+1 := by omega
      simp [boundary,lo,hi]
    have bound := (ih (a+1) (by omega)).1
    have powlt : 2^a < 2^b := Nat.pow_lt_pow_right (by decide) (by omega)
    have e : a+(b+1) = (a+1)+b := by omega
    rw [e]
    rw [pow_succ] at bound ⊢
    omega

theorem split_minimum (a b : ℕ) : boundary (a+b) ≤ 2^a+2^b := by
  rcases le_total a b with le|le
  · exact (balanced_cost a b le).1
  · simpa [Nat.add_comm] using (balanced_cost b a le).1

def NeedsThree (r : ℕ) (t : Shape) := ¬∃ k ≤ 2, Plan r t 1 k

private def extend : Shape → Shape
  | .tip => .fork .tip .tip
  | .fork l s => .fork (extend l) s

private def pad (t : Shape) : ℕ → Shape
  | 0 => t
  | k+1 => extend (pad t k)

private theorem extend_size (t : Shape) : leaves (extend t) = leaves t + 1 := by
  induction t with
  | tip => rfl
  | fork l s il _ => simp [extend,leaves,il]; omega

private theorem extend_depth (t : Shape) : shallow t ≤ shallow (extend t) := by
  induction t with
  | tip => decide
  | fork l s il _ => simp only [extend,shallow]; omega

private theorem pad_info (t : Shape) (k : ℕ) :
    leaves (pad t k) = leaves t + k ∧ shallow t ≤ shallow (pad t k) := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    simp only [pad,extend_size]
    exact ⟨by omega,ih.2.trans (extend_depth _)⟩

/-- Exact first leaf count at which some shape cannot be forced with two target tips. -/
theorem obstruction_iff (r n : ℕ) (hr : 0 < r) :
    (∃ t, leaves t=n ∧ NeedsThree r t) ↔ boundary r ≤ n := by
  constructor
  · rintro ⟨t,sz,bad⟩
    cases t with
    | tip => exact (bad ⟨1,by decide,.tip⟩).elim
    | fork l s =>
      obtain d : r ≤ shallow l+shallow s := Nat.le_of_not_gt (fun h => bad ((two_iff _ hr l s).mpr h))
      exact (boundary_strict.monotone d).trans ((split_minimum _ _).trans
        (sz ▸ Nat.add_le_add (minimum_leaves l) (minimum_leaves s)))
  · intro bound
    let l := perfect (r/2)
    let s := pad (perfect ((r+1)/2)) (n-boundary r)
    have props := pad_info (perfect ((r+1)/2)) (n-boundary r)
    simp only [shallow_perfect,leaves_perfect] at props
    refine ⟨.fork l s,?_,?_⟩
    · simp only [leaves,l,s,leaves_perfect]
      rw [props.1]
      unfold boundary at *
      omega
    · intro p
      have h := (two_iff _ hr l s).mp p
      simp only [l,shallow_perfect] at h
      change r/2+shallow (pad _ _) < r at h
      omega

/-- On the first obstructing shape three copies attain a singleton. -/
theorem critical_three (r : ℕ) (hr : 0 < r) : Plan r (critical r) 1 3 := by
  let d := (r+1)/2
  obtain ⟨j,ej⟩ : ∃ j, d=j+1 := ⟨d-1,by dsimp [d]; omega⟩
  have one := shortest_plan (perfect (r/2)) (r:=r) (by simp; omega)
  have child := shortest_plan (perfect j) (r:=r) (by simp; dsimp [d] at ej; omega)
  simp only [shallow_perfect] at one child
  have both := Plan.both child child
  have q : max 1 ((j+1)+(j+1)-r)=1 := by dsimp [d] at ej; omega
  rw [q] at both
  have result := Plan.both one both
  have q' : max 1 ((r/2+1)+1-r)=1 := by omega
  rw [q'] at result
  change Plan r (.fork (perfect (r/2)) (perfect d)) 1 3
  rw [ej]
  exact result


private theorem equality_children {r : ℕ} (l s : Shape)
    (le : shallow l ≤ shallow s) (big : r ≤ shallow l+shallow s)
    (size : leaves l+leaves s = boundary r) :
    l=perfect (r/2) ∧ s=perfect ((r+1)/2) := by
  let a := shallow l
  let b := shallow s
  have bal := balanced_cost a b le
  have ra : boundary r ≤ boundary (a+b) := boundary_strict.monotone big
  have lsize : 2^a ≤ leaves l := minimum_leaves l
  have ssize : 2^b ≤ leaves s := minimum_leaves s
  have sum : boundary (a+b)=2^a+2^b := by omega
  have same : boundary r = boundary (a+b) := by omega
  have depth := boundary_strict.injective same
  have apart := bal.2 sum
  have n₁ : a = r/2 := by omega
  have n₂ : b = (r+1)/2 := by omega
  exact ⟨(minimum_leaves_eq l (by change leaves l=2^a; omega)).trans (congrArg perfect n₁),
    (minimum_leaves_eq s (by change leaves s=2^b; omega)).trans (congrArg perfect n₂)⟩

/-- Up to exchanging the root children, the first obstructing topology is unique. -/
theorem first_obstruction (r : ℕ) (hr : 0 < r) (t : Shape) (sz : leaves t=boundary r) :
    NeedsThree r t ↔ t=critical r ∨ t=.fork (perfect ((r+1)/2)) (perfect (r/2)) := by
  constructor
  · intro bad
    cases t with
    | tip => exact (bad ⟨1,by decide,.tip⟩).elim
    | fork l s =>
      have big : r ≤ shallow l+shallow s :=
        Nat.le_of_not_gt (fun h => bad ((two_iff _ hr l s).mpr h))
      rcases le_total (shallow l) (shallow s) with le|le
      · obtain ⟨x,y⟩ := equality_children l s le big sz
        exact Or.inl (congrArg₂ Shape.fork x y)
      · obtain ⟨x,y⟩ := equality_children (r:=r) s l le (by omega)
          (by change leaves l+leaves s=boundary r at sz; omega)
        exact Or.inr (congrArg₂ Shape.fork y x)
  · rintro (rfl|rfl) p
    · have := (two_iff _ hr _ _).mp p
      simp only [shallow_perfect] at this
      omega
    · have := (two_iff _ hr _ _).mp p
      simp only [shallow_perfect] at this
      omega

theorem nontrivial_minimum {r l s k} (hr : 0 < r) (p : Plan r (.fork l s) 1 k) :
    2 ≤ k := by
  obtain ⟨_,_,_,_,a,b,eq,_⟩ := root_allocation hr p rfl
  have := a.bounds hr; have := b.bounds hr; omega

/-- The literal minimum on the threshold topology is exactly three target tips. -/
theorem first_literal {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    let r := Fintype.card α
    (∃ c : Coloring α (critical r), message c={a} ∧ count a c=3) ∧
    ∀ c : Coloring α (critical r), message c={a} → 3 ≤ count a c := by
  let r := Fintype.card α
  have hr : 0 < r := Fintype.card_pos_iff.mpr ⟨a⟩
  refine ⟨realize a (critical_three r hr) {a} (mem_singleton_self a) (card_singleton a),?_⟩
  intro c hc
  by_contra! low
  have bad := (first_obstruction r hr (critical r) (leaves_critical r)).mpr (Or.inl rfl)
  apply bad
  exact (singleton_iff a _ 2).mp ⟨c,hc,by omega⟩

end FitchExtremum
