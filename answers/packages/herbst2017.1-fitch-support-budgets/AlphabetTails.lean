import AlphabetBounds

namespace SupportBudgets

/-- A line with slope divisible by 2^d. The same M bounds the intercept and,
one step earlier, the final possible crossing with another such line. -/
def LinearTail (d M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a b : ℕ, b ≤ M ∧ ∀ t, M+1 ≤ t → f t = 2^d*a*t+b

private theorem line_compare (a b c e M : ℕ) (hb : b≤M) (he : e≤M) :
    (∀ t, M+1≤t → a*t+b≤c*t+e) ∨ (∀ t, M+1≤t → c*t+e≤a*t+b) := by
  have lt_case (x y b' e' : ℕ) (xy : x<y) (bound : b'≤M) (t : ℕ) (large : M+1≤t) :
      x*t+b'≤y*t+e' := by
    have slope := Nat.mul_le_mul_right t (show x+1≤y by omega)
    rw [Nat.add_mul,one_mul] at slope
    omega
  rcases lt_trichotomy a c with lt|eq|gt
  · exact Or.inl (lt_case _ _ _ _ lt hb)
  · subst c; rcases le_total b e with h|h
    · exact Or.inl (fun _ _ => Nat.add_le_add_left h _)
    · exact Or.inr (fun _ _ => Nat.add_le_add_left h _)
  · exact Or.inr (lt_case _ _ _ _ gt he)

private theorem weaken {d q M N : ℕ} {f : ℕ → ℕ}
    (rounded : q≤d) (later : M≤N) (H : LinearTail d M f) : LinearTail q N f := by
  obtain ⟨a,b,hb,line⟩ := H
  refine ⟨2^(d-q)*a,b,hb.trans later,?_⟩
  intro t large
  rw [line t (by omega),show (2:ℕ)^d=2^q*2^(d-q) by rw [← pow_add]; congr 1; omega]
  ring

private theorem const_tail (d c : ℕ) : LinearTail d c (fun _ => c) :=
  ⟨0,c,le_rfl,fun _ _ => by simp⟩

private theorem add_tail {d M N : ℕ} {f g : ℕ → ℕ}
    (F : LinearTail d M f) (G : LinearTail d N g) : LinearTail d (M+N) (fun t => f t+g t) := by
  obtain ⟨a,b,hb,fa⟩ := F
  obtain ⟨c,e,he,ga⟩ := G
  refine ⟨a+c,b+e,Nat.add_le_add hb he,?_⟩
  intro t large
  dsimp only
  rw [fa t (by omega), ga t (by omega)]; ring

private theorem half_tail {d M : ℕ} {f : ℕ → ℕ}
    (F : LinearTail (d+1) M f) : LinearTail d M (fun t => f t/2) := by
  obtain ⟨a,b,hb,fa⟩ := F
  refine ⟨a,b/2,(Nat.div_le_self _ _).trans hb,?_⟩
  intro t large
  simp only [fa t large]
  rw [show (2:ℕ)^(d+1)*a*t+b=2*(2^d*a*t)+b by rw [pow_succ]; ring]
  simp [Nat.mul_add_div]

private theorem minmax_tail {d M : ℕ} {f g : ℕ → ℕ} (F : LinearTail d M f) (G : LinearTail d M g) :
    LinearTail d M (fun t => min (f t) (g t)) ∧ LinearTail d M (fun t => max (f t) (g t)) := by
  obtain ⟨a,b,hb,fa⟩ := F
  obtain ⟨c,e,he,ga⟩ := G
  rcases line_compare (2^d*a) b (2^d*c) e M hb he with low|high
  · exact ⟨⟨a,b,hb,fun t ht => by simp only [fa t ht,ga t ht,min_eq_left (low t ht)]⟩,
           ⟨c,e,he,fun t ht => by simp only [fa t ht,ga t ht,max_eq_right (low t ht)]⟩⟩
  · exact ⟨⟨c,e,he,fun t ht => by simp only [fa t ht,ga t ht,min_eq_right (high t ht)]⟩,
           ⟨a,b,hb,fun t ht => by simp only [fa t ht,ga t ht,max_eq_left (high t ht)]⟩⟩

private theorem sup_tail {α : Type*} (s : Finset α) (f : α → ℕ → ℕ) (d M : ℕ)
    (H : ∀ i ∈ s, LinearTail d M (f i)) : LinearTail d M (fun t => s.sup fun i => f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weaken (q:=d) le_rfl (Nat.zero_le M) (const_tail d 0)
  | insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (minmax_tail (H _ (Finset.mem_insert_self ..))
      (ih (fun j hj => H j (Finset.mem_insert_of_mem hj)))).2

private theorem states_tail (r e : ℕ) : LinearTail e (2*r) (fun t => 2*(r+2^e*t)) :=
  ⟨2,2*r,le_rfl,fun _ _ => by ring⟩

/-- An explicit uniform start for the affine regime at every residue r.
k indexes a support budget of k+1, and e may be any exponent at least k. -/
theorem effective_tail (r e k : ℕ) (depth : k≤e) :
    LinearTail (e-k) ((2*r+1)*k) (fun t => height (2*(r+2^e*t)) k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa [height] using const_tail e 0
    | succ n =>
      let R := 2*r+1
      let M := R*(n+1)
      let d := e-(n+1)
      have exp : e-n=d+1 := by dsimp [d]; omega
      simp only [height]
      apply sup_tail
      intro i _
      let A := fun t => height (2*(r+2^e*t)) i.val
      let B := fun t => height (2*(r+2^e*t)) (n-i.val)
      let states := fun t => 2*(r+2^e*t)
      have I := i.isLt
      have eq : i.val+(n-i.val)=n := by omega
      have left : LinearTail (d+1) (R*i.val) A :=
        weaken (by dsimp [d]; omega) le_rfl (ih i.val I (by omega))
      have right : LinearTail (d+1) (R*(n-i.val)) B :=
        weaken (by dsimp [d]; omega) le_rfl (ih (n-i.val) (by omega) (by omega))
      have st : LinearTail (d+1) (2*r) states :=
        weaken (by dsimp [d]; omega) le_rfl (states_tail r e)
      have cap (j : ℕ) (le : j≤n) : R*j+2*r≤M := by
        have h := Nat.mul_le_mul_left R le
        dsimp [M]; rw [Nat.mul_add,mul_one]; dsimp [R] at *; omega
      have first := weaken (show d≤d+1 by omega) (cap _ (by omega)) (add_tail left st)
      have second := weaken (show d≤d+1 by omega) (cap _ (by omega)) (add_tail right st)
      have eM : R*i.val+R*(n-i.val)+2*r+1=M := by
        rw [←Nat.mul_add,eq]; dsimp [M,R]; ring
      have mid := half_tail (add_tail (add_tail (add_tail left right) st) (const_tail (d+1) 1))
      rw [eM] at mid
      exact (minmax_tail (minmax_tail first second).1 mid).1

/-- Two finite evaluations at the stated cutoff determine every later height. -/
theorem tail_from_two_values (r k t : ℕ) (large : (2*r+1)*k+1≤t) :
    let f := fun j => height (2*(r+2^k*j)) k
    let start := (2*r+1)*k+1
    f t = f start + (t-start)*(f (start+1)-f start) := by
  dsimp only
  obtain ⟨a,b,_,valid⟩ := effective_tail r k k le_rfl
  dsimp only at valid
  rw [valid t large,valid _ le_rfl,valid _ (by omega)]
  simp only [Nat.sub_self,pow_zero,one_mul]
  have diff : a*(((2*r+1)*k+1)+1)+b-(a*((2*r+1)*k+1)+b)=a := by
    rw [Nat.mul_add a ((2*r+1)*k+1) 1,mul_one]; omega
  rw [diff]
  have decomp : (2*r+1)*k+1+(t-((2*r+1)*k+1))=t := by omega
  calc
    a*t+b = a*(((2*r+1)*k+1)+(t-((2*r+1)*k+1)))+b := by rw [decomp]
    _ = _ := by ring

end SupportBudgets
