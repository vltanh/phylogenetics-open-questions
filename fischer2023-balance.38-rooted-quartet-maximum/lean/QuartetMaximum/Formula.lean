module
public import QuartetMaximum.Balance

@[expose] public section
namespace QuartetMaximum

def oddCost (m : ℕ) : ℤ := if m%2=1 then (m:ℤ)^2-1 else 0

def levelAt (n width : ℕ) : ℤ :=
  let q := n/width
  let r := n%width
  ((width:ℤ)-r)*oddCost q+(r:ℤ)*oddCost (q+1)

theorem at_repr (q r w : ℕ) (pos : 0<w) (rem : r≤w) :
    levelAt (q*w+r) w = ((w:ℤ)-r)*oddCost q+(r:ℤ)*oddCost (q+1) := by
  by_cases edge:r=w
  · subst r
    have eq : q*w+w=(q+1)*w := by ring
    rw [eq]
    simp [levelAt,pos.ne']
  · have small : r<w := by omega
    have div : (q*w+r)/w=q := by
      rw [Nat.mul_comm q w, Nat.mul_add_div pos, Nat.div_eq_of_lt small, Nat.add_zero]
    have mod : (q*w+r)%w=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt small]
    simp [levelAt,div,mod]

theorem level_eq (n d : ℕ) : level n d = levelAt n (2^d) := rfl

theorem level_zero (n : ℕ) : level n 0 = oddCost n := by
  rw [level_eq]
  simp [levelAt]

theorem level_succ (n d : ℕ) : level n (d+1) = level (n/2) d+level ((n+1)/2) d := by
  let w := 2^d
  have pos : 0<w := by positivity
  let q := n/(2*w)
  let r := n%(2*w)
  have nr : n=q*(2*w)+r := by
    have := Nat.div_add_mod n (2*w)
    dsimp [q,r]; nlinarith
  have small : r<2*w := Nat.mod_lt _ (by omega)
  have f : n/2=q*w+r/2 := by
    have eq : n=2*(q*w)+r := by rw [nr];ring
    rw [eq,Nat.mul_add_div (by decide : 0<2)]
  have c : (n+1)/2=q*w+(r+1)/2 := by
    have eq : n+1=2*(q*w)+(r+1) := by rw [nr];ring
    rw [eq,Nat.mul_add_div (by decide : 0<2)]
  rw [level_eq, level_eq, level_eq]
  change levelAt n (2^(d+1)) = levelAt (n/2) w+levelAt ((n+1)/2) w
  rw [show 2^(d+1)=2*w by simp [w,pow_succ,Nat.mul_comm],f,c,
    at_repr q (r/2) w pos (by omega),at_repr q ((r+1)/2) w pos (by omega)]
  have paired : (r/2 : ℕ)+((r+1)/2 : ℕ)=r := by omega
  have iPaired := congrArg (fun z:ℕ => (z:ℤ)) paired
  push_cast at iPaired ⊢
  change ((2:ℤ)*w-r)*oddCost q+(r:ℤ)*oddCost (q+1) = _
  linear_combination -iPaired * (oddCost (q+1)-oddCost q)

theorem polynomial_split (n : ℕ) :
    polynomial (n:ℤ) = polynomial (n/2 : ℕ)+polynomial ((n+1)/2 : ℕ)+
      42*toll (n/2 : ℕ) ((n+1)/2 : ℕ)+3*oddCost n := by
  let p:=n/2
  rcases (show n=2*p ∨ n=2*p+1 by dsimp [p];omega) with e|o
  · have f : (n+1)/2=p := by omega
    have eo : n%2≠1 := by omega
    rw [f]
    change polynomial (n:ℤ) = polynomial (p:ℤ)+polynomial (p:ℤ)+42*toll p p+3*oddCost n
    simp only [oddCost,eo,↓reduceIte,mul_zero,add_zero]
    rw [e]
    push_cast
    simp only [polynomial,toll]
    ring
  · have f : (n+1)/2=p+1 := by omega
    have eo : n%2=1 := by omega
    rw [f]
    change polynomial (n:ℤ) = polynomial (p:ℤ)+polynomial ((p+1:ℕ):ℤ)+42*toll p (p+1:ℕ)+3*oddCost n
    simp only [oddCost,eo,↓reduceIte]
    rw [o]
    push_cast
    simp only [polynomial,toll]
    ring

theorem finite_formula (n h : ℕ) (covers : n≤2^(h+1)) :
    42*value n=polynomial (n:ℤ)-3*∑ d ∈ Finset.range h, level n d := by
  induction h generalizing n with
  | zero =>
    have small : n≤2 := by simpa using covers
    interval_cases n <;> norm_num [value, polynomial,toll]
  | succ h ih =>
    have grow : 2^(h+1+1)=2*2^(h+1) := by ring
    rw [grow] at covers
    have a := ih (n/2) (by omega)
    have b := ih ((n+1)/2) (by omega)
    have sums : (∑ d ∈ Finset.range (h+1), level n d) =
        oddCost n + (∑ d ∈ Finset.range h, level (n/2) d) +
          (∑ d ∈ Finset.range h, level ((n+1)/2) d) := by
      rw [Finset.sum_range_succ',level_zero]
      simp_rw [level_succ,Finset.sum_add_distrib]
      ring
    conv_lhs => rw [value_split]
    rw [sums]
    linarith only [a,b,polynomial_split n]

theorem closed_formula (n : ℕ) : 42*value n=numerator n := by
  unfold numerator
  exact finite_formula n n.log2 (Nat.lt_log2_self (n:=n)).le

end QuartetMaximum
