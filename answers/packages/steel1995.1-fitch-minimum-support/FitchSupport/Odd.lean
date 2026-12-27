import FitchSupport.Recurrence
import Mathlib.Algebra.Order.Floor.Div

namespace FitchSupport

/-- Numerator of the linear interpolant between neighboring dyadic values. -/
def chord (p h : ℕ) := 2^(h/p)*(p+h%p)
def oddCount (p h : ℕ) := chord p h ⌈/⌉ p

private theorem on_block {p : ℕ} (hp : 0<p) (k s : ℕ) (hs : s≤p) :
    chord p (p*k+s) = 2^k*(p+s) := by
  rcases lt_or_eq_of_le hs with less | eq
  · simp [chord, Nat.mul_add_div hp, Nat.mod_eq_of_lt less,Nat.div_eq_of_lt less]
  · subst s
    rw [show p*k+p=p*(k+1) by ring]
    simp [chord,hp,Nat.pow_succ,Nat.mul_add]
    ring

private theorem increment {p : ℕ} (hp : 0<p) (n : ℕ) :
    chord p (n+1) = chord p n + 2^(n/p) := by
  have E := on_block hp (n/p) (n%p+1) (by have := Nat.mod_lt n hp; omega)
  rw [show p*(n/p)+(n%p+1)=n+1 by have := Nat.mod_add_div n p; omega] at E
  unfold chord at *; rw [E]; ring

private theorem chord_mono {p : ℕ} (hp : 0<p) : Monotone (chord p) :=
  monotone_nat_of_le_succ fun n => by rw [increment hp]; exact Nat.le_add_right _ _

private theorem convex_sum {p : ℕ} (hp : 0<p) {x y : ℕ} (hxy : x≤y) (d : ℕ) :
    chord p (x+d)+chord p y ≤ chord p x+chord p (y+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,increment hp (x+d),increment hp (y+d)]
    have E : (2:ℕ)^((x+d)/p) ≤ 2^((y+d)/p) :=
      Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega))
    omega

private theorem midpoint {p : ℕ} (hp : 0<p) (m x y : ℕ) (h : m+m≤x+y) :
    2*chord p m ≤ chord p x+chord p y := by
  wlog order : x≤y generalizing x y
  · have := this y x (by omega) (by omega); omega
  by_cases l : x≤m
  · have H := convex_sum hp l (m-x)
    rw [Nat.add_sub_of_le l] at H
    have := chord_mono hp (show m+(m-x)≤y by omega); omega
  · have H := chord_mono hp (show m≤x by omega)
    have := chord_mono hp (show m≤y by omega); omega

private theorem le_mul_ceilDiv {p b : ℕ} (hp : 0<p) : b ≤ p*(b ⌈/⌉ p) :=
  (ceilDiv_le_iff_le_mul hp).1 le_rfl

private theorem ceil_translate {p : ℕ} (hp : 0<p) (u v : ℕ) :
    (p*u+v) ⌈/⌉ p = u + v ⌈/⌉ p := by
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hp).2
    rw [Nat.mul_add]; exact Nat.add_le_add_left (le_mul_ceilDiv hp) _
  · have H := le_mul_ceilDiv (b:=p*u+v) hp
    let w := (p*u+v) ⌈/⌉ p
    change p*u+v ≤ p*w at H
    have order : u≤w := by nlinarith
    have diff : v≤p*(w-u) := by rw [Nat.mul_sub]; omega
    have := (ceilDiv_le_iff_le_mul hp).2 diff
    change u+ _ ≤ w; omega

private theorem small_chord {p} (hp : 0<p) {h} (hh : h≤p) :
    chord p h = p+h := by simpa using on_block hp 0 h hh

private theorem odd_zero {p} (hp : 0<p) : oddCount p 0 = 1 := by
  unfold oddCount
  rw [small_chord hp (Nat.zero_le _),Nat.add_zero]
  apply le_antisymm ((ceilDiv_le_iff_le_mul hp).2 (by simp))
  by_contra! small
  have := le_mul_ceilDiv (b:=p) hp
  rw [show p ⌈/⌉ p=0 by omega, Nat.mul_zero] at this
  omega

private theorem odd_small {p h} (hp : 0<p) (hh : 0<h) (hs : h≤p) : oddCount p h = 2 := by
  unfold oddCount
  rw [small_chord hp hs]
  apply le_antisymm ((ceilDiv_le_iff_le_mul hp).2 (by omega))
  by_contra! small
  have U := (ceilDiv_le_iff_le_mul hp).1 (show (p+h) ⌈/⌉ p ≤ 1 by omega)
  simp at U; omega

private theorem chord_shift {p} (hp : 0<p) (n : ℕ) : chord p (n+p)=2*chord p n := by
  simp [chord,Nat.add_div_right _ hp,pow_succ]; ring

/-- The closed form satisfies both sides of the exact scalar optimization problem. -/
theorem odd_law {p : ℕ} (hp : 0<p) : Law (2*p-1) (oddCount p) := by
  constructor
  · exact odd_zero hp
  · intro h hh d
    have budget := d.budget
    apply (ceilDiv_le_iff_le_mul hp).2
    have ca := le_mul_ceilDiv (b:=chord p (h-d.left)) hp
    have cb := le_mul_ceilDiv (b:=chord p (h-d.right)) hp
    unfold oddCount; rw [Nat.mul_add]
    by_cases hs : h≤p
    · rw [small_chord hp hs]
      have E : chord p 0 = p := by simp [chord]
      have A := chord_mono hp (Nat.zero_le (h-d.left))
      have B := chord_mono hp (Nat.zero_le (h-d.right))
      omega
    · have H := midpoint hp (h-p) (h-d.left) (h-d.right) (by omega)
      rw [← chord_shift hp, Nat.sub_add_cancel (by omega)] at H
      omega
  · intro h hh
    by_cases hs : h≤p
    · let d : Split (2*p-1) := ⟨p,p,hp,hp,by omega⟩
      refine ⟨d,?_⟩
      change oddCount p h=oddCount p (h-p)+oddCount p (h-p)
      rw [odd_small hp hh hs,Nat.sub_eq_zero_of_le hs,odd_zero hp]
    let n := h-p
    let k := n/p
    let s := n%p
    have decomp : p*k+s=n := by dsimp [k,s]; have := Nat.mod_add_div n p; omega
    have sp : s<p := Nat.mod_lt _ hp
    let b := min s (p-s)
    let d : Split (2*p-1) := ⟨p+b,p-b,by omega,by dsimp [b]; omega,
      by dsimp [b]; omega⟩
    refine ⟨d,?_⟩
    have eh : h=n+p := by dsimp [n]; omega
    have e₁ : h-d.left=p*k+(s-b) := by dsimp [d,b]; omega
    have e₂ : h-d.right=p*k+(s+b) := by dsimp [d,b]; omega
    unfold oddCount
    rw [e₁,e₂,eh,chord_shift hp,←decomp,on_block hp k s sp.le,
      on_block hp k (s-b) (by dsimp [b]; omega), on_block hp k (s+b) (by dsimp [b]; omega)]
    by_cases half : s≤p-s
    · have B : b=s := min_eq_left half
      rw [B,Nat.sub_self,Nat.add_zero]
      have id : 2*(2^k*(p+s))=p*2^k+2^k*(p+(s+s)) := by ring
      rw [id,ceil_translate hp]
      have mult : (2^k*p) ⌈/⌉ p = 2^k := by
        simpa [Nat.mul_comm] using ceil_translate hp (2^k) 0
      rw [mult]
    · have B : b=p-s := min_eq_right (by omega)
      have sum : s+b=p := by rw [B]; omega
      rw [sum]
      have D : s+(s-b)+p = s+s+s := by rw [B]; omega
      have id : 2*(2^k*(p+s))=p*(2*2^k)+2^k*(p+(s-b)) := by
        have H : (s-b)+p=s+s := by omega
        rw [show p+(s-b)=s+s by omega]; ring
      have E : 2^k*(p+p)=p*(2*2^k)+0 := by ring
      rw [id,ceil_translate hp,E,ceil_translate hp]; simp [Nat.add_comm]

theorem Law.unique {r f g} (F : Law r f) (G : Law r g) (h : ℕ) : f h=g h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases z : h=0
    · simp [z,F.initial,G.initial]
    have comp (a b : ℕ → ℕ) (A : Law r a) (B : Law r b)
        (agree : ∀ k<h,a k=b k) : a h≤b h := by
      obtain ⟨d,hd⟩ := B.attain h (by omega)
      have U := A.upper h (by omega) d
      have hl := d.left_pos
      have hr := d.right_pos
      rw [agree (h-d.left) (by omega),agree (h-d.right) (by omega)] at U
      omega
    exact le_antisymm (comp f g F G ih) (comp g f G F (fun k hk => (ih k hk).symm))

theorem odd_closed_form {p : ℕ} (hp : 0<p) (h : ℕ) :
    value (2*p-1) (by omega) h = oddCount p h :=
  (value_law _).unique (odd_law hp) h

end FitchSupport
