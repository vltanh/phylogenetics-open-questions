import Mathlib.Tactic
/-! Finite rational Walsh polynomials. The fourth-moment estimate is proved by
induction on the cube dimension. All expectations below are finite sums. -/
namespace Quartet.Moments
def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def avg : (n : ℕ) → (Cube n → ℚ) → ℚ
  | 0, f => f ()
  | n+1, f => (avg n (fun x => f (false,x)) + avg n (fun x => f (true,x)))/2

theorem avg_nonneg {n} {f : Cube n → ℚ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg n f := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact div_nonneg (add_nonneg (ih fun x => h (false,x)) (ih fun x => h (true,x))) (by norm_num)

theorem avg_const (n) (a : ℚ) : avg n (fun _ => a) = a := by
  induction n <;> simp [avg, *]

theorem avg_comb {n} (a b : ℚ) (f g : Cube n → ℚ) :
    avg n (fun x => a*f x+b*g x) = a*avg n f + b*avg n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [ih (fun x => f (false,x)) (fun x => g (false,x)), ih (fun x => f (true,x)) (fun x => g (true,x))]
    ring

theorem avg_add {n} (f g : Cube n → ℚ) :
    avg n (fun x => f x + g x) = avg n f + avg n g := by simpa using avg_comb 1 1 f g

theorem cs {n} (f g : Cube n → ℚ) :
    (avg n (fun x => f x*g x))^2 ≤ avg n (fun x => (f x)^2) * avg n (fun x => (g x)^2) := by
  let a := avg n (fun x => (f x)^2)
  let b := avg n (fun x => (g x)^2)
  let c := avg n (fun x => f x*g x)
  have hinner (x : Cube n) :
      0 ≤ (f x)^2*b + ((g x)^2*a - 2*f x*g x*c) := by
    have h := avg_nonneg (n:=n) (fun y => sq_nonneg (f x*g y-g x*f y))
    convert h using 1
    symm
    calc
      avg n (fun y => (f x*g y-g x*f y)^2) =
        avg n (fun y => f x^2*g y^2 + (g x^2*f y^2 + (-2*f x*g x)*(f y*g y))) := by congr 1; funext y; ring
      _ = _ := by rw [avg_add, avg_comb]; have h' := avg_comb (f x^2) 0 (fun y => g y^2) (fun _ => 0); simp at h'; rw [h']; dsimp [a,b,c]; ring
  have h := avg_nonneg (n:=n) hinner
  have hval : avg n (fun x => (f x)^2*b + ((g x)^2*a-2*f x*g x*c)) = 2*(a*b-c^2) := by
    calc
      _ = avg n (fun x => b*(f x)^2+(a*(g x)^2+(-2*c)*(f x*g x))) := by congr 1; funext x; ring
      _ = _ := by rw [avg_add, avg_comb]; have h' := avg_comb b 0 (fun x => f x^2) (fun _ => 0); simp at h'; rw [h']; dsimp [a,b,c]; ring
  rw [hval] at h
  change c^2 ≤ a*b
  linarith

/-- Low and high Walsh coefficients in the last sign. -/
@[reducible] def Poly : ℕ → Type
  | 0 => ℚ
  | n+1 => Poly n × Poly n

def eval : (n : ℕ) → Poly n → Cube n → ℚ
  | 0, a, _ => a
  | n+1, p, (false,x) => eval n p.1 x + eval n p.2 x
  | n+1, p, (true,x) => eval n p.1 x - eval n p.2 x

def mass (r : ℚ) : (n : ℕ) → Poly n → ℚ
  | 0, a => (show ℚ from a)^2
  | n+1, p => mass r n p.1 + r * mass r n p.2

theorem mass_nonneg {r : ℚ} (hr : 0 ≤ r) (n) (p : Poly n) : 0 ≤ mass r n p := by
  induction n with
  | zero => exact sq_nonneg (show ℚ from p)
  | succ n ih => exact add_nonneg (ih p.1) (mul_nonneg hr (ih p.2))

theorem split_mean (n) (f g : Cube n → ℚ) :
    (avg n f + avg n g)/2 = avg n (fun x => (f x+g x)/2) := by
  have h := avg_comb (1/2) (1/2) f g
  calc
    _ = (1/2)*avg n f+(1/2)*avg n g := by ring
    _ = _ := h.symm.trans (by congr 1; funext x; ring)

theorem second (n) (p : Poly n) : avg n (fun x => eval n p x ^ 2) = mass 1 n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg,eval,mass,one_mul]
    rw [split_mean, ← ih p.1, ← ih p.2, ← avg_add]
    congr 1; funext x; ring

theorem fourth (n) (p : Poly n) : avg n (fun x => eval n p x ^ 4) ≤ (mass 3 n p)^2 := by
  induction n with
  | zero => change (p:ℚ)^4 ≤ (p^2)^2; nlinarith [sq_nonneg ((p:ℚ)^2)]
  | succ n ih =>
    let f := eval n p.1
    let g := eval n p.2
    let a := mass 3 n p.1
    let b := mass 3 n p.2
    have ha : 0 ≤ a := mass_nonneg (by norm_num) _ _
    have hb : 0 ≤ b := mass_nonneg (by norm_num) _ _
    have hf : avg n (fun x => f x^4) ≤ a^2 := ih p.1
    have hg : avg n (fun x => g x^4) ≤ b^2 := ih p.2
    have h0 : 0 ≤ avg n (fun x => g x^4) := avg_nonneg fun x => by positivity
    have hcs := cs (fun x => f x^2) (fun x => g x^2)
    simp only [← pow_mul] at hcs
    have hh := mul_le_mul hf hg h0 (sq_nonneg _)
    have hab := mul_nonneg ha hb
    have hmix : avg n (fun x => f x^2*g x^2) ≤ a*b := by
      by_contra! hn
      have hlt := mul_self_lt_mul_self hab hn
      norm_num at hcs
      nlinarith
    change (avg n (fun x => (f x+g x)^4) + avg n (fun x => (f x-g x)^4))/2 ≤ (a+3*b)^2
    rw [split_mean]
    calc
      _ = avg n (fun x => f x^4+(6*(f x^2*g x^2)+1*g x^4)) := by congr 1; funext x; ring
      _ ≤ _ := by rw [avg_add, avg_comb]; nlinarith [sq_nonneg b]

def isZero : (n : ℕ) → Poly n → Prop
  | 0, a => (show ℚ from a)=0
  | n+1, p => isZero n p.1 ∧ isZero n p.2

def bounded : (n d : ℕ) → Poly n → Prop
  | 0, _, _ => True
  | n+1, 0, p => bounded n 0 p.1 ∧ isZero n p.2
  | n+1, d+1, p => bounded n (d+1) p.1 ∧ bounded n d p.2

theorem mass_zero (n) (p : Poly n) (h : isZero n p) (r : ℚ) : mass r n p = 0 := by
  induction n with
  | zero => simp [mass, show p=0 from h]
  | succ n ih => simp [mass, ih p.1 h.1, ih p.2 h.2]

theorem bounded_mass (n d) (p : Poly n) (h : bounded n d p) : mass 3 n p ≤ 3^d * mass 1 n p := by
  induction n generalizing d with
  | zero =>
    change (p:ℚ)^2 ≤ 3^d*p^2
    have hd : (1:ℚ) ≤ 3^d := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (p:ℚ))]
  | succ n ih =>
    cases d with
    | zero => simpa [mass, mass_zero _ _ h.2, one_mul] using ih 0 p.1 h.1
    | succ d =>
      have h1 := ih (d+1) p.1 h.1
      have h2 := ih d p.2 h.2
      simp only [mass, one_mul, pow_succ] at *
      nlinarith

theorem third_bound (n) (p : Poly n) (h : bounded n 4 p) :
    (avg n (fun x => eval n p x^3))^2 ≤ 81^2 * (mass 1 n p)^3 := by
  let f := eval n p
  have hc := cs f (fun x => f x^2)
  have he : (fun x => f x*f x^2) = fun x => f x^3 := by funext x; ring
  simp only [he, ← pow_mul] at hc
  have h2 : avg n (fun x => f x^2) = mass 1 n p := second n p
  rw [h2] at hc
  have hm := bounded_mass n 4 p h
  norm_num at hm
  have h0 := mass_nonneg (r:=1) (by norm_num) n p
  have h3 := mass_nonneg (r:=3) (by norm_num) n p
  have h4 := fourth n p
  have hs := mul_self_le_mul_self h3 hm
  have hmul := mul_le_mul_of_nonneg_left (h4.trans (show (mass 3 n p)^2 ≤ (81*mass 1 n p)^2 by nlinarith)) h0
  change (avg n (fun x => f x^3))^2 ≤ _
  change mass 1 n p * avg n (fun x => f x^4) ≤ _ at hmul
  norm_num at hc
  nlinarith

end Quartet.Moments
