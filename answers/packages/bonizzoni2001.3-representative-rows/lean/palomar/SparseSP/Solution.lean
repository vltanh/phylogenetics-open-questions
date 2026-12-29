module
public import SparseSP.Shape
public section

namespace SparseSPChallenge
open SparseSP Finset

theorem reset {A : Type} (x : ℕ → A) (a b r u v : ℕ)
    (mark : Marker x a b r) (band : u ≤ v+r ∧ v ≤ u+r)
    (same : ∀ i j, a ≤ i → i < b → a ≤ j → j < b → i+u = j+v → x i = x j) :
    u = v :=
  SparseSP.reset x a b r u v mark band same

theorem transfer {A : Type} (x : ℕ → A) (a b p q : ℕ) (hp : 0 < p)
    (wide : a+1+p+q ≤ b) (full : Rep x a b p) (tail : Rep x (a+1) b q) :
    Rep x a b q :=
  SparseSP.transfer x a b p q hp wide full tail

theorem extend_end {A : Type} (x : ℕ → A) (a b p q : ℕ) (hp : 0 < p)
    (wide : a+p+q ≤ b) (full : Rep x a (b+1) p) (head : Rep x a b q) :
    Rep x a (b+1) q :=
  SparseSP.extend_end x a b p q hp wide full head

theorem slide {A : Type} (x : ℕ → A) (a b p q : ℕ)
    (wide : a+1+p+q ≤ b) (left : Least x a b p) (right : Least x (a+1) (b+1) q) :
    p = q :=
  SparseSP.slide x a b p q wide left right

theorem run_period {A : Type} (x : ℕ → A) (a t r : ℕ) (f : ℕ → ℕ)
    (localP : ∀ j, j ≤ t → Least x (a+j) (a+j+2*r+1) (f j))
    (short : ∀ j, j ≤ t → f j ≤ r) :
    Rep x a (a+t+2*r+1) (f 0) ∧ f 0 = f t :=
  SparseSP.run_period x a t r f localP short

theorem pack {A : Type} (x y z : List A) (p : ℕ) (first : x.length = p)
    (last : z.length = p) (per : Periodic (x ++ y ++ z) p) :
    x ++ y ++ z = y ++ z ++ z :=
  SparseSP.pack x y z p first last per

theorem bounds {A : Type} (d : A → A → ℝ) (m : ℝ) (metric : Matrix d m)
    (a b e : A) : 0 ≤ tip d e a b ∧ tip d e a b ≤ 2*m ∧ tip d e a b ≤ 2*d e a :=
  SparseSP.bounds d m metric a b e

theorem identity {A : Type} [Fintype A] (d : A → A → ℝ) (x : A → ℝ) (e : A) :
    Bill d x x + Reward d e x = 2 * Weight x * Rad d e x :=
  SparseSP.identity d x e

theorem ignore_base {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) :
    Reward d e x = Reward d e (dev e x) :=
  SparseSP.ignore_base d m metric e x

theorem volume {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) (non : ∀ a, 0 ≤ x a) :
    Weight (dev e x) ≤ Rad d e x :=
  SparseSP.volume d m metric e x non

theorem private_cost {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) (non : ∀ a, 0 ≤ x a) (small : ℝ)
    (rare : Weight (dev e x) ≤ small) :
    Reward d e x ≤ 2 * small * Rad d e x :=
  SparseSP.private_cost d m metric e x non small rare

theorem product_gap (a b c d h : ℝ) (pos : 0 ≤ b) (non : 0 ≤ c) (ac : a ≤ c+h)
    (bd : b ≤ d+h) : a*b - c*d ≤ h*(b+c) :=
  SparseSP.product_gap a b c d h pos non ac bd

theorem sum_pair {A : Type} [Fintype A] (x y : A → ℝ) (t : ℝ) :
    ∑ a, ∑ b, t*(x b+y a) =
      t * Fintype.card A * (Weight x + Weight y) :=
  SparseSP.sum_pair x y t

theorem lose {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m h : ℝ) (metric : Matrix d m) (hm : 0 ≤ m) (hh : 0 ≤ h) (e : A)
    (x y : A → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (cover : ∀ a, a ≠ e → x a ≤ y a + h) :
    Reward d e x - Reward d e y ≤
      2*m*h*Fintype.card A*(Rad d e x + Rad d e y) :=
  SparseSP.lose d m h metric hm hh e x y hx hy cover

theorem mixture {A I : Type} [Fintype A] [Fintype I]
    (d : A → A → ℝ) (row : I → A → ℝ) :
    Bill d (fun a => ∑ i, row i a) (fun a => ∑ i, row i a) =
    ∑ i, ∑ j, Bill d (row i) (row j) :=
  SparseSP.mixture d row

theorem remove_self {I : Type} [Fintype I] [DecidableEq I] (cost : I → I → ℝ)
    (self : ∀ i, 0 ≤ cost i i) :
    (∑ i, ∑ j ∈ univ.erase i, cost i j) ≤ ∑ i, ∑ j, cost i j :=
  SparseSP.remove_self cost self

theorem increment (z g : ℝ) (l : -1 ≤ g) (r : g ≤ 1) :
    (max 0 (z+g))^2 ≤ (max 0 z)^2 + 2 * (max 0 z) * g + 1 :=
  SparseSP.increment z g l r

theorem potential {I : Type} [Fintype I] (z g : I → ℝ)
    (l : ∀ i, -1 ≤ g i) (r : ∀ i, g i ≤ 1)
    (oracle : ∑ i, max 0 (z i) * g i ≤ 0) :
    ∑ i, (max 0 (z i + g i))^2 ≤ ∑ i, (max 0 (z i))^2 + Fintype.card I :=
  SparseSP.potential z g l r oracle

theorem target {I : Type} [Fintype I] (z g : ℕ → I → ℝ)
    (init : ∀ i, z 0 i = 0) (step : ∀ j i, z (j+1) i = z j i + g j i)
    (l : ∀ j i, -1 ≤ g j i) (r : ∀ j i, g j i ≤ 1)
    (oracle : ∀ j, ∑ i, max 0 (z j i) * g j i ≤ 0)
    (T : ℕ) (h : ℝ) (pos : 0 ≤ h)
    (enough : (Fintype.card I : ℝ) ≤ T*h^2) (i : I) :
    z T i ≤ T*h :=
  SparseSP.target z g init step l r oracle T h pos enough i

theorem round_one {I : Type} [Fintype I] (p c : I → ℝ) (h : ℝ)
    (non : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (cap : ∑ i, p i * c i ≤ h) :
    ∃ i, 0 < p i ∧ c i ≤ h :=
  SparseSP.round_one p c h non mass cap

theorem shared {A : Type} (d : A → A → ℝ) (m : ℝ) (metric : Matrix d m)
    (x y z a : A) :
    d y z ≤ d x z + d a x + d a y :=
  SparseSP.shared d m metric x y z a

theorem copies {I : Type} [Fintype I] [Nonempty I] (price : I → ℝ) (inner : ℝ)
    (non : 0 ≤ inner) :
    ∃ i, Fintype.card I * price i ≤ (∑ j, price j) + inner :=
  SparseSP.copies price inner non

theorem block (old new a b good next before after z h : ℝ)
    (star : 0 ≤ a) (few : z ≤ 2*h)
    (choice : next + (z+h)*b ≤ good + (z+h)*a)
    (cross : after ≤ before + z*(a+b))
    (score : new-old = (next-good)+(after-before)) :
    new + h*b ≤ old + h*a + 4*h*a :=
  SparseSP.block old new a b good next before after z h star few choice cross score

theorem reassemble {I : Type} [Fintype I] (a b old new : I → ℝ)
    (h s t opt val : ℝ)
    (each : ∀ i, new i + h*b i ≤ old i + h*a i + 4*h*a i)
    (rad : ∑ i, a i = s) (out : ∑ i, b i = t)
    (first : ∑ i, old i = opt) (last : ∑ i, new i = val) :
    val + h*t ≤ opt + 5*h*s :=
  SparseSP.reassemble a b old new h s t opt val each rad out first last

theorem normalize (k opt s t val h : ℝ) (pos : 0 < h) (least : opt ≤ val)
    (center : k*s ≤ 2*opt)
    (join : val + (h*k)*t ≤ opt + 5*(h*k)*s) :
    val + h*(k*t) ≤ opt + 10*h*opt ∧ k*t ≤ 10*opt :=
  SparseSP.normalize k opt s t val h pos least center join

theorem markers {I J : Type} [DecidableEq J] [Nonempty J] (m : Finset I)
    (tiles : I → Finset J) (dirty : Finset J) (s : ℕ)
    (apart : ∀ i ∈ m, ∀ j ∈ m, ∀ a, a ∈ tiles i → a ∈ tiles j → i = j)
    (budget : dirty.card ≤ s) (many : s < m.card) :
    ∃ i ∈ m, ∀ a ∈ tiles i, a ∉ dirty :=
  SparseSP.markers m tiles dirty s apart budget many

theorem locations {I : Type} [Fintype I] (rare : I → Finset ℕ) (s : ℕ)
    (bound : ∀ i, (rare i).card ≤ s) :
    ∃ slots, Sparse rare slots ∧ slots.card ≤ Fintype.card I * s :=
  SparseSP.locations rare s bound

theorem drop {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (d : A → A → ℝ) (m v : ℝ) (metric : Matrix d m)
    (x : C → A → ℝ) (gap : A) (non : ∀ i a, 0 ≤ x i a)
    (rare : ∀ i, Weight (dev gap (x i)) ≤ v) :
    ∑ i, Reward d gap (x i) ≤ 2*v*∑ i, Rad d gap (x i) :=
  SparseSP.drop d m v metric x gap non rare

theorem compare {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (d : A → A → ℝ) (m h k : ℝ) (metric : Matrix d m)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hk : 0 ≤ k) (e : C → A)
    (x y : C → A → ℝ) (nx : ∀ i a, 0 ≤ x i a) (ny : ∀ i a, 0 ≤ y i a)
    (matchUp : ∀ i a, a ≠ e i → x i a ≤ y i a + 2*h*k) :
    (∑ i, Reward d (e i) (x i)) - (∑ i, Reward d (e i) (y i)) ≤
      2*m*(2*h*k)*Fintype.card A*((∑ i, Rad d (e i) (x i)) + ∑ i, Rad d (e i) (y i)) :=
  SparseSP.compare d m h k metric hm hh hk e x y nx ny matchUp

theorem scheme (opt val answer s t k h m q kept trial lost : ℝ)
    (hk : 0 ≤ k) (hh : 0 < h) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (best : opt ≤ val) (near : val + h*(k*s) ≤ opt + 10*h*opt)
    (bill : 2*val = 2*k*s - kept - lost)
    (privateBound : lost ≤ 2*(h*k)*s)
    (goal : kept - trial ≤ 2*m*(2*h*k)*q*(s+t))
    (budget : t ≤ s)
    (rounding : 2*answer ≤ 2*k*t - trial) :
    answer ≤ (1+(10+40*m*q)*h)*opt :=
  SparseSP.scheme opt val answer s t k h m q kept trial lost hk hh hm hq best near bill privateBound goal budget rounding

theorem quantize (v a b h k : ℝ) (bin : v ≤ a + h*k) (close : a ≤ b + h*k) :
    v ≤ b + 2*h*k :=
  SparseSP.quantize v a b h k bin close

theorem entries {I : Type} [Fintype I] (x : I → ℝ) (units : I → ℕ) (h k s : ℝ)
    (fit : ∀ i, (units i:ℝ)*(h*k) ≤ x i) (total : ∑ i, x i ≤ s) :
    ((∑ i, units i : ℕ) : ℝ)*(h*k) ≤ s :=
  SparseSP.entries x units h k s fit total

theorem row_cover (opt w k e score out eps : ℝ)
    (one : score ≤ opt+(k-1)*e) (two : out ≤ score+(k-1)*e)
    (pair : w ≤ opt) (non : 0 ≤ eps) (cert : 2*(k-1)*e ≤ eps*w) :
    out ≤ (1+eps)*opt :=
  SparseSP.row_cover opt w k e score out eps one two pair non cert

theorem star (w k opt s : ℝ) (hk : 0 < k)
    (upper : k*opt ≤ 2*(k-1)*w) (lower : 0 ≤ w)
    (best : k*s ≤ 2*opt) :
    k*s ≤ 4*w :=
  SparseSP.star w k opt s hk upper lower best

theorem gap_period {A : Type} (x : ℕ → A) (a b r : ℕ)
    (long : a+2*r+1 ≤ b)
    (empty : ∀ i, a ≤ i → i+2*r+1 ≤ b → ¬ Marker x i (i+2*r+1) r) :
    ∃ p, 0 < p ∧ p ≤ r ∧ Rep x a b p :=
  SparseSP.gap_period x a b r long empty

theorem slice {A : Type} (x : ℕ → A) (a b p u : ℕ)
    (per : Rep x a b p) (s : List A) (lo : a ≤ u) (hi : u+s.length ≤ b)
    (readAt : ∀ i (h : i < s.length), s[i] = x (u+i)) : Periodic s p :=
  SparseSP.slice x a b p u per s lo hi readAt

theorem band (cur ref t b : ℕ) (l : t ≤ cur+b) (u : cur ≤ t+b)
    (l' : t ≤ ref+b) (u' : ref ≤ t+b) : cur ≤ ref+2*b ∧ ref ≤ cur+2*b :=
  SparseSP.band cur ref t b l u l' u'

theorem positions (a b r t p first last left right : ℕ)
    (per : p ≤ r) (few : first+last ≤ t)
    (bounds : left = a+r+p*first ∧ right+p*last + (b-2*r-a)%p = b-r)
    (pos : 0 < p) :
    left ≤ a+r+r*t ∧ b ≤ right+2*r+r*t :=
  SparseSP.positions a b r t p first last left right per few bounds pos

theorem outliers {I : Type} [Fintype I] (cost : I → ℝ) (bad : Finset I)
    (k B h : ℝ) (hk : 0 < B) (non : ∀ i, 0 ≤ cost i)
    (spend : ∀ i ∈ bad, B ≤ cost i) (total : ∑ i, cost i ≤ h*k*B) :
    (bad.card : ℝ) ≤ h*k :=
  SparseSP.outliers cost bad k B h hk non spend total

theorem guess (w opt k s h : ℝ) (pos : 0 < k)
    (cost : k*opt ≤ 2*(k-1)*w) (dist : 0 ≤ w)
    (bound : k*s ≤ 10*opt) (total : ℕ)
    (units : (total:ℝ)*(h*k) ≤ s) :
    (total:ℝ)*h*k^2 ≤ 20*w :=
  SparseSP.guess w opt k s h pos cost dist bound total units

end SparseSPChallenge
