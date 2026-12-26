module
public import Alloc.Capacity
public section

namespace AllocChallenge
open Alloc Finset

theorem no_return (w : Price) (u v : ℝ) (n a b s : ℕ) (x y : Strand)
    (hx : Short w u n x) (hy : Short w v n y) (ha : a ≤ s) (hb : s ≤ b) (bn : b ≤ n)
    (left : x a = y a) (right : x b = y b)
    (test : Test u v (cost w x a b) (cost w y a b)) : x s = y s :=
  Alloc.no_return w u v n a b s x y hx hy ha hb bn left right test

theorem miss {K : Type} [Fintype K] (x y : Routes K) (s : ℕ)
    (sx : Function.Injective (fun i => x i s)) (sy : Function.Injective (fun i => y i s))
    (diff : sites x s ≠ sites y s) : ∃ j, ∀ i, x i s ≠ y j s :=
  Alloc.miss x y s sx sy diff

theorem fresh {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (test : Checks w u v c x y pt h) (a b : ℕ) (pa : 0 < a) (ab : a < b)
    (br : b ≤ r) (near : b ≤ a + h) (i j : K)
    (aa : Meets c x y a i j (pt a i j)) (bb : Meets c x y b i j (pt b i j)) :
    x i (c.d b) = y j (c.d b) :=
  Alloc.fresh w u v c x y pt h sx sy test a b pa ab br near i j aa bb

theorem common {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (full : Full c x y) (chosen : Contacts c x y pt) (test : Checks w u v c x y pt h)
    (cap : Fintype.card K * Fintype.card K < h)
    (a : ℕ) (enough : a+h ≤ r) :
    ∃ b, a < b ∧ b ≤ a+h ∧ sites x (c.d b) = sites y (c.d b) :=
  Alloc.common w u v c x y pt h sx sy full chosen test cap a enough

theorem agreement {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (full : Full c x y) (chosen : Contacts c x y pt) (test : Checks w u v c x y pt h)
    (cap : Fintype.card K * Fintype.card K < h)
    (left : sites x 0 = sites y 0) (right : sites x n = sites y n) :
    ∀ s, s < n → arcs x s = arcs y s :=
  Alloc.agreement w u v c x y pt h sx sy full chosen test cap left right

theorem spare {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L)
    (a b : ℕ) (ab : a ≤ b) (sep : Separate y a b)
    (size : Fintype.card K < Fintype.card L)
    (steady : ∀ i j s, a ≤ s → s ≤ b → x i s = y j s → x i a = y j a) :
    ∃ j, ∀ i s, a ≤ s → s ≤ b → x i s ≠ y j s :=
  Alloc.spare x y a b ab sep size steady

theorem augment {K : Type} (x : Routes K) (z : Strand) (a b : ℕ)
    (sep : Separate x a b) (free : ∀ i s, a ≤ s → s ≤ b → x i s ≠ z s) :
    Separate (fun i : Option K => i.elim z x) a b :=
  Alloc.augment x z a b sep free

theorem flip_mem (p : ℕ → Prop) (n i : ℕ) :
    i ∈ flips p n ↔ i < n ∧ ¬(p i ↔ p (i+1)) :=
  Alloc.flip_mem p n i

theorem variation (p : ℕ → Prop) (n : ℕ) (conv : ConvexOnSteps p) :
    (flips p n).card ≤ 2 :=
  Alloc.variation p n conv

theorem meetings {K L : Type} [Fintype K] [Fintype L] (w : Price) (u : ℝ)
    (x : Routes K) (y : Routes L) (n : ℕ)
    (sx : ∀ i, Short w u n (x i)) (sy : ∀ j, Short w u n (y j)) :
    (events x y n).card ≤ Fintype.card K * Fintype.card L * 2 :=
  Alloc.meetings w u x y n sx sy

theorem calm {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L)
    (a b n : ℕ) (ab : a ≤ b) (bn : b ≤ n) (sep : Separate y a b)
    (size : Fintype.card K < Fintype.card L)
    (quiet : ∀ t, a ≤ t → t < b → t ∉ events x y n) :
    ∃ j, ∀ i s, a ≤ s → s ≤ b → x i s ≠ y j s :=
  Alloc.calm x y a b n ab bn sep size quiet

theorem line_interval (a b : ℝ) (t : ℕ → ℝ) (inc : Monotone t) :
    ConvexOnSteps (fun i => a * t i + b < 0) :=
  Alloc.line_interval a b t inc

theorem exchange {K : Type} [Fintype K] [DecidableEq K] (q : ℕ)
    (gap : ℕ → ℕ → Equiv.Perm K → ℝ)
    (fixed : ∀ i j, i < j → j ≤ q → gap i j (Equiv.refl K) = 0)
    (splice : ∀ i j l, i < j → j < l → l ≤ q → ∀ f g : Equiv.Perm K,
      gap i l (f.trans g) ≤ gap i j f + gap j l g)
    (bad : ∀ i, i < q → ∃ f, gap i (i+1) f < 0) :
    q < Nat.factorial (Fintype.card K) :=
  Alloc.exchange q gap fixed splice bad

theorem concentrate (weight : ℕ → ℕ → ℕ) (n a b j : ℕ) (ab : a ≤ b) (bn : b ≤ n)
    (add : ∀ u v z, u ≤ v → v ≤ z → z ≤ n → weight u v + weight v z ≤ weight u z)
    (cap : weight 0 n ≤ j) (full : j ≤ weight a b) : weight 0 a = 0 ∧ weight b n = 0 :=
  Alloc.concentrate weight n a b j ab bn add cap full

theorem charged {I J : Type} [DecidableEq J] (s : Finset I) (pay : I → Finset J)
    (cover : Finset J) (m : ℕ) (sub : ∀ i ∈ s, pay i ⊆ cover)
    (freq : ∀ j ∈ cover, (s.filter (fun i => j ∈ pay i)).card ≤ m) :
    ∑ i ∈ s, (pay i).card ≤ cover.card * m :=
  Alloc.charged s pay cover m sub freq

theorem count {K T E C : Type} [Fintype K] [DecidableEq E] [DecidableEq C]
    (w : Price) (n : ℕ) (s : Finset T) (ends : Finset E) (cells : Finset C)
    (key : T → E) (part : T → C) (x : T → Routes K) (time : T → ℝ)
    (keys : ∀ i ∈ s, key i ∈ ends) (cover : ∀ i ∈ s, part i ∈ cells)
    (boundaries : ∀ i ∈ s, ∀ j ∈ s, key i = key j →
      sites (x i) 0 = sites (x j) 0 ∧ sites (x i) n = sites (x j) n)
    (opt : ∀ i ∈ s, Strong w (time i) n (x i))
    (unique : ∀ i ∈ s, ∀ j ∈ s, key i = key j →
      (∀ z, z < n → arcs (x i) z = arcs (x j) z) → i = j)
    (tests : ∀ i ∈ s, ∀ j ∈ s, part i = part j → ∃ r, ∃ c : Cuts n r, ∃ pt,
      Full c (x i) (x j) ∧ Contacts c (x i) (x j) pt ∧
      Checks w (time i) (time j) c (x i) (x j) pt
        (Fintype.card K * Fintype.card K + 1)) :
    s.card ≤ ends.card * cells.card :=
  Alloc.count w n s ends cells key part x time keys cover boundaries opt unique tests

theorem window_cost {I J : Type} [DecidableEq J] (s : Finset I) (pay : I → Finset J)
    (cover : Finset J) (extra : I → ℕ) (base b h d r same total : ℕ)
    (sub : ∀ i ∈ s, pay i ⊆ cover)
    (freq : ∀ j ∈ cover, (s.filter (fun i => j ∈ pay i)).card ≤ h)
    (occ : cover.card ≤ 2 * b * same)
    (windows : s.card ≤ base * b) (localBound : ∀ i ∈ s, extra i ≤ r * ((pay i).card + 1))
    (refine : total ≤ d * (base + ∑ i ∈ s, extra i)) :
    total ≤ (2*d*r*h)*b*same + d * (1+r*b)*base :=
  Alloc.window_cost s pay cover extra base b h d r same total sub freq occ windows localBound refine

theorem overlay {T : Type} [DecidableEq T] (pool : Finset T) (live : T → ℕ → Prop)
    (n : ℕ) (steady : ∀ i ∈ pool, ConvexOnSteps (live i)) :
    (pool.biUnion (fun i => flips (live i) n)).card ≤ pool.card * 2 :=
  Alloc.overlay pool live n steady

theorem active {T : Type} [DecidableEq T] (pool : Finset T) (live : T → ℕ → Prop)
    (n a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) (i : T) (hi : i ∈ pool)
    (same : ∀ s, a ≤ s → s < b → s ∉ pool.biUnion (fun j => flips (live j) n)) :
    live i a ↔ live i b :=
  Alloc.active pool live n a b ab bn i hi same

theorem envelope (A b L M : ℕ) (F : ℕ → ℕ → ℕ) (positive : 0 < M)
    (base : ∀ d, F 0 d = 1) (initial : ∀ i, F i 0 ≤ M)
    (step : ∀ i d, F (i+1) (d+1) ≤ A*b*F (i+1) d + L*F i d)
    (i d : ℕ) : F i d ≤ M * (L+1)^i * (A*b+1)^d :=
  Alloc.envelope A b L M F positive base initial step i d

theorem exponent (A b a d : ℕ) (large : (A+1)^a ≤ b) (pos : 0 < b) :
    ((A*b+1)^d)^a ≤ (b^d)^(a+1) :=
  Alloc.exponent A b a d large pos

theorem near_linear (A b L M a : ℕ) (F : ℕ → ℕ → ℕ)
    (positive : 0 < M) (large : (A+1)^a ≤ b) (pos : 0 < b)
    (base : ∀ d, F 0 d = 1) (initial : ∀ i, F i 0 ≤ M)
    (step : ∀ i d, F (i+1) (d+1) ≤ A*b*F (i+1) d + L*F i d)
    (i d n : ℕ) (pad : b^d ≤ b*n) :
    (F i d)^a ≤ (M*(L+1)^i)^a * b^(a+1) * n^(a+1) :=
  Alloc.near_linear A b L M a F positive large pos base initial step i d n pad

theorem accumulate (larger smaller next rest A b L H : ℕ)
    (old : rest ≤ H * smaller)
    (row : next ≤ A*b*larger + L*smaller) :
    next + rest ≤ A*b*(larger+smaller) + (L+H)*smaller :=
  Alloc.accumulate larger smaller next rest A b L H old row

theorem overlap {V P : Type} (bags : ℕ → Finset V) (x : ℕ → V → P)
    (interval : ∀ z, ConvexOnSteps (fun i => z ∈ bags i))
    (agree : ∀ i z, z ∈ bags i → z ∈ bags (i+1) → x i z = x (i+1) z)
    (a b : ℕ) (z : V) (ha : z ∈ bags a) (hb : z ∈ bags b) :
    x a z = x b z :=
  Alloc.overlap bags x interval agree a b z ha hb

theorem allocation {V P I : Type} [Fintype I] (bags : ℕ → Finset V) (x : ℕ → V → P)
    (interval : ∀ z, ConvexOnSteps (fun i => z ∈ bags i))
    (agree : ∀ i z, z ∈ bags i → z ∈ bags (i+1) → x i z = x (i+1) z)
    (rep : V → ℕ) (cover : ∀ z, z ∈ bags (rep z))
    (l r : I → V) (owner : I → ℕ) (hl : ∀ i, l i ∈ bags (owner i))
    (hr : ∀ i, r i ∈ bags (owner i)) (price : I → P → P → ℝ → ℝ) (t : ℝ) :
    ∑ i, price i (x (owner i) (l i)) (x (owner i) (r i)) t =
      ∑ i, price i (x (rep (l i)) (l i)) (x (rep (r i)) (r i)) t :=
  Alloc.allocation bags x interval agree rep cover l r owner hl hr price t

theorem lattice {I T : Type} [Fintype I] (s : Finset T)
    (r : I → ℕ) (a : T → I → ℕ) (height : T → ℝ) (sample : T → ℝ)
    (h base : ℝ) (scope : ∀ x ∈ s, ∀ i, a x i ≤ r i)
    (win : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (base + h * (∑ i, a x i : ℕ)) * sample x + height x <
      (base + h * (∑ i, a y i : ℕ)) * sample x + height y) :
    s.card ≤ (∑ i, r i) + 1 :=
  Alloc.lattice s r a height sample h base scope win

theorem penalty {T : Type} (real : T → Prop) (costs : T → ℝ) (limit : ℝ)
    (ban : ∀ x, ¬real x → limit ≤ costs x)
    (a : T) (cheap : costs a < limit) (x : T) (win : ∀ y, costs x ≤ costs y) :
    real x :=
  Alloc.penalty real costs limit ban a cheap x win

theorem scarce {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (sx : Separate x 0 n)
    (available : ∀ a, 0 < a → a ≤ r → ∃ good : Strand → Prop,
      (∀ i, good (x i)) ∧ (∀ j, good (y j)) ∧
      ¬∃ z : Routes (Option K), Separate z (c.d a) (c.e a) ∧ ∀ i, good (z i)) :
    Full c x y :=
  Alloc.scarce c x y sx available

theorem frequency (s : Finset ℕ) (j h : ℕ) :
    (s.filter (fun i => i ≤ j ∧ j ≤ i+h)).card ≤ h+1 :=
  Alloc.frequency s j h

theorem join_count {T U V : Type} [DecidableEq U] [DecidableEq V] (s : Finset T)
    (windows : Finset U) (hints : Finset V) (block : T → U) (hint : T → V)
    (ok : ∀ t ∈ s, block t ∈ windows ∧ hint t ∈ hints)
    (inj : ∀ i ∈ s, ∀ j ∈ s, block i = block j → hint i = hint j → i = j) :
    s.card ≤ windows.card * hints.card :=
  Alloc.join_count s windows hints block hint ok inj

theorem split_cost (b d e z w p q : ℕ)
    (plain : p ≤ e*(b*(2*z)+1)) (focus : q ≤ b*(d*(2*(w+2*z)+1))) :
    p+q ≤ 2*d*b*w + (e*(2*b+1)+5*d*b)*(z+1) :=
  Alloc.split_cost b d e z w p q plain focus

theorem local_row (b h d r G f base same total : ℕ)
    (first : base ≤ G*f)
    (bound : total ≤ (2*d*r*h)*b*same + d * (1+r*b)*base) :
    total ≤ (2*d*r*h)*b*same + (d*(1+r*b)*G)*f :=
  Alloc.local_row b h d r G f base same total first bound

end AllocChallenge
