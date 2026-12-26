module
public import BranchDLT.Opt
public section

namespace BranchDLTChallenge
open BranchDLT Finset
open scoped Classical
variable {I P : Type*}

theorem endpoint (d : P → ℤ) (hd : arc d) (p : P) (hp : d p ≠ 0) :
    ∃ x z, sign z ∧ ∀ q, z*d q = unitAt p q - unitAt x q :=
  BranchDLT.endpoint d hd p hp

theorem orient (s : Finset I) (d : I → P → ℤ) (hd : ∀ i ∈ s, arc (d i)) :
    ∃ c : I → ℤ, (∀ i, sign (c i)) ∧
      ∀ p, -1 ≤ ∑ i ∈ s, c i*d i p ∧ ∑ i ∈ s, c i*d i p ≤ 1 :=
  BranchDLT.orient s d hd

variable [Fintype I]

theorem balance (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ) (stay : P)
    (l m r : ℤ) (mid : l+r = 2*m) (f g : I → P)
    (hf : works ok stay l f) (hg : works ok stay r g) :
    ∃ u v, works ok stay m u ∧ works ok stay m v ∧
      total w a b m u + total w a b m v = total w a b l f + total w a b r g :=
  BranchDLT.balance ok w a b stay l m r mid f g hf hg

theorem convex (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ) (stay : P)
    (l m r x y z : ℤ) (mid : l+r = 2*m) (L : optimum ok w a b stay l x)
    (M : optimum ok w a b stay m y) (R : optimum ok w a b stay r z) :
    2*y ≤ x+z :=
  BranchDLT.convex ok w a b stay l m r x y z mid L M R

theorem monotoneCapacity (ok : I → P → Prop) (stay : P) (l r : ℤ) (h : l ≤ r)
    (f : I → P) (hf : works ok stay l f) : works ok stay r f :=
  BranchDLT.monotoneCapacity ok stay l r h f hf

theorem sizeLoad (f : I → P) (p : P) :
    load f p = (Fintype.card {i // f i = p} : ℤ) :=
  BranchDLT.sizeLoad f p

theorem pack (stay : P) (m : ℕ) (f : I → P) :
    packing stay m f ↔ capacity stay m f :=
  BranchDLT.pack stay m f

theorem ancestry [Nonempty I] (stay : P) (f : I → P) :
    exactLCA stay f ↔ capacity stay (Fintype.card I - 1 : ℤ) f :=
  BranchDLT.ancestry stay f

theorem compose (rule : P → Prop) (fee : P → ℤ) (A : P → I → Set ℤ)
    (v : P → I → ℤ) (x : ℤ)
    (values : ∀ p, rule p → ∀ i, (A p i).Nonempty → best (A p i) (v p i)) :
    best (assemble rule fee A) x ↔
      best {y | ∃ p, rule p ∧ (∀ i, (A p i).Nonempty) ∧ fee p + ∑ i, v p i = y} x :=
  BranchDLT.compose rule fee A v x values

theorem envelope (s : P → Set ℤ) (v : P → ℤ)
    (hv : ∀ p, (s p).Nonempty → best (s p) (v p)) (x : ℤ) :
    best {z | ∃ p, z ∈ s p} x ↔ best {z | ∃ p, (s p).Nonempty ∧ v p = z} x :=
  BranchDLT.envelope s v hv x

theorem shared (s : I → P → ℤ) (q : I → P) (p : P)
    (minimizes : ∀ i a, s i (q i) ≤ s i a) :
    (∑ i, s i (q i)) ≤ ∑ i, s i p ∧
    ((∑ i, s i (q i)) = ∑ i, s i p ↔ ∀ i, s i (q i) = s i p) :=
  BranchDLT.shared s q p minimizes

theorem vertical (D L d k r m : ℤ) :
    ordinary D L d k r m = (D+d*L)*m - D + D*r - L*(k-r) :=
  BranchDLT.vertical D L d k r m

theorem horizontal (D L T r m v h : ℤ) :
    donor D L T r m v h = (D+L)*m - D + D*r - L*v + T*h :=
  BranchDLT.horizontal D L T r m v h

theorem binary (D L T : ℤ) :
    ordinary D L 2 2 2 0 = D ∧ ordinary D L 2 2 1 1 = D+L ∧
    ordinary D L 2 2 0 1 = 0 ∧ donor D L T 2 0 0 0 = D ∧
    donor D L T 1 1 1 0 = D ∧ donor D L T 1 1 0 1 = D+L+T ∧
    donor D L T 0 1 1 1 = T ∧ donor D 0 T 1 1 0 1 = D+T :=
  BranchDLT.binary D L T

theorem splitPrice (D L d r k m : ℤ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hk : 2 ≤ k) (cover : k-r ≤ d*m) (pos : 0 ≤ D) (loss : 0 ≤ L) :
    0 ≤ ordinary D L d k r m :=
  BranchDLT.splitPrice D L d r k m hr hm hk cover pos loss

theorem tighten (w : I → P → ℤ) (a b : ℤ) (ha : 0 ≤ a)
    (stay : P) (m : ℤ) (hm : 0 ≤ m) (f : I → P) (cap : capacity stay m f) :
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ m ∧ capacity stay l f ∧
      (l = 0 ∨ ∃ p, p ≠ stay ∧ load f p = l) ∧ total w a b l f ≤ total w a b m f :=
  BranchDLT.tighten w a b ha stay m hm f cap

theorem searchValue (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ) (stay : P)
    (k m v : ℤ) (M : optimum ok w a b stay m v) (lo : 0 ≤ m) (hi : m < k)
    (minimal : ∀ l, 0 ≤ l → l < k → ∀ y, optimum ok w a b stay l y → v ≤ y)
    (existsMin : ∀ l f, works ok stay l f → ∃ y, optimum ok w a b stay l y) :
    best {z | ∃ l f, 0 ≤ l ∧ l < k ∧ works ok stay l f ∧ total w a b l f = z} v :=
  BranchDLT.searchValue ok w a b stay k m v M lo hi minimal existsMin

theorem hardOpt [Nonempty I] (stay : P) (A : I → P → Set ℤ)
    (v : I → P → ℤ) (a b : ℤ) (c : I → P → ℤ) (ha : 0 ≤ a)
    (values : ∀ i p, (A i p).Nonempty → best (A i p) (v i p)) (z : ℤ) :
    best (assemble (fun h : ℤ × (I → P) =>
        0 ≤ h.1 ∧ exactLCA stay h.2 ∧ capacity stay h.1 h.2 ∧
        (h.1 = 0 ∨ ∃ p, p ≠ stay ∧ load h.2 p = h.1))
      (fun h => total c a b h.1 h.2) (fun h i => A i (h.2 i))) z ↔
    best {y | ∃ m f, 0 ≤ m ∧ m < (Fintype.card I : ℤ) ∧
      works (fun i p => (A i p).Nonempty) stay m f ∧
      total (fun i p => c i p + v i p) a b m f = y} z :=
  BranchDLT.hardOpt stay A v a b c ha values z

theorem rise (C : ℤ → ℤ) (l r : ℤ)
    (cv : ∀ x, l < x → x < r → 2*C x ≤ C (x-1) + C (x+1))
    (i j : ℤ) (a : l ≤ i) (b : i ≤ j) (c : j < r) :
    C (i+1) - C i ≤ C (j+1) - C j :=
  BranchDLT.rise C l r cv i j a b c

theorem cut (C : ℤ → ℤ) (l r : ℤ)
    (cv : ∀ x, l < x → x < r → 2*C x ≤ C (x-1) + C (x+1))
    (m : ℤ) (lo : l ≤ m) (hi : m < r) :
    (C m ≤ C (m+1) → ∀ x, m ≤ x → x ≤ r → C m ≤ C x) ∧
    (C (m+1) ≤ C m → ∀ x, l ≤ x → x ≤ m+1 → C (m+1) ≤ C x) :=
  BranchDLT.cut C l r cv m lo hi

variable [Fintype P]

theorem assignment (w : I → P → ℤ) (ok : I → P → Prop) (u : I → ℤ) (v : P → ℤ)
    (signs : ∀ p, v p ≤ 0) (dual : ∀ i p, ok i p → u i + v p ≤ w i p)
    (f : I → P) (fi : Function.Injective f) (allowed : ∀ i, ok i (f i))
    (tight : ∀ i, u i + v (f i) = w i (f i))
    (free : ∀ p, (∀ i, f i ≠ p) → v p = 0) :
    (∀ i, ok i (f i)) ∧ ∀ g : I → P, Function.Injective g → (∀ i, ok i (g i)) →
        (∑ i, w i (f i)) ≤ ∑ i, w i (g i) :=
  BranchDLT.assignment w ok u v signs dual f fi allowed tight free

end BranchDLTChallenge
