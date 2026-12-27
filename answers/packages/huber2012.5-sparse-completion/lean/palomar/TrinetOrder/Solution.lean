module
public import TrinetOrder.Tables
public section

namespace TrinetOrderChallenge
open TrinetOrder Finset
open scoped Classical
variable {B V : Type*} [LinearOrder B] {F : Formula B V} {d : Layout B} {x : V → Bool}

theorem apart (p q : Slot B) (h : p ≠ q) : edge p q ∨ edge q p :=
  TrinetOrder.apart p q h

theorem layers (h : Fits F d) (p q : Slot B) : d.layer p = d.layer q :=
  TrinetOrder.layers h p q

theorem extractModel (h : Fits F d) : models F (fun v => d.side (F.base v)) :=
  TrinetOrder.extractModel h

theorem distinct (h : Fits F d) : separated d :=
  TrinetOrder.distinct h

theorem rigid (h : Fits F d) :
    view d = (d.side, directed d.side) :=
  TrinetOrder.rigid h

theorem gate (x y z : Bool) :
    (nae (!x) z false ∧ nae (!y) z false ∧ nae x y (!z)) ↔ z = (x || y) :=
  TrinetOrder.gate x y z

theorem transitive (m : models F x) (p q r : Slot B)
    (a : directed (readLit F x) p q) (b : directed (readLit F x) q r) :
    directed (readLit F x) p r :=
  TrinetOrder.transitive m p q r a b

variable [Fintype B]

theorem rises (m : models F x) (p q : Slot B)
    (e : directed (readLit F x) p q) :
    rank (readLit F x) p < rank (readLit F x) q :=
  TrinetOrder.rises m p q e

theorem encode (m : models F x) : Fits F (pack (readLit F x)) :=
  TrinetOrder.encode m

theorem bijection {N : Type*} (F : Formula B V)
    (get : N → Layout B)
    (sound : ∀ n, Fits F (get n))
    (unique : ∀ n k, separated (get n) → separated (get k) →
      view (get n) = view (get k) → n = k)
    (realize : ∀ c, Fits F (pack c) → ∃ n, (get n).side = c) :
    Function.Bijective (fun n : N =>
      (⟨fun v => (get n).side (F.base v), extractModel (sound n)⟩ :
        {x // models F x})) :=
  TrinetOrder.bijection F get sound unique realize

variable {A C T I : Type*}

theorem route (q : Charge A C T) (a : A) (b : C) :
    q.node (q.left a) (q.right b) = q.localCost + q.payL a + q.payR b :=
  TrinetOrder.route q a b

theorem decompose (s : Finset I) (q : I → Charge A C T) (a : A) (b : C) :
    ∑ i ∈ s, (q i).node ((q i).left a) ((q i).right b) =
      (∑ i ∈ s, (q i).localCost) + (∑ i ∈ s, (q i).payL a) +
      ∑ i ∈ s, (q i).payR b :=
  TrinetOrder.decompose s q a b

theorem combine (f : A → ℕ) (g : C → ℕ) (w u v k l : ℕ)
    (h : Exact f u k) (j : Exact g v l) :
    Exact (fun p : A × C => w + f p.1 + g p.2) (w+u+v) (k*l) :=
  TrinetOrder.combine f g w u v k l h j

theorem alternatives [Fintype I] {D : I → Type*} [∀ i, Finite (D i)]
    (f : ∀ i, D i → ℕ) (v k : I → ℕ) (h : ∀ i, Exact (f i) (v i) (k i))
    (w : ℕ) (lb : ∀ i, w ≤ v i) (hit : ∃ i, w = v i) :
    Exact (fun a : Σ i, D i => f a.1 a.2) w (∑ i, if v i = w then k i else 0) :=
  TrinetOrder.alternatives f v k h w lb hit

theorem cut (x y : Bool) (z : Option Bool) (w cost : ℕ)
    (forced : cost < w → together x y z) :
    cutCost x y z w ≤ 2 * cost :=
  TrinetOrder.cut x y z w cost forced

theorem prune (s : Finset I) (bill loss : I → ℕ) (bound best : ℕ)
    (budget : bound ≤ ∑ i ∈ s, bill i)
    (valid : ∀ i ∈ s, bill i ≤ 2 * loss i)
    (large : 2 * best < bound) :
    best < ∑ i ∈ s, loss i :=
  TrinetOrder.prune s bill loss bound best budget valid large

theorem completeTables {N H : Type*} (tab : N → H → Fin 61)
    (test : (H → Fin 61) → Prop)
    (inj : Function.Injective tab) (dense : ∀ t, test t ↔ ∃ n, tab n = t) :
    Function.Bijective (fun n => (⟨tab n,(dense _).2 ⟨n,rfl⟩⟩ : {t // test t})) :=
  TrinetOrder.completeTables tab test inj dense

theorem capacity {N H : Type*} [Fintype H] [Fintype N] (tab : N → H → Fin 61)
    (inj : Function.Injective tab) : Fintype.card N ≤ 61 ^ Fintype.card H :=
  TrinetOrder.capacity tab inj

theorem dummy {A : Type*} (P : A → Prop) :
    (∃! t : Option A, t.elim True P) ↔ ¬ ∃ a, P a :=
  TrinetOrder.dummy P

theorem intersection {A : Type*} (P : A → Prop) :
    (∃! a, P a) ↔ (∃ a, P a) ∧ ¬ ∃ a b, P a ∧ P b ∧ a ≠ b :=
  TrinetOrder.intersection P

theorem unsigned {V : Type*} (y : V × Bool → Bool) :
    (∀ v, nae (y (v,false)) (y (v,true)) (y (v,true))) ↔
    ∃! x : V → Bool, ∀ v s, y (v,s) = xor (x v) s :=
  TrinetOrder.unsigned y

theorem seed (x : Bool) : nae false true x :=
  TrinetOrder.seed x

end TrinetOrderChallenge
