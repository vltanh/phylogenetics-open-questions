module
public import TrinetOrder.Defs
public section

namespace TrinetOrderChallenge
open TrinetOrder Finset
open scoped Classical
variable {B V : Type*} [LinearOrder B] {F : Formula B V} {d : Layout B} {x : V → Bool}

theorem apart (p q : Slot B) (h : p ≠ q) : edge p q ∨ edge q p := by
  sorry

theorem layers (h : Fits F d) (p q : Slot B) : d.layer p = d.layer q := by
  sorry

theorem extractModel (h : Fits F d) : models F (fun v => d.side (F.base v)) := by
  sorry

theorem distinct (h : Fits F d) : separated d := by
  sorry

theorem rigid (h : Fits F d) :
    view d = (d.side, directed d.side) := by
  sorry

theorem gate (x y z : Bool) :
    (nae (!x) z false ∧ nae (!y) z false ∧ nae x y (!z)) ↔ z = (x || y) := by
  sorry

theorem transitive (m : models F x) (p q r : Slot B)
    (a : directed (readLit F x) p q) (b : directed (readLit F x) q r) :
    directed (readLit F x) p r := by
  sorry

variable [Fintype B]

theorem rises (m : models F x) (p q : Slot B)
    (e : directed (readLit F x) p q) :
    rank (readLit F x) p < rank (readLit F x) q := by
  sorry

theorem encode (m : models F x) : Fits F (pack (readLit F x)) := by
  sorry

theorem bijection {N : Type*} (F : Formula B V)
    (get : N → Layout B)
    (sound : ∀ n, Fits F (get n))
    (unique : ∀ n k, separated (get n) → separated (get k) →
      view (get n) = view (get k) → n = k)
    (realize : ∀ c, Fits F (pack c) → ∃ n, (get n).side = c) :
    Function.Bijective (fun n : N =>
      (⟨fun v => (get n).side (F.base v), extractModel (sound n)⟩ :
        {x // models F x})) := by
  sorry

variable {A C T I : Type*}

theorem route (q : Charge A C T) (a : A) (b : C) :
    q.node (q.left a) (q.right b) = q.localCost + q.payL a + q.payR b := by
  sorry

theorem decompose (s : Finset I) (q : I → Charge A C T) (a : A) (b : C) :
    ∑ i ∈ s, (q i).node ((q i).left a) ((q i).right b) =
      (∑ i ∈ s, (q i).localCost) + (∑ i ∈ s, (q i).payL a) +
      ∑ i ∈ s, (q i).payR b := by
  sorry

theorem combine (f : A → ℕ) (g : C → ℕ) (w u v k l : ℕ)
    (h : Exact f u k) (j : Exact g v l) :
    Exact (fun p : A × C => w + f p.1 + g p.2) (w+u+v) (k*l) := by
  sorry

theorem alternatives [Fintype I] {D : I → Type*} [∀ i, Finite (D i)]
    (f : ∀ i, D i → ℕ) (v k : I → ℕ) (h : ∀ i, Exact (f i) (v i) (k i))
    (w : ℕ) (lb : ∀ i, w ≤ v i) (hit : ∃ i, w = v i) :
    Exact (fun a : Σ i, D i => f a.1 a.2) w (∑ i, if v i = w then k i else 0) := by
  sorry

theorem cut (x y : Bool) (z : Option Bool) (w cost : ℕ)
    (forced : cost < w → together x y z) :
    cutCost x y z w ≤ 2 * cost := by
  sorry

theorem prune (s : Finset I) (bill loss : I → ℕ) (bound best : ℕ)
    (budget : bound ≤ ∑ i ∈ s, bill i)
    (valid : ∀ i ∈ s, bill i ≤ 2 * loss i)
    (large : 2 * best < bound) :
    best < ∑ i ∈ s, loss i := by
  sorry

theorem completeTables {N H : Type*} (tab : N → H → Fin 61)
    (test : (H → Fin 61) → Prop)
    (inj : Function.Injective tab) (dense : ∀ t, test t ↔ ∃ n, tab n = t) :
    Function.Bijective (fun n => (⟨tab n,(dense _).2 ⟨n,rfl⟩⟩ : {t // test t})) := by
  sorry

theorem capacity {N H : Type*} [Fintype H] [Fintype N] (tab : N → H → Fin 61)
    (inj : Function.Injective tab) : Fintype.card N ≤ 61 ^ Fintype.card H := by
  sorry

theorem dummy {A : Type*} (P : A → Prop) :
    (∃! t : Option A, t.elim True P) ↔ ¬ ∃ a, P a := by
  sorry

theorem intersection {A : Type*} (P : A → Prop) :
    (∃! a, P a) ↔ (∃ a, P a) ∧ ¬ ∃ a b, P a ∧ P b ∧ a ≠ b := by
  sorry

theorem unsigned {V : Type*} (y : V × Bool → Bool) :
    (∀ v, nae (y (v,false)) (y (v,true)) (y (v,true))) ↔
    ∃! x : V → Bool, ∀ v s, y (v,s) = xor (x v) s := by
  sorry

theorem seed (x : Bool) : nae false true x := by
  sorry

end TrinetOrderChallenge
