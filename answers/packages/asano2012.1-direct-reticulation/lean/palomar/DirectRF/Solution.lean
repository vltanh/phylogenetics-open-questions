module

public import DirectRF.Joint
public import DirectRF.Reduction

@[expose] public section
namespace DirectRFChallenge
open DirectRF
open Finset Relation TestVertex

theorem entry {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (v z : V) (p : ReflTransGen e v z) (other : g v ≠ g z) :
    ReflTransGen e v (root (g z)) := by
  exact DirectRF.entry e g root cross v z p other

theorem inside {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (anti : ∀ a b, ReflTransGen e a b → ReflTransGen e b a → a = b)
    (down : ∀ a, ReflTransGen e (root (g a)) a)
    (v z : V) (p : ReflTransGen e v z) (same : g v = g z) :
    ReflTransGen (fun a b => e a b ∧ g a = g b) v z := by
  exact DirectRF.inside e g root cross anti down v z p same

theorem propagate {V : Type} (t r : V → V → Prop) (root : V → V) (time : V → ℕ)
    (scan : Scan t r root time) (s : Finset V) (c : V → Bool) (flat : Flat t s c)
    (v : V) (early : ∀ w ∈ s, time v ≤ time w) (b : V) (edge : Link r v b)
    (safe : b ∉ s) : c b = c (root v) := by
  exact DirectRF.propagate t r root time scan s c flat v early b edge safe

theorem certificate {V : Type} {k : ℕ} {e f : V → V → Prop}
    (passes : Passes k e f) (s : Finset V) (c : V → Bool)
    (few : s.card ≤ k) (flat : Flat f s c) : Flat e s c := by
  exact DirectRF.certificate passes s c few flat

theorem marks {L : Type} (x y : L → ℕ) (i j : ℕ) (f : L → Bool)
    (c : ℕ → Bool) (r : ℕ → L) (test : L → Prop)
    (e t : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop)
    (graph : ∀ z, e (.inl (x z)) (.inr (y z)))
    (chosen : ∀ a b, t a b → ∃ z, test z ∧
      ((a = .inl (x z) ∧ b = .inr (y z)) ∨ (b = .inl (x z) ∧ a = .inr (y z))))
    (passes : Passes 2 e t)
    (uniform : ∀ z, x z ≠ i → f z = c (x z))
    (quiet : ∀ z, test z ∨ x z = i → y z ≠ j → f z = f (r (y z)))
    (k : ℕ) (bad : Diff y r f k) : k = j := by
  exact DirectRF.marks x y i j f c r test e t graph chosen passes uniform quiet k bad

theorem marked {L : Type} (y : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (z : L) (h : f z ≠ f (r (y z))) : Diff y r f (y z) := by
  exact DirectRF.marked y r f z h

theorem discard {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i j k : ℕ) (di : Diff x r f i) (dj : Diff x r f j) (ne : i ≠ j)
    (other : Split x r g k) : f ≠ g := by
  exact DirectRF.discard x r f g i j k di dj ne other

theorem unique {L : Type} (x : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (i j : ℕ) (a : Split x r f i) (b : Split x r f j) : i = j := by
  exact DirectRF.unique x r f i j a b

theorem away {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i : ℕ) (a : Split x r f i) (b : Split x r g i) (eq : f ∘ r = g ∘ r)
    (z : L) (ne : x z ≠ i) : f z = g z := by
  exact DirectRF.away x r f g i a b eq z ne

theorem expand {L : Type} (a : L → ℤ) (s : Finset L) (l u : ℤ) :
    ∑ z ∈ s, sep l u (a z) =
    4 * (∑ z ∈ s, a z ^ 2) + (4 - 4*l - 4*u) * (∑ z ∈ s, a z) +
      s.card * ((1-2*l)*(1-2*u)) := by
  exact DirectRF.expand a s l u

theorem interval {L : Type} [DecidableEq L] (a : L → ℤ) (s t : Finset L) (l u : ℤ)
    (le : l ≤ u) (cut : ∀ z ∈ s ∪ t, z ∈ s ↔ l ≤ a z ∧ a z < u)
    (eq : Moment a s = Moment a t) : s = t := by
  exact DirectRF.interval a s t l u le cut eq

theorem compare {L : Type} [Fintype L] (x y : L → ℕ) (r t : ℕ → L) (a : L → ℤ)
    (f g : L → Bool) (i j k m : ℕ)
    (fx : Split x r f i) (fy : Split y t f j)
    (gx : Split x r g k) (gy : Split y t g m)
    (l u : ℤ) (le : l ≤ u)
    (shape : ∀ z, x z = i → y z = j → (f z = true ↔ l ≤ a z ∧ a z < u)) :
    Key univ x y r t a i j f = Key univ x y r t a k m g ↔ f = g := by
  exact DirectRF.compare x y r t a f g i j k m fx fy gx gy l u le shape

theorem multiplicity {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) (v : V) (w : W) (shared : a v = b w) :
    min (s.filter fun i => a i = a v).card (t.filter fun j => b j = b w).card =
    min (s.filter fun i => x i = x v).card (t.filter fun j => y j = y w).card := by
  exact DirectRF.multiplicity x y a b exactKey s t v w shared

theorem total_overlap {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) :
    overlap a b s t = overlap x y s t := by
  exact DirectRF.total_overlap x y a b exactKey s t

theorem distance {C : Type} (s : Finset C) (x y : C → ℕ) :
    (∑ z ∈ s, (x z - y z + (y z - x z))) + 2 * (∑ z ∈ s, min (x z) (y z)) =
    (∑ z ∈ s, x z) + ∑ z ∈ s, y z := by
  exact DirectRF.distance s x y

theorem refine {V : Type} (c word id : V → ℕ)
    (joint : ∀ a b, id a = id b ↔ (c a, word a) = (c b, word b))
    (a b : V) : id a = id b ↔ c a = c b ∧ word a = word b := by
  exact DirectRF.refine c word id joint a b

theorem paired_key {V W R S K H : Type} (x : V → R) (y : W → R) (a : V → K) (b : W → K)
    (u : V → S) (v : W → S) (c : V → H) (d : W → H)
    (reach : ∀ i j, a i = b j ↔ x i = y j)
    (strict : ∀ i j, c i = d j ↔ u i = v j) (i : V) (j : W) :
    (a i,c i) = (b j,d j) ↔ (x i,u i) = (y j,v j) := by
  exact DirectRF.paired_key x y a b u v c d reach strict i j

theorem eligibility {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) (ok : W → Prop) [DecidablePred ok]
    (weight : V → ℕ) : charge a b s t ok weight = charge x y s t ok weight := by
  exact DirectRF.eligibility x y a b exactKey s t ok weight

theorem strict_pair {V W R K L : Type} [DecidableEq L]
    (x : V → R) (y : W → R) (a : V → K) (b : W → K)
    (u : V → Finset L) (v : W → Finset L) (p : L → ℤ)
    (reach : ∀ i j, a i = b j ↔ x i = y j) (i : V) (j : W)
    (order : ∀ q, ∃ l r : ℤ, l ≤ r ∧ ∀ z, z ∈ u q ↔ l ≤ p z ∧ p z < r) :
    (a i,Moment p (u i)) = (b j,Moment p (v j)) ↔ (x i,u i) = (y j,v j) := by
  exact DirectRF.strict_pair x y a b u v p reach i j order

theorem orthogonal {A B D : Type} (left : A → D → Bool) (right : B → D → Bool)
    (full : A → Prop)
    (paths : ∀ i, full i ↔ ∀ j, ∃ k, left i k = true ∧ right j k = true) :
    (∃ i j, ∀ k, left i k = false ∨ right j k = false) ↔ ¬ ∀ i, full i := by
  exact DirectRF.orthogonal left right full paths

theorem test_path {I J D : Type} (left : I → D → Bool) (right : J → D → Bool) (i : I) (j : J) :
    ReflTransGen (TestArc left right) (row i) (leaf j) ↔
      ∃ k, left i k = true ∧ right j k = true := by
  exact DirectRF.test_path left right i j

theorem test_orthogonal {I J D : Type} (left : I → D → Bool) (right : J → D → Bool) :
    (∃ i j, ∀ k, left i k = false ∨ right j k = false) ↔ ¬ ∀ i, FullRow left right i := by
  exact DirectRF.test_orthogonal left right

end DirectRFChallenge
