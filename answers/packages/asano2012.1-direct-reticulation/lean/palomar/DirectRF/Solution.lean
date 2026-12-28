module
public import DirectRF.Distance
public section

namespace DirectRFChallenge
open DirectRF Finset Relation

theorem entry {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (v z : V) (p : ReflTransGen e v z) (other : g v ≠ g z) :
    ReflTransGen e v (root (g z)) :=
  DirectRF.entry e g root cross v z p other

theorem inside {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (anti : ∀ a b, ReflTransGen e a b → ReflTransGen e b a → a = b)
    (down : ∀ a, ReflTransGen e (root (g a)) a)
    (v z : V) (p : ReflTransGen e v z) (same : g v = g z) :
    ReflTransGen (fun a b => e a b ∧ g a = g b) v z :=
  DirectRF.inside e g root cross anti down v z p same

theorem propagate {V : Type} (t r : V → V → Prop) (root : V → V) (time : V → ℕ)
    (scan : Scan t r root time) (s : Finset V) (c : V → Bool) (flat : Flat t s c)
    (v : V) (early : ∀ w ∈ s, time v ≤ time w) (b : V) (edge : Link r v b)
    (safe : b ∉ s) : c b = c (root v) :=
  DirectRF.propagate t r root time scan s c flat v early b edge safe

theorem certificate {V : Type} {k : ℕ} {e f : V → V → Prop}
    (passes : Passes k e f) (s : Finset V) (c : V → Bool)
    (few : s.card ≤ k) (flat : Flat f s c) : Flat e s c :=
  DirectRF.certificate passes s c few flat

theorem marks {L : Type} (x y : L → ℕ) (i j : ℕ) (f : L → Bool)
    (c : ℕ → Bool) (r : ℕ → L) (test : L → Prop)
    (e t : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop)
    (graph : ∀ z, e (.inl (x z)) (.inr (y z)))
    (chosen : ∀ a b, t a b → ∃ z, test z ∧
      ((a = .inl (x z) ∧ b = .inr (y z)) ∨ (b = .inl (x z) ∧ a = .inr (y z))))
    (passes : Passes 2 e t)
    (uniform : ∀ z, x z ≠ i → f z = c (x z))
    (quiet : ∀ z, test z ∨ x z = i → y z ≠ j → f z = f (r (y z)))
    (k : ℕ) (bad : Diff y r f k) : k = j :=
  DirectRF.marks x y i j f c r test e t graph chosen passes uniform quiet k bad

theorem marked {L : Type} (y : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (z : L) (h : f z ≠ f (r (y z))) : Diff y r f (y z) :=
  DirectRF.marked y r f z h

theorem unique {L : Type} (x : L → ℕ) (r : ℕ → L) (f : L → Bool)
    (i j : ℕ) (a : Split x r f i) (b : Split x r f j) : i = j :=
  DirectRF.unique x r f i j a b

theorem away {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i : ℕ) (a : Split x r f i) (b : Split x r g i) (eq : f ∘ r = g ∘ r)
    (z : L) (ne : x z ≠ i) : f z = g z :=
  DirectRF.away x r f g i a b eq z ne

theorem expand {L : Type} (a : L → ℤ) (s : Finset L) (l u : ℤ) :
    ∑ z ∈ s, sep l u (a z) =
    4 * (∑ z ∈ s, a z ^ 2) + (4 - 4*l - 4*u) * (∑ z ∈ s, a z) +
      s.card * ((1-2*l)*(1-2*u)) :=
  DirectRF.expand a s l u

theorem interval {L : Type} [DecidableEq L] (a : L → ℤ) (s t : Finset L) (l u : ℤ)
    (le : l ≤ u) (cut : ∀ z ∈ s ∪ t, z ∈ s ↔ l ≤ a z ∧ a z < u)
    (eq : Moment a s = Moment a t) : s = t :=
  DirectRF.interval a s t l u le cut eq

theorem compare {L : Type} [Fintype L] (x y : L → ℕ) (r t : ℕ → L) (a : L → ℤ)
    (f g : L → Bool) (i j k m : ℕ)
    (fx : Split x r f i) (fy : Split y t f j)
    (gx : Split x r g k) (gy : Split y t g m)
    (l u : ℤ) (le : l ≤ u)
    (shape : ∀ z, x z = i → y z = j → (f z = true ↔ l ≤ a z ∧ a z < u)) :
    Key univ x y r t a i j f = Key univ x y r t a k m g ↔ f = g :=
  DirectRF.compare x y r t a f g i j k m fx fy gx gy l u le shape

theorem discard {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i j k : ℕ) (di : Diff x r f i) (dj : Diff x r f j) (ne : i ≠ j)
    (other : Split x r g k) : f ≠ g :=
  DirectRF.discard x r f g i j k di dj ne other

theorem refine {V : Type} (c word id : V → ℕ)
    (joint : ∀ a b, id a = id b ↔ (c a, word a) = (c b, word b))
    (a b : V) : id a = id b ↔ c a = c b ∧ word a = word b :=
  DirectRF.refine c word id joint a b

theorem multiplicity {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) (v : V) (w : W) (shared : a v = b w) :
    min (s.filter fun i => a i = a v).card (t.filter fun j => b j = b w).card =
    min (s.filter fun i => x i = x v).card (t.filter fun j => y j = y w).card :=
  DirectRF.multiplicity x y a b exactKey s t v w shared

theorem distance {C : Type} (s : Finset C) (x y : C → ℕ) :
    (∑ z ∈ s, (x z - y z + (y z - x z))) + 2 * (∑ z ∈ s, min (x z) (y z)) =
    (∑ z ∈ s, x z) + ∑ z ∈ s, y z :=
  DirectRF.distance s x y

theorem orthogonal {A B D : Type} (left : A → D → Bool) (right : B → D → Bool)
    (full : A → Prop)
    (paths : ∀ i, full i ↔ ∀ j, ∃ k, left i k = true ∧ right j k = true) :
    (∃ i j, ∀ k, left i k = false ∨ right j k = false) ↔ ¬ ∀ i, full i :=
  DirectRF.orthogonal left right full paths

end DirectRFChallenge
