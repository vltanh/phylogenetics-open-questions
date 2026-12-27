module
public import StemShift.Finite
public import StemShift.Lengths
public import StemShift.Sharp
public section

namespace StemShiftChallenge
open StemShift StemShift.Example Finset
open scoped Classical
variable {S T K V : Type}

theorem openCase (key : S → K) (id' : T → K) (image : S → T)
    (matchKey : ∀ p, id' (image p) = key p) (unique : Function.Injective id')
    (sep : S → S → Prop) (openMap : ∀ p q, sep p q → image p ≠ image q)
    (p q : S) (h : sep p q) : key p ≠ key q :=
  StemShift.openCase key id' image matchKey unique sep openMap p q h

theorem children (A : K → S) (B : K → T) (allA : Function.Surjective A)
    (allB : Function.Surjective B) (apart : ∀ p q, A p ≠ A q → B p ≠ B q)
    (fork : ∀ i j : T, i ≠ j → ∃ p q, B p = i ∧ B q = j ∧ A p ≠ A q) :
    ∃ f : S ≃ T, ∀ p, f (A p) = B p :=
  StemShift.children A B allA allB apart fork

theorem fixed (B : Block K) (b : ℝ) (hb : b ∈ B.tgt) :
    b ∈ B.src ∧ B.send b = b :=
  StemShift.fixed B b hb

theorem rows (B : Block K) (b : ℝ) (hb : b ∈ B.tgt) :
    0 ∈ shifts B b ∧ (∀ d ∈ shifts B b, 0 ≤ d) ∧
    ∀ k, adds (shifts B b) (B.left k) (B.right k) :=
  StemShift.rows B b hb

theorem recurs (D : Finset ℝ) (s t : K → Set ℝ)
    (pos : ∀ d ∈ D, 0 ≤ d) (nn : ∀ k x, x ∈ s k → 0 ≤ x)
    (h : ∀ k, adds D (s k) (t k)) (d : ℝ) (hd : d ∈ D) :
    ∀ k, 0 ∈ t k → d ∈ t k :=
  StemShift.recurs D s t pos nn h d hd

theorem descent (B : Block K) (non : B.tgt.Nonempty)
    (zero : ∀ b ∈ B.tgt, ∀ d ∈ shifts B b, d = 0) :
    (∀ a ∈ B.src, B.send a = a) ∧ B.src = B.tgt ∧ B.left = B.right :=
  StemShift.descent B non zero

theorem repetition (D : Finset ℝ) (s t : K → Set ℝ)
    (pos : ∀ d ∈ D, 0 ≤ d) (nn : ∀ k x, x ∈ s k → 0 ≤ x)
    (h : ∀ k, adds D (s k) (t k)) (d : ℝ) (hd : d ∈ D) (nz : 0 < d) :
    uniformShift t :=
  StemShift.repetition D s t pos nn h d hd nz

theorem rigid (B : Block K) (non : B.tgt.Nonempty) (stop : ¬ uniformShift B.right) :
    (∀ a ∈ B.src, B.send a = a) ∧ B.src = B.tgt ∧ B.left = B.right :=
  StemShift.rigid B non stop

theorem test (D : Finset ℝ) (t : Set ℝ) :
    (∃ s, adds D s t) ↔ adds D (core t D) t :=
  StemShift.test D t

theorem endpoints (D : Finset ℝ) (t : Set ℝ) (y : ℝ) :
    offset t D y ↔ ∃ d ∈ D, ∃ x ∈ t, y = d+x :=
  StemShift.endpoints D t y

theorem stem (D : Finset ℝ) (s t : Set ℝ) (h : adds D s t) (c y : ℝ) :
    (∃ a ∈ D.image (fun d => c+d), y-a ∈ s) ↔ y-c ∈ t :=
  StemShift.stem D s t h c y

theorem assemble (s : Set V) (R : V → V → Prop) (part : S → Set V)
    (child : S → T) (many : ∀ i, ∃ j, child i ≠ child j)
    (cover : ∀ v ∈ s, ∃ i, v ∈ part i)
    (inside : ∀ i, connects (part i) R)
    (cross : ∀ i j, child i ≠ child j → ∃ x ∈ part i, ∃ y ∈ part j, R x y) :
    connects s R :=
  StemShift.assemble s R part child many cover inside cross

theorem overlap (s : Set V) (R : V → V → Prop) (connected : connects s R)
    (blue red : V → Prop) (a b : V) (ha : a ∈ s) (hb : b ∈ s)
    (ba : blue a) (rb : red b)
    (cover : ∀ u v, R u v → (blue u ∧ blue v) ∨ (red u ∧ red v)) :
    ∃ x, blue x ∧ red x :=
  StemShift.overlap s R connected blue red a b ha hb ba rb cover

theorem collision (D : Finset ℝ) (src : K → Set ℝ) (tgt : Set (K × ℝ))
    (R : (K × ℝ) → (K × ℝ) → Prop) (conn : connects tgt R)
    (a b : K × ℝ) (ha : a ∈ tgt) (hb : b ∈ tgt)
    (zero : a.2 ∈ src a.1)
    (other : ∃ d ∈ D, 0 < d ∧ b.2-d ∈ src b.1)
    (cover : ∀ u v, R u v → ∃ d ∈ D, 0 ≤ d ∧ u.2-d ∈ src u.1 ∧ v.2-d ∈ src v.1) :
    ∃ x z, z ∈ src x ∧ ∃ d ∈ D, 0 < d ∧ z-d ∈ src x :=
  StemShift.collision D src tgt R conn a b ha hb zero other cover

theorem relations (root : S → ℝ) (down : T → ℝ) (table : K → Set ℝ)
    (shift : uniformShift table)
    (arms : ∀ i, ∃ k, 0 ∈ table k ∧ ∃ b : Finset T, ∀ d ∈ table k, 0 < d →
      ∃ a : Finset T, root i + ∑ j ∈ b, down j = ∑ j ∈ a, down j) :
    ∃ A B : S → Finset T, ∀ i, root i = signed down (A i) (B i) :=
  StemShift.relations root down table shift arms

theorem independent (s : Finset S) (A B : S → Finset T) (c : S → ℝ)
    (h : ∀ (x : S → ℝ) (y : T → ℝ),
      ∑ i ∈ s, c i * (x i - signed y (A i) (B i)) = 0) :
    ∀ j ∈ s, c j = 0 :=
  StemShift.independent s A B c h

theorem extreme (table : K → Set ℝ) (key : K) (p : ℝ) (base : 0 ∈ table key)
    (bound : ∀ d ∈ table key, d+p ≤ p) : ¬ uniformShift table :=
  StemShift.extreme table key p base bound

theorem descendant (D : Finset ℝ) (s t : Set ℝ) (h : adds D s t)
    (z : 0 ∈ D) (d : ℝ) (pos : 0 < d) (hd : d ∈ D) (y : ℝ) (hy : y ∈ t) :
    ∃ x ∈ t, x ≠ y :=
  StemShift.descendant D s t h z d pos hd y hy

theorem singleRow (B : Block K) (k : K) (r : ℝ) (row : B.right k = {r})
    (a : ℝ) (ha : a ∈ B.src) : B.send a = a :=
  StemShift.singleRow B k r row a ha

theorem sameDepths (p q : List (ℝ × V))
    (noOpen : ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j)
    (eq : p.map Prod.fst = q.map Prod.fst) : p = q :=
  StemShift.sameDepths p q noOpen eq

theorem multiplicity (paths : Finset (List (ℝ × V))) (internal : Finset ℝ)
    (order : ∀ p ∈ paths, (p.map Prod.fst).SortedLT)
    (sub : ∀ p ∈ paths, (p.map Prod.fst).toFinset ⊆ internal)
    (same : ∀ p ∈ paths, ∀ q ∈ paths, ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j) :
    paths.card ≤ 2^internal.card :=
  StemShift.multiplicity paths internal order sub same

theorem occurrences (paths : Finset (List (ℝ × V))) (internal : Finset ℝ)
    (order : ∀ p ∈ paths, (p.map Prod.fst).SortedLT)
    (sub : ∀ p ∈ paths, (p.map Prod.fst).toFinset ⊆ internal)
    (same : ∀ p ∈ paths, ∀ q ∈ paths, ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j) :
    ∑ p ∈ paths, (p.length+1) ≤ 2^internal.card * (internal.card+1) :=
  StemShift.occurrences paths internal order sub same

theorem shortBound (paths : Finset (List (ℝ × V))) (internal : Finset ℝ)
    (order : ∀ p ∈ paths, (p.map Prod.fst).SortedLT)
    (sub : ∀ p ∈ paths, (p.map Prod.fst).toFinset ⊆ internal)
    (same : ∀ p ∈ paths, ∀ q ∈ paths, ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j)
    (m : ℝ) (last : m ∈ internal)
    (prefixFree : ∀ p ∈ paths, ∀ q ∈ paths,
      (p.map Prod.fst).toFinset.erase m = (q.map Prod.fst).toFinset.erase m →
        (m ∈ (p.map Prod.fst).toFinset ↔ m ∈ (q.map Prod.fst).toFinset)) :
    paths.card ≤ 2^(internal.card-1) :=
  StemShift.shortBound paths internal order sub same m last prefixFree

theorem smallCone (G : Cone) (hs : G.separated) (D : Finset ℝ)
    (nonneg : ∀ t ∈ D, 0 ≤ t) (zero : 0 ∈ D) (d : ℝ) (pos : 0 < d) (hd : d ∈ D)
    (s : ℝ × ℝ → Set ℝ) (nn : ∀ k x, x ∈ s k → 0 ≤ x) :
    ¬ ∀ k, adds D (s k) (G.table k) := by
  exact StemShift.Cone.obstruction G hs D nonneg zero d pos hd s nn

theorem exactFactor (e : Edges) (D : Finset ℝ) (nn : ∀ t ∈ D, 0 ≤ t)
    (zero : 0 ∈ D) (nontriv : ∃ t ∈ D, 0 < t) :
    fits e D ↔ equalities e ∧ D = {0,e.d} := by
  exact StemShift.Example.characterize e D nn zero nontriv

theorem forkFactor (e : Edges) (h : equalities e) (p q : ℝ) :
    adds {0,e.d} (base e p q) (row e p q) := by
  exact StemShift.Example.forkRows e h p q

theorem leafFactor (e : Edges) (h : equalities e) (x y : ℝ) (hy : y = x) :
    adds {0,e.d} {e.a+x,e.d+e.a+y} {e.a+x,e.d+e.b+y,e.d+e.c+x} := by
  exact StemShift.Example.singleRows e h x y hy

end StemShiftChallenge
