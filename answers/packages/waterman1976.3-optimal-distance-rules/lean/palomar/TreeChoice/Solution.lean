module
public import TreeChoice.Paths
public import TreeChoice.Historical
public import TreeChoice.Capacity
public import TreeChoice.Limits
public section

namespace TreeChoiceChallenge
open TreeChoice Finset Filter Topology
open scoped Classical

section
variable {X P Q : Type} {d : X → X → ℝ} {o : X}
theorem lengths (p : Paths X P d o) (x y : X) : p.common x y = fork d o x y :=
  TreeChoice.lengths p x y
end

section
variable {X P Q : Type} {d : X → X → ℝ} {o : X}
theorem reunion (p : Paths X P d o) (x y : X) (t : ℝ)
    (hx : t ∈ Set.Icc 0 (d o x)) (hy : t ∈ Set.Icc 0 (d o y)) :
    p.point x t = p.point y t ↔ t ≤ fork d o x y :=
  TreeChoice.reunion p x y t hx hy
end

section
variable {X P Q : Type} {d : X → X → ℝ} {o : X}
theorem uniqueness (p : Paths X P d o) (q : Paths X Q d o) :
    ∃ f : P ≃ Q, (∀ a b, q.len (f a) (f b) = p.len a b) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 (d o x), f (p.point x t) = q.point x t :=
  TreeChoice.uniqueness p q
end

section
variable {X P Q : Type} {d : X → X → ℝ} {o : X}
theorem sequential (p : Paths X P d o) (S : Finset X) (ne : S.Nonempty) (y : X) :
    ∃ x ∈ S, let h := fork d o y x
             0 ≤ h ∧ h ≤ d o y ∧ h ≤ d o x ∧
               ∀ t ∈ Set.Icc 0 (d o y),
                 (∃ z ∈ S, ∃ u ∈ Set.Icc 0 (d o z), p.point y t = p.point z u) ↔ t ≤ h :=
  TreeChoice.sequential p S ne y
end

section
theorem sellers :
    edit w1 w2 = 2 ∧ edit w1 w3 = 4 ∧ edit w1 w4 = 4 ∧
    edit w2 w3 = 3 ∧ edit w2 w4 = 4 ∧ edit w3 w4 = 2 :=
  TreeChoice.sellers
end

section
theorem nonadditive :
    edit w1 w2 + edit w3 w4 < edit w1 w4 + edit w2 w3 ∧
      edit w1 w4 + edit w2 w3 < edit w1 w3 + edit w2 w4 :=
  TreeChoice.nonadditive
end

section
theorem stability (x y z u v w e ε : ℝ)
    (split : x + 2*e ≤ y ∧ x + 2*e ≤ z)
    (dist : |u-x| ≤ 2*ε ∧ |v-y| ≤ 2*ε ∧ |w-z| ≤ 2*ε)
    (radius : 2*ε < e) : u < v ∧ u < w :=
  TreeChoice.stability x y z u v w e ε split dist radius
end

section
theorem jc_inverse (d : ℝ) :
    -(3/4) * Real.log (1 - (4/3) * (3/4 * (1-Real.exp (-(4/3)*d)))) = d :=
  TreeChoice.jc_inverse d
end

section
theorem table_order (f : ℝ → ℕ) (mono : Monotone f) (one : f 15.75 = 2) :
    f 14.92 ≠ 8 :=
  TreeChoice.table_order f mono one
end

section
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
omit [Fintype Y] in
theorem choose_best (w : Y → A → ℝ) : ∃ r, best w r :=
  TreeChoice.choose_best w
end

section
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
omit [Fintype A] [Nonempty A] in
theorem sum_rule (w : X → A → ℝ) (f : X → Y) (r : Y → A) :
    score w (r ∘ f) = score (cell w f) r :=
  TreeChoice.sum_rule w f r
end

section
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
theorem optimal (w : X → A → ℝ) (f : X → Y) (r : Y → A) :
    (∀ s : Y → A, score w (s ∘ f) ≤ score w (r ∘ f)) ↔ best (cell w f) r :=
  TreeChoice.optimal w f r
end

section
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
omit [Fintype Y] [Fintype A] [Nonempty A] in
theorem full (w : X → A → ℝ) (f : X → Y) (r : Y → A) (s : X → A) (hs : best w s) :
    score w (r ∘ f) = score w s ↔ best w (r ∘ f) :=
  TreeChoice.full w f r s hs
end

section
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
omit [Fintype Y] [Fintype A] [Nonempty A] in
theorem loss (w : X → A → ℝ) (f : X → Y) (r : Y → A) (s : X → A) (hs : best w s)
    (x y : X) (eq : f x = f y) (bad : ∀ a, w x a < w x (s x) ∨ w y a < w y (s y)) :
    score w (r ∘ f) < score w s :=
  TreeChoice.loss w f r s hs x y eq bad
end

section
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
omit [Fintype X] [Fintype Y] [Fintype A] in
theorem emulate (f : X → Y) (g : X → Z) (h : refines f g) (r : Z → A) :
    ∃ s : Y → A, s ∘ f = r ∘ g :=
  TreeChoice.emulate f g h r
end

section
variable {X B K A : Type} [Fintype K]
theorem finite_frontier (P : Set (K → ℕ)) : (minimalCounts P).Finite :=
  TreeChoice.finite_frontier P
end

section
variable {X B K A : Type} [Fintype K]
theorem finite_pool [Finite X] [Finite B] (P : X → B → Set (K → ℕ)) :
    (pool P).Finite :=
  TreeChoice.finite_pool P
end

section
variable {X B K A : Type} [Fintype K]
theorem prune (P : Set (K → ℕ)) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (v : K → ℕ) (hv : v ∈ P) : ∃ p ∈ minimalCounts P, price w p ≤ price w v :=
  TreeChoice.prune P w hw v hv
end

section
variable {X B K A : Type} [Fintype K]
theorem argmin (P : Set (K → ℕ)) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ne : P.Nonempty) :
    ∃ p ∈ minimalCounts P, IsLeast (price w '' P) (price w p) :=
  TreeChoice.argmin P w hw ne
end

section
variable {X B K A : Type} [Fintype K]
theorem same_minimum (V P : Set (K → ℕ)) (sub : minimalCounts P ⊆ V)
    (w u : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hu : ∀ k, 0 ≤ u k)
    (ne : P.Nonempty) (same : orderOn V w u) :
    ∃ p ∈ V, sInf (price w '' P) = price w p ∧ sInf (price u '' P) = price u p :=
  TreeChoice.same_minimum V P sub w u hw hu ne same
end

section
variable {W L : Type}
theorem code_range (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (pos : 0 < δ) (x y : W) (ne : x ≠ y) :
    (base x y : ℝ) + δ/2 ≤ coded base k δ x y ∧
      coded base k δ x y < (base x y : ℝ) + δ :=
  TreeChoice.code_range base k δ pos x y ne
end

section
variable {W L : Type}
theorem code_metric (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (hd : genuine (fun x y => (base x y : ℝ))) (pos : 0 < δ) :
    genuine (coded base k δ) :=
  TreeChoice.code_metric base k δ hd pos
end

section
variable {W L : Type}
theorem decode (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (inj : Function.Injective k) (pos : 0 < δ) (small : δ ≤ 1)
    (x y z w : W) (ne : x ≠ y) (other : z ≠ w)
    (eq : coded base k δ x y = coded base k δ z w) :
    s(x,y) = s(z,w) :=
  TreeChoice.decode base k δ inj pos small x y z w ne other eq
end

section
variable {W L : Type}
theorem maximal (base : W → W → ℕ) (k : Sym2 W → ℕ) (δ : ℝ)
    (hd : genuine (fun x y => (base x y : ℝ))) (inj : Function.Injective k)
    (pos : 0 < δ) (small : δ ≤ 1) (d : W → W → ℝ) (hm : genuine d) :
    refines (distances (L := L) (coded base k δ)) (distances d) :=
  TreeChoice.maximal base k δ hd inj pos small d hm
end

section
variable {X B K A : Type} [Fintype K]
theorem chamber (P : X → B → Set (K → ℕ)) (ne : ∀ x j, (P x j).Nonempty)
    (w u : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hu : ∀ k, 0 ≤ u k)
    (same : orderOn (pool P) w u) : refines (values P w) (values P u) :=
  TreeChoice.chamber P ne w u hw hu same
end

section
variable {X B K A : Type} [Fintype K]
theorem representatives (V : Set (K → ℕ)) (fin : V.Finite) (W : Set (K → ℝ)) :
    ∃ R : Set (K → ℝ), R.Finite ∧ R ⊆ W ∧ ∀ w ∈ W, ∃ u ∈ R, orderOn V w u :=
  TreeChoice.representatives V fin W
end

section
variable {X B K A : Type} [Fintype K]
theorem reduce [Finite X] [Finite B] [Nonempty A]
    (P : X → B → Set (K → ℕ)) (ne : ∀ x j, (P x j).Nonempty)
    (W : Set (K → ℝ)) (nn : ∀ w ∈ W, ∀ k, 0 ≤ w k) :
    ∃ R : Set (K → ℝ), R.Finite ∧ R ⊆ W ∧
      ∀ w ∈ W, ∃ u ∈ R, ∀ r : X → A, feasible (values P w) r ↔ feasible (values P u) r :=
  TreeChoice.reduce P ne W nn
end

section
variable {X B K A : Type} [Fintype K]
theorem best_choice [Finite X] [Finite B] [Fintype A] [Nonempty A]
    (P : X → B → Set (K → ℕ)) (ne : ∀ x j, (P x j).Nonempty)
    (W : Set (K → ℝ)) (nn : ∀ w ∈ W, ∀ k, 0 ≤ w k) (hw : W.Nonempty) :
    ∃ R : Set (K → ℝ), R.Finite ∧ R ⊆ W ∧
      ∀ risk : (X → A) → ℝ, ∃ u ∈ R, ∃ f : (B → ℝ) → A,
      ∀ w ∈ W, ∀ g : (B → ℝ) → A, risk (f ∘ values P u) ≤ risk (g ∘ values P w) :=
  TreeChoice.best_choice P ne W nn hw
end

section
variable {W L A : Type}
theorem pair_test (d u : W → W → ℝ) (hd : genuine d) (i j : L) (ne : i ≠ j)
    (h : refines (distances (L := L) d) (distances u)) (a b c e : W)
    (same : d a b = d c e) : u a b = u c e :=
  TreeChoice.pair_test d u hd i j ne h a b c e same
end

section
variable {W L A : Type}
theorem capacity (base : W → W → ℕ) (k : Sym2 W → ℕ)
    (hd : genuine (fun x y => (base x y : ℝ))) (inj : Function.Injective k)
    (d : W → W → ℝ) (hm : genuine d) (i j : L) (ne : i ≠ j)
    (all : ∀ u, genuine u → refines (distances (L := L) d) (distances u))
    (a b c e : W) (ha : a ≠ b) (hc : c ≠ e) (same : d a b = d c e) :
    s(a,b) = s(c,e) :=
  TreeChoice.capacity base k hd inj d hm i j ne all a b c e ha hc same
end

section
variable {W L A : Type}
theorem universal [Nonempty A] (base : W → W → ℕ) (k : Sym2 W → ℕ)
    (hd : genuine (fun x y => (base x y : ℝ))) (inj : Function.Injective k)
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1)
    (d : W → W → ℝ) (hm : genuine d) (r : (L → L → ℝ) → A) :
    ∃ f, f ∘ distances (coded base k δ) = r ∘ distances d :=
  TreeChoice.universal base k hd inj δ pos small d hm r
end

section
variable {n : ℕ} {L : Type}
theorem binary_metric : genuine (fun x y : Fin n → Bool => (binary x y : ℝ)) :=
  TreeChoice.binary_metric
end

section
variable {n : ℕ} {L : Type}
theorem positional (x y u v : Fin n → Bool) (eq : binary x y = binary u v) :
    ∀ i, bitCost (x i) (y i) = bitCost (u i) (v i) :=
  TreeChoice.positional x y u v eq
end

section
variable {n : ℕ} {L : Type}
theorem complement (x y : L → Fin n → Bool) (a : L)
    (eq : ∀ i j, binary (x i) (x j) = binary (y i) (y j)) :
    ∀ k, (∀ i, y i k = x i k) ∨ (∀ i, y i k = !(x i k)) :=
  TreeChoice.complement x y a eq
end

section
theorem conditional (a b c d t : ℝ) :
    ((1+t)*(1+a)*(1+b)*(1+c)*(1+d)+(1-t)*(1+a)*(1+b)*(1-c)*(1-d)+
      (1-t)*(1-a)*(1-b)*(1+c)*(1+d)+(1+t)*(1-a)*(1-b)*(1-c)*(1-d))/64 =
      cherry a b c d t / 16 :=
  TreeChoice.conditional a b c d t
end

section
theorem trade (k : ℕ) : sites (evens k) = k+4 ∧ sites (odds k) = k+4 ∧
    hamming (evens k) = hamming (odds k) :=
  TreeChoice.trade k
end

section
theorem short_fiber (p q : Profile) (he : hamming p = hamming q)
    (hs : sites p = sites q) (small : sites p ≤ 4) :
    p = q ∨ p = evens 0 ∧ q = odds 0 ∨ p = odds 0 ∧ q = evens 0 :=
  TreeChoice.short_fiber p q he hs small
end

section
theorem even_score (k : ℕ) (a b c d t : ℝ) (i : Fin 3) :
    votes (evens k) a b c d t i =
    votes (evens 0) a b c d t i * model i a b (-c) (-d) t ^ k :=
  TreeChoice.even_score k a b c d t i
end

section
theorem odd_score (k : ℕ) (a b c d t : ℝ) (i : Fin 3) :
    votes (odds k) a b c d t i =
    votes (odds 0) a b c d t i * model i a b (-c) (-d) t ^ k :=
  TreeChoice.odd_score k a b c d t i
end

section
theorem advantage (z : ℝ) (hz : z ∈ Set.Icc (1/2:ℝ) 1) :
    0 < model 1 (1/2) (1/2) (-z) (-z) (1/2) ∧
      model 1 (1/2) (1/2) (-z) (-z) (1/2) < model 0 (1/2) (1/2) (-z) (-z) (1/2) :=
  TreeChoice.advantage z hz
end

section
theorem second (z : ℝ) (k : ℕ) :
    winner z (evens k) 1 = winner z (evens k) 2 ∧
    winner z (odds k) 1 = winner z (odds k) 2 :=
  TreeChoice.second z k
end

section
theorem smooth (k : ℕ) (i : Fin 3) : Continuous (fun z : ℝ => tiedScore k z i) :=
  TreeChoice.smooth k i
end

section
theorem parity (a b c d t : ℝ) (i : Fin 3) :
    votes (odds 0) a b c d t i = votes (evens 0) a b c d t i + parityGap a b c d t :=
  TreeChoice.parity a b c d t i
end

section
theorem four (p q : Profile) (a b c d t : ℝ)
    (he : hamming p = hamming q) (hs : sites p = sites q) (small : sites p ≤ 4)
    (i : Fin 3) :
    leader (votes p a b c d t) i ↔ leader (votes q a b c d t) i :=
  TreeChoice.four p q a b c d t he hs small i
end

section
theorem extra (k : ℕ) (z : ℝ) (i : Fin 3) :
    tiedScore k z i = tiedScore 0 z i * model i (1/2) (1/2) (-z) (-z) (1/2) ^ k :=
  TreeChoice.extra k z i
end

section
theorem crossing (k : ℕ) (pos : 0 < k) :
    ∃ z ∈ Set.Ioo (1/2:ℝ) 1, tiedScore k z 1 = tiedScore k z 0 :=
  TreeChoice.crossing k pos
end

section
theorem shift (k : ℕ) (z : ℝ) (i : Fin 3) :
    winner z (odds k) i = winner z (evens k) i +
      parityGap (1/2) (1/2) z z (1/2) * model i (1/2) (1/2) (-z) (-z) (1/2) ^ k :=
  TreeChoice.shift k z i
end

section
theorem longer (k : ℕ) (pos : 0 < k) :
    ∃ z ∈ Set.Ioo (1/2:ℝ) 1,
      ∀ i, ¬ (leader (winner z (evens k)) i ∧ leader (winner z (odds k)) i) :=
  TreeChoice.longer k pos
end

section
theorem threshold (n : ℕ) :
    n ≤ 4 ↔ ∀ (p q : Profile), sites p = n → sites q = n → hamming p = hamming q →
      ∀ a b c d t : ℝ, (∀ x ∈ [a,b,c,d,t], x ∈ Set.Ioo (0:ℝ) 1) →
        ∃ i, leader (votes p a b c d t) i ∧ leader (votes q a b c d t) i :=
  TreeChoice.threshold n
end

section
theorem specific :
    let f := fun p => votes p (2/8) (4/8) (6/8) (7/8) (6/8)
    (∀ j, j ≠ 2 → f (evens 1) j < f (evens 1) 2) ∧
    (∀ j, j ≠ 0 → f (odds 1) j < f (odds 1) 0) :=
  TreeChoice.specific
end

section
theorem single (n : ℕ) (pos : 0 < n) :
    let p : Profile := ⟨0,0,0,0,n,0,0,0⟩
    let f := votes p (1/2) (1/4) (1/2) (1/2) (1/2)
    let g := votes p (1/2) (1/2) (1/4) (1/2) (1/2)
    ∀ i, ¬ (leader f i ∧ leader g i) :=
  TreeChoice.single n pos
end

section
theorem flip (a b c d t : ℝ) (i : Fin 3) :
    model i (-a) (-b) (-c) (-d) t = model i a b c d t :=
  TreeChoice.flip a b c d t i
end

end TreeChoiceChallenge
