module
public import FragmentLaw.Binary
public section

namespace FragmentLawChallenge
open FragmentLaw Finset Real Filter Topology
open scoped Classical Matrix
theorem climb {S : Type} [Fintype S] [DecidableEq S] (r : S → ℕ) (X : Matrix S S ℝ) (hx : increasing r X)
    (k : ℕ) (i j : S) (nz : (X ^ k) i j ≠ 0) : r i + k ≤ r j := by
  sorry

theorem pathLaw {S : Type} [Fintype S] [DecidableEq S] (r : S → ℕ) (X : Matrix S S ℝ) (hx : increasing r X)
    (N : ℕ) (cap : ∀ i, r i < N) :
    path X N * (1-X) = 1 ∧ (1-X) * path X N = 1 := by
  sorry

theorem expand {S : Type} [Fintype S] [DecidableEq S] (r : S → ℕ) (X : Matrix S S ℝ) (hx : increasing r X)
    (N : ℕ) (cap : ∀ i, r i < N) (A F : Matrix S S ℝ) :
    F = A + F*X ↔ F = A * path X N := by
  sorry

theorem forward {S : Type} [Fintype S] (r : S → ℕ) (u b w : ℝ) (X Y Z : Matrix S S ℝ)
    (hx : increasing r X) (hy : increasing r Y) (hz : increasing r Z) :
    increasing r (kernel u b w X Y Z) := by
  sorry

theorem collapse {S : Type} [Fintype S] [DecidableEq S] (u b w : ℝ) (X Y Z H : Matrix S S ℝ)
    (h : H * (1-u • Y) = 1) :
    (1 - (u • X + b • (Z*H) + w • (X*Y*H))) * (1-u • Y) =
      1 - kernel u b w X Y Z := by
  sorry

theorem factor {S : Type} [Fintype S] [DecidableEq S] (u b w : ℝ) (X Y Z H A F : Matrix S S ℝ)
    (h : H*(1-u • Y) = 1) (g : (1-u • Y)*H = 1) :
    F = A*H + F*(u • X + b • (Z*H) + w • (X*Y*H)) ↔
      F = A + F*kernel u b w X Y Z := by
  sorry

theorem positiveForm {S : Type} [Fintype S] [DecidableEq S] (u b w : ℝ) (X Y Z A F : Matrix S S ℝ) :
    F = A + F*kernel u b w X Y Z ↔
      ∃ G, F = G + u • (F*X) ∧
        G = A + u • (G*Y) + b • (F*Z) + w • (F*X*Y) := by
  sorry

theorem solve {S : Type} [Fintype S] [DecidableEq S] (r : S → ℕ) (N : ℕ) (cap : ∀ i, r i < N)
    (u b w : ℝ) (X Y Z H A F : Matrix S S ℝ)
    (hx : increasing r X) (hy : increasing r Y) (hz : increasing r Z)
    (law : H = path (u • Y) N) :
    F = A*H + F*(u • X + b • (Z*H) + w • (X*Y*H)) ↔
      F = A * path (kernel u b w X Y Z) N := by
  sorry

theorem exchange {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (E : Matrix S S ℝ ≃ₐ[ℝ] Matrix T T ℝ)
    (u b w : ℝ) (X Y Z : Matrix S S ℝ) (A B C : Matrix T T ℝ)
    (left : E X = B) (right : E Y = A) (both : E Z = C)
    (disjoint : B*A = A*B) (N : ℕ) :
    E (path (kernel u b w X Y Z) N) = path (kernel u b w A B C) N := by
  sorry

theorem link (ρ d s : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : 0 ≤ ρ) (hρ : ρ < 1) (h : s+d ≤ 1) :
    let u := ρ*d
    let b := ρ*s*(1-u)
    let w := ρ*(1-s-d)*(1-u)
    0 ≤ u ∧ u < 1 ∧ 0 ≤ b ∧ 0 ≤ w ∧
      2*u+b+(w-u^2) = 1-(1-ρ)*(1-u) := by
  sorry

theorem extend (r : ℝ) (a f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), geom r k * (∏ j ∈ range (k+1), f j) * a k) =
      f 0*((1-r)*a 0 + r*(∑ k ∈ range n, geom r k * (∏ j ∈ range (k+1), f (j+1)) * a (k+1))) := by
  sorry

theorem parityBounds (x : ℝ) (h : 0 ≤ x) : 0 ≤ parity x ∧ parity x < 1/2 := by
  sorry

theorem odd (x y : ℝ) :
    parity (x+y) = parity x * (1-parity y) + (1-parity x)*parity y := by
  sorry

theorem reflect {S : Type} (R : S → S) (invol : Function.Involutive R)
    (π : S → ℝ) (preserve : ∀ x, π (R x) = π x)
    (K : Matrix S S ℝ) (bal : balanced π K) (symm : invariant R K)
    (p : ℝ) : balanced π (flip R p K) ∧ invariant R (flip R p K) := by
  sorry

theorem stochastic {S : Type} [Fintype S] (R : S → S) (invol : Function.Involutive R)
    (K : Matrix S S ℝ) (rows : ∀ i, (∑ j, K i j) = 1)
    (p : ℝ) (i : S) : (∑ j, flip R p K i j) = 1 := by
  sorry

theorem semigroup {S : Type} [Fintype S] (R : S → S) (invol : Function.Involutive R)
    (K L : Matrix S S ℝ) (symm : invariant R L) (x y : ℝ) :
    flip R (parity x) K * flip R (parity y) L = flip R (parity (x+y)) (K*L) := by
  sorry

theorem edgeFlux {A : Type} (π : A → ℝ) (g : A → A → ℝ) (scale : ℝ)
    (h : ∀ x y, g x y = g y x) (R : A → A)
    (symm : ∀ x y, g (R x) (R y) = g x y) (preserve : ∀ x, π (R x) = π x) :
    balanced π (hit π g scale) ∧ invariant R (hit π g scale) := by
  sorry

theorem reverseEnds {A S : Type} (R : A → A) (T : S → S) (π : A → ℝ) (σ : S → ℝ) (a : Function.Involutive R) (b : Function.Involutive T)
    (p : ∀ x, π (R x) = π x) (q : ∀ x, σ (T x) = σ x) :
    Function.Involutive (rev R T) ∧ ∀ x, wt π σ (rev R T x) = wt π σ x := by
  sorry

theorem tileBalance {A S : Type} (R : A → A) (T : S → S) (π : A → ℝ) (σ : S → ℝ) (K : Matrix A A ℝ) (L : Matrix S S ℝ) (a : balanced π K) (b : balanced σ L)
    (c : invariant R K) (d : invariant T L) :
    balanced (wt π σ) (outer K L) ∧ invariant (rev R T) (outer K L) := by
  sorry

theorem tileMass {A S : Type} (K : Matrix A A ℝ) (L : Matrix S S ℝ) [Fintype A] [Fintype S] (a : ∀ x, (∑ y, K x y) = 1)
    (b : ∀ x, (∑ y, L x y) = 1) (x : A × S × A) :
    ∑ y, outer K L x y = 1 := by
  sorry

theorem mixture {S : Type} (σ : S → ℝ) {C : Type} [Fintype C] [Fintype S] (w : C → ℝ)
    (P : C → Matrix S S ℝ) (hw : (∑ c, w c) = 1)
    (mass : ∀ c i, (∑ j, P c i j) = 1) (bal : ∀ c, balanced σ (P c)) :
    (∀ x y, joint w σ P x y = joint w σ P y x) ∧
      ∀ x, (∑ y, joint w σ P x y) = σ x := by
  sorry

theorem segment (ρ r : ℝ) (p : 0 < ρ) (lo : 0 ≤ r) (hi : r < 1)
    (n k : ℕ) (bound : k ≤ n) :
    runWeight ρ r n k = wordMass ρ r n * cuts ρ r ^ k * (1-cuts ρ r)^(n-k) := by
  sorry

theorem weights (ρ r : ℝ) (p : 0 < ρ) (lo : 0 ≤ r) (hi : r < 1) :
    0 < cuts ρ r ∧ cuts ρ r ≤ 1 := by
  sorry

theorem partition {I : Type} [Fintype I] (a : ℝ) :
    (∑ f : I → Bool, ∏ i, coin a (f i)) = 1 := by
  sorry

theorem lengthLaw {I : Type} [Fintype I] (ρ r : ℝ) (p : 0 < ρ) (lo : 0 ≤ r) (hi : r < 1) :
    (∑ f : I → Bool, runWeight ρ r (Fintype.card I) (univ.filter fun i => f i).card) =
      wordMass ρ r (Fintype.card I) := by
  sorry

theorem single {I : Type} [DecidableEq I] (q : I → ℝ) (s : ℝ) (i : I) (D : Finset I) (outside : i ∉ D) (j : I) :
    (∑ x, localWeight q s i D j x) =
      (if j = i then q i*s else 1)*(if j ∈ D then 1-q j else 1) := by
  sorry

theorem flag {I : Type} [DecidableEq I] [Fintype I] (q : I → ℝ) (s : ℝ) (i : I) (D : Finset I) (f : I → Bool × Bool) :
    (if long i D f then bits q s f else 0) = ∏ j, localWeight q s i D j (f j) := by
  sorry

theorem exactCost {I : Type} [DecidableEq I] [Fintype I] (q : I → ℝ) (s : ℝ) (i : I) (D : Finset I) (outside : i ∉ D)
    (a : ℝ) (same : ∀ j ∈ D, q j = a) :
    (∑ f, if long i D f then bits q s f else 0) =
      q i*s*(1-a)^D.card := by
  sorry

theorem total {I : Type} [Fintype I] (q : I → ℝ) (s : ℝ) : (∑ f, bits q s f) = 1 := by
  sorry

theorem truncate {I : Type} [Fintype I] [DecidableEq I] (q : I → ℝ) (s : ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (B : Finset I) (D : I → Finset I) (L : ℕ) (a : ℝ)
    (outside : ∀ i ∈ B, i ∉ D i) (size : ∀ i ∈ B, (D i).card = L)
    (same : ∀ i ∈ B, ∀ j ∈ D i, q j = a)
    (loss : (I → Bool × Bool) → ℝ)
    (prob : ∀ f, loss f ∈ Set.Icc (0:ℝ) 1)
    (support : ∀ f, loss f ≠ 0 → ∃ i ∈ B, long i (D i) f) :
    (∑ f, bits q s f * loss f) ≤ (∑ i ∈ B, q i) * s * (1-a)^L := by
  sorry

theorem spectrum (i j : Fin 4) :
    (rates * modes) i j = modes i j * eig j := by
  sorry

theorem inverse (i j : Fin 4) :
    (∑ k, modes i k * modes j k / norms k) = if i = j then 1 else 0 := by
  sorry

theorem context : rates 0 1 = 2 ∧ rates 2 3 = 5 ∧ rates 0 1 ≠ rates 2 3 := by
  sorry

end FragmentLawChallenge
