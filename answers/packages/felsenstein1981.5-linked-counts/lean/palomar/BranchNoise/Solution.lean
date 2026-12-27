module
public import BranchNoise.Counts
public section

namespace BranchNoiseChallenge
open BranchNoise Finset Filter Real Topology
open scoped Classical
theorem firstStep (x u v w : ℝ) (hx : 0 ≤ x) :
    moments x u v w ↔ u-1 = 4/D x ∧ v-1 = 6/D x ∧ w-1 = equilibrium x :=
  BranchNoise.firstStep x u v w hx

theorem decreasingRoot : StrictAntiOn equilibrium (Set.Ici 0) :=
  BranchNoise.decreasingRoot

theorem rootValues : equilibrium 0 = 1 ∧ equilibrium 2 = 5/12 ∧
    ∀ x : ℝ, 0 ≤ x → (equilibrium x = 1/2 ↔ x = (√193-11)/2) :=
  BranchNoise.rootValues

theorem ancestral (x a u v w : ℝ) (hx : 0 ≤ x) (sys : moments x u v w) :
    (1-a)^2*u + 2*a*(1-a)*v + a^2*w - 1 = mix x a :=
  BranchNoise.ancestral x a u v w hx sys

theorem path (x : ℝ) (hx : 0 ≤ x) (t : ℝ) :
    daughter x 0 = 1 ∧ HasDerivAt (daughter x) (1-(1+x/2)*daughter x t) t :=
  BranchNoise.path x hx t

theorem elapsed (x : ℝ) (hx : 0 < x) :
    StrictAnti (fun t => mix x (daughter x t)) :=
  BranchNoise.elapsed x hx

theorem isolated (x : ℝ) (hx : 0 ≤ x) :
    mix x (daughter x 0) = equilibrium x ∧
    Tendsto (fun t => mix x (daughter x t)) atTop (𝓝 (mix x (2/(2+x)))) :=
  BranchNoise.isolated x hx

theorem values (t : ℝ) :
    mix 0 (daughter 0 t) = 1 ∧ mix 2 (daughter 2 0) = 5/12 ∧
    Tendsto (fun s => mix 2 (daughter 2 s)) atTop (𝓝 (3/16)) :=
  BranchNoise.values t

theorem poisson (r μ V C X Y Z : ℝ)
    (a : X = r*μ) (b : Y = r*μ+r^2*(V+μ^2)) (c : Z = r^2*(C+μ^2)) :
    Y-X^2 = r*μ+r^2*V ∧ Z-X^2 = r^2*C ∧ (Y+Y-2*Z)/2 = r*μ+r^2*(V-C) :=
  BranchNoise.poisson r μ V C X Y Z a b c

theorem scatter {I : Type} [Fintype I] (v : I → ℝ) (m : ℝ)
    (hm : ∑ i, v i = Fintype.card I * m) :
    (∑ i, ∑ j, (v i-v j)^2) = 2*(Fintype.card I:ℝ)*∑ i, (v i-m)^2 :=
  BranchNoise.scatter v m hm

theorem polar (a b p q : ℝ) (symm : p=q) :
    ((a+b+p+q)-(a+b-p-q))/4 = p :=
  BranchNoise.polar a b p q symm

theorem shortPoint (x d t : ℝ) (hx : 0 ≤ x) (ht : t ≤ d) :
    exp (-x*d) * (exp (-t) * (spanMean d t)^2) ≤
      exp (-(1+x)*t) * (spanMean d t)^2 :=
  BranchNoise.shortPoint x d t hx ht

theorem quadrature (x d V C : ℝ) (hx : 0 ≤ x)
    (t w : ℕ → ℕ → ℝ) (ht : ∀ m i, i < m → t m i ≤ d)
    (hw : ∀ m i, i < m → 0 ≤ w m i)
    (var : Tendsto (fun m => ∑ i ∈ range m,
      w m i * (exp (-(t m i)) * (spanMean d (t m i))^2)) atTop (𝓝 V))
    (A : ℝ) (joint : Tendsto (fun m => ∑ i ∈ range m,
      w m i * (exp (-(1+x)*t m i) * (spanMean d (t m i))^2)) atTop (𝓝 A))
    (low : A ≤ C) : exp (-x*d)*V ≤ C :=
  BranchNoise.quadrature x d V C hx t w ht hw var A joint low

theorem necessary (x d θ V C : ℝ) (hd : 0 < d) (hv : 0 < V)
    (lower : exp (-x*d)*V ≤ C) (crossed : C ≤ θ*V) :
    -log θ/d ≤ x :=
  BranchNoise.necessary x d θ V C hd hv lower crossed

theorem split {A : Type} [Fintype A] (p : A → ℝ) (s x : ℝ) (n : ℕ) (f g : List A → ℝ) :
    orient ((1+exp (-s*x))/2) (pair p s x n f f) (pair p s x n g g)
      (pair p s x n f g) (pair p s x n g f) =
    (pair p s x n (fun l => f l + 1*g l) (fun l => f l + 1*g l) +
    exp (-s*x) * pair p s x n (fun l => f l + (-1)*g l) (fun l => f l + (-1)*g l))/4 :=
  BranchNoise.split p s x n f g

theorem spectrum {A : Type} [Fintype A] (p : A → ℝ) (s : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : 0 ≤ s) (n : ℕ) (f : List A → ℝ) :
    Spectrum (fun y => pair p s y n f f) :=
  BranchNoise.spectrum p s hp hs n f

theorem difference {f : ℝ → ℝ} (hf : Spectrum f) {h : ℝ} (hh : 0 ≤ h) :
    Spectrum (diff h f) :=
  BranchNoise.difference hf hh

theorem shape {f : ℝ → ℝ} (hf : Spectrum f) : Shape f :=
  BranchNoise.shape hf

theorem limitShape (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ n, Shape (g n))
    (lim : ∀ x, 0 ≤ x → Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    Shape f :=
  BranchNoise.limitShape f g hg lim

theorem decrease (f : ℝ → ℝ) (hf : Shape f) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    f y ≤ f x :=
  BranchNoise.decrease f hf x y hx hxy

theorem grid (A : ℕ → Type) [∀ m, Fintype (A m)] (p : ∀ m, A m → ℝ)
    (s : ℕ → ℝ) (d : ℕ → ℕ) (F : ∀ m, List (A m) → ℝ)
    (hp : ∀ m i, 0 ≤ p m i) (hs : ∀ m, 0 ≤ s m) (f : ℝ → ℝ)
    (law : ∀ x, 0 ≤ x → ∃ K : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ v : ℕ → ℝ, v 0 = f x ∧ v m = pair (p m) (s m) x (d m) (F m) (F m) ∧
      ∀ j, j < m → |v (j+1) - v j| ≤ K / (m:ℝ)^2) :
    Shape f :=
  BranchNoise.grid A p s d F hp hs f law

theorem productDrift {I : Type} [Fintype I] (q a b : I → ℝ) (u v : ℝ) :
    (∑ i, q i*(a i*b i-u*v)) - v*(∑ i, q i*(a i-u)) - u*(∑ i, q i*(b i-v)) =
      ∑ i, q i*(a i-u)*(b i-v) :=
  BranchNoise.productDrift q a b u v

theorem occupation (n k H B x I C : ℝ) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (pos : 0 < x) (balance : x/2 * I ≤ n+n^2*k*H)
    (joint : |C| ≤ (2*B)^2*k*n/2 * I) :
    |C| ≤ 4*B^2*k*n*(n+n^2*k*H)/x :=
  BranchNoise.occupation n k H B x I C hn hk pos balance joint

theorem decay (f : ℝ → ℝ) (K : ℝ) (bound : ∀ x, 0 < x → |f x| ≤ K/x) :
    Tendsto f atTop (𝓝 0) :=
  BranchNoise.decay f K bound

theorem positive (f : ℝ → ℝ) (hf : Shape f) (h0 : 0 < f 0)
    (c : ContinuousOn f (Set.Ici 0)) (x : ℝ) (hx : 0 ≤ x) : 0 < f x :=
  BranchNoise.positive f hf h0 c x hx

theorem strict (f : ℝ → ℝ) (hf : Shape f) (h0 : 0 < f 0)
    (c : ContinuousOn f (Set.Ici 0)) (endpt : Tendsto f atTop (𝓝 0)) :
    StrictAntiOn f (Set.Ici 0) :=
  BranchNoise.strict f hf h0 c endpt

theorem crossover (f : ℝ → ℝ) (hf : Shape f) (h0 : 0 < f 0)
    (c : ContinuousOn f (Set.Ici 0)) (endpt : Tendsto f atTop (𝓝 0))
    (θ : ℝ) (lo : 0 < θ) (hi : θ < 1) :
    ∃! x : ℝ, 0 < x ∧ f x = θ*f 0 :=
  BranchNoise.crossover f hf h0 c endpt θ lo hi

theorem degenerate (f : ℝ → ℝ) (hf : Shape f) (h : f 0 = 0)
    (x : ℝ) (hx : 0 ≤ x) : f x = 0 :=
  BranchNoise.degenerate f hf h x hx

end BranchNoiseChallenge
