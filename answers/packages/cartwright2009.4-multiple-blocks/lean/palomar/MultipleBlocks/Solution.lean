import MultipleBlocks.Challenge


open scoped BigOperators

namespace MultipleBlocksSolution

open MultipleBlocks

theorem survival_pruning {n k : ℕ} (t : Guide n k) (p : Vertex n → ℝ)
    (hp : ∀ v, p v ∈ Set.Icc (0 : ℝ) 1) (v : Vertex n)
    (hv : (childSet t v).Nonempty) (S : Finset (Fin k)) (hS : S ⊆ leafSet t v) :
    profile t p v S =
      ∏ c ∈ childSet t v,
        ((if S ∩ leafSet t c = ∅ then 1 - p c else 0) +
          p c * profile t p c (S ∩ leafSet t c)) := by
  sorry

theorem subdivision_mean (δ «λ» x y : ℝ) (hδ : 0 < δ) («hλ» : 0 < «λ»)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    insertionMean δ «λ» x * survival δ y + insertionMean δ «λ» y =
      insertionMean δ «λ» (x + y) := by
  sorry

theorem telescope_path (δ «λ» : ℝ) (hδ : 0 < δ) («hλ» : 0 < «λ») (times : List ℝ) :
    (∑ i ∈ Finset.range times.length,
      insertionMean δ «λ» ((times[i]?).getD 0) * survival δ (times.drop (i + 1)).sum) =
      insertionMean δ «λ» times.sum := by
  sorry

theorem cross_root_ratio {n k : ℕ} (t : Guide n k) (time : Vertex n → ℝ)
    (ht : ∀ v, v ≠ 0 → 0 < time v) (mode : Mode) (θ : Parameters)
    (hθ : valid θ) (i j : Fin k) (hij : i ≠ j) (hroot : crossRoot t i j)
    (hi : 0 < rootTime t time i) (hj : 0 < rootTime t time j)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let a := odds (survival θ.deletionRate (rootTime t time i))
    let b := odds (survival θ.deletionRate (rootTime t time j))
    let D := pgf θ.deletionMass
    ratio (cyclePair t time mode θ i j) z w - 1 =
      a * b * (D (z * w) - D z * D w) / ((1 + a * D z) * (1 + b * D w)) := by
  sorry

theorem cross_root_identifiability {n k : ℕ} (t : Guide n k) (time : Vertex n → ℝ)
    (ht : ∀ v, v ≠ 0 → 0 < time v) (mode : Mode)
    (g : Mass) (hg : probabilityMass g) (hg' : ∃ j > 0, 0 < g j)
    (θ η : Parameters) (hθ : valid θ) (hη : valid η)
    (hD : ∃ m, minSupport θ.deletionMass m ∧ nonGeometric θ.deletionMass m)
    (hE : ∃ m, minSupport η.deletionMass m ∧ nonGeometric η.deletionMass m)
    (i j : Fin k) (hroot : crossRoot t i j)
    (hi : 0 < rootTime t time i) (hj : 0 < rootTime t time j)
    (hneq : rootTime t time i ≠ rootTime t time j)
    (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      pgf g (cyclePair t time mode θ i j z w) = pgf g (cyclePair t time mode η i j z w)) :
    θ = η := by
  sorry

theorem separated_identifiability {n k : ℕ} (t : Guide n k) (time : Vertex n → ℝ)
    (ht : ∀ v, v ≠ 0 → 0 < time v) (mode : Mode)
    (g : Mass) (hg : probabilityMass g) (hg' : ∃ j > 0, 0 < g j)
    (θ η : Parameters) (hθ : valid θ) (hη : valid η)
    (i : Fin k) (hi : 0 < rootTime t time i)
    (hsep : (∃ d c : ℕ, 1 < d ∧ 0 < c ∧ c < d ∧
      residueSeparate θ d c ∧ residueSeparate η d c) ∨
      (mode = .bernoulli ∧ ∃ J > 0,
        boundSeparate θ J (path t (t.leaf i)).card ∧
        boundSeparate η J (path t (t.leaf i)).card))
    (h : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      pgf g (cyclePgf t time mode θ (onLeaf i z)) =
        pgf g (cyclePgf t time mode η (onLeaf i z))) :
    θ = η := by
  sorry

theorem finite_poisson_phase {σ : Type} {k : ℕ} (b : ℝ) (hb : 0 ≤ b)
    (K : Words σ k → ℝ) (hK : ∀ w, 0 ≤ K w)
    (h0 : K (fun _ => []) ≤ 1) (w : Words σ k) :
    poissonPhase b K w =
      ∑' j : ℕ, Real.exp (-b) * b ^ j / (Nat.factorial j : ℝ) * cyclePower K j w := by
  sorry

theorem phased_likelihood {σ : Type} {k : ℕ} (M : ℕ) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (phase : ℕ → Words σ k → ℝ) (hn : ∀ h < M, ∀ w, 0 ≤ phase h w)
    (hm : ∀ h < M, (∑' w : Words σ k, phase h w) = 1) :
    ∃ A : ℕ → Words σ k → ℝ, phased M q phase A ∧
      ∀ w, geometricWords q (foldPhases phase M) w = (1 - q) * A 0 w := by
  sorry

end MultipleBlocksSolution
