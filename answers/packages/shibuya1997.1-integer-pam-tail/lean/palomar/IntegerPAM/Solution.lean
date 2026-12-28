import IntegerPAM.Main

noncomputable section
open scoped BigOperators
namespace IntegerPAMChallenge
open IntegerPAM
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eval_subsequence (step offset n : ℕ) (f : ExpPoly) :
    eval (subsequence step offset f) n = eval f (step * n + offset) := by
  exact IntegerPAM.eval_subsequence step offset n f

theorem eval_product {ι : Type*} (gap : ℝ) (factors : List ι)
    (table : ι → ExpPoly) (n : ℕ) :
    eval (productPoly gap factors table) n =
      gap * (factors.map (fun i => eval (table i) n)).prod := by
  exact IntegerPAM.eval_product gap factors table n

theorem spectral_power (c : SpectralCertificate ι) (n : ℕ) :
    c.P ^ n = c.U * Matrix.diagonal (fun i => c.eigen i ^ n) * c.V := by
  exact IntegerPAM.spectral_power c n

theorem table_eval (c : SpectralCertificate ι) (i j : ι) (n : ℕ) :
    eval (spectralTable c i j) n = (c.P ^ n) i j / c.stationary j := by
  exact IntegerPAM.table_eval c i j n

theorem likelihood_positive [Nonempty ι] (c : SpectralCertificate ι)
    (gap : ℝ) (hgap : 0 < gap) (factors : List (ι × ι)) (n : ℕ) :
    0 < eval (productPoly gap factors (fun ij => spectralTable c ij.1 ij.2)) (n + 1) := by
  exact IntegerPAM.likelihood_positive c gap hgap factors n

theorem likelihood_nonnegative (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (gap : ℝ) (factors : List (ι × ι)) :
    NonnegativeBases (productPoly gap factors (fun ij => spectralTable c ij.1 ij.2)) := by
  exact IntegerPAM.likelihood_nonnegative c he gap factors

theorem tail_error (f : ExpPoly) (c : TailCertificate f) (n : ℕ) :
    |eval f n - f.coeff c.root * c.root ^ n| ≤
      lowerMass f c.root * c.ratio ^ n * c.root ^ n := by
  exact IntegerPAM.tail_error f c n

theorem tail_exists (f : ExpPoly) (hpositive : PositiveBases f) (hf : f ≠ 0) :
    Nonempty (TailCertificate f) := by
  exact IntegerPAM.tail_exists f hpositive hf

theorem tail_sign (f : ExpPoly) (c : TailCertificate f)
    (n : ℕ) (hn : c.start ≤ n) :
    (0 < eval f n ↔ 0 < f.coeff c.root) ∧
    (eval f n < 0 ↔ f.coeff c.root < 0) := by
  exact IntegerPAM.tail_sign f c n hn

theorem optimizer_parity {A : Type*} [Finite A] (L : A → ExpPoly) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      (Optimal L (2 * n + 1) a ↔ Optimal L (2 * N + 1) a) ∧
      (Optimal L (2 * n + 2) a ↔ Optimal L (2 * N + 2) a) := by
  exact IntegerPAM.optimizer_parity L

theorem optimizer_constant {A : Type*} [Finite A] (L : A → ExpPoly)
    (hL : ∀ a, NonnegativeBases (L a)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      Optimal L (n + 1) a ↔ Optimal L (N + 1) a := by
  exact IntegerPAM.optimizer_constant L hL

theorem pam_optimizer_parity {ι A : Type*} [Fintype ι] [DecidableEq ι] [Finite A]
    (c : SpectralCertificate ι) (gap : A → ℝ) (factors : A → List (ι × ι)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      (Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*n+1) a ↔
       Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*N+1) a) ∧
      (Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*n+2) a ↔
       Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (2*N+2) a) := by
  exact IntegerPAM.pam_optimizer_parity c gap factors

theorem pam_optimizer_constant {ι A : Type*} [Fintype ι] [DecidableEq ι] [Finite A]
    (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (gap : A → ℝ) (factors : A → List (ι × ι)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (n+1) a ↔
      Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (N+1) a := by
  exact IntegerPAM.pam_optimizer_constant c he gap factors

theorem bellman_attainment {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly)
    (ht : ∀ v, G.terminal v → F v = 1)
    (next : ∀ v, ¬G.terminal v → ∃ u w, G.edge v u w ∧ w * F u = F v)
    (v : V) : ∃ p : Path G v, pathPoly p = F v := by
  exact IntegerPAM.bellman_attainment G F ht next v

theorem tail_bellman {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly) (N : ℕ)
    (ht : ∀ v, G.terminal v → F v = 1)
    (next : ∀ v, ¬G.terminal v → ∃ u w, G.edge v u w ∧ w * F u = F v)
    (hw : ∀ n, N ≤ n → ∀ v u w, G.edge v u w → 0 < eval w n)
    (hm : ∀ v u w, G.edge v u w → MarginCertified (F v - w * F u) N)
    (n : ℕ) (hn : N ≤ n) (v : V) :
    (∃ p : Path G v, eval (pathPoly p) n = eval (F v) n) ∧
    (∀ p : Path G v, eval (pathPoly p) n ≤ eval (F v) n) ∧
    (∀ p : Path G v, eval (pathPoly p) n = eval (F v) n ↔ TightPath F p) := by
  exact IntegerPAM.tail_bellman G F N ht next hw hm n hn v

theorem witness_stochastic : ∀ i : Fin 2, ∑ j : Fin 2, witnessP i j = 1 := by
  exact IntegerPAM.witness_stochastic

theorem witness_reversible : ∀ i j : Fin 2,
    witnessCertificate.stationary i * witnessP i j =
      witnessCertificate.stationary j * witnessP j i := by
  exact IntegerPAM.witness_reversible

theorem words_exact (l : List Column) :
    consumed l = (1, 2) ↔ ∃ a : FiveAlignment, alignmentWord a = l := by
  exact IntegerPAM.words_exact l

theorem literal_likelihood (a : FiveAlignment) (n : ℕ) :
    literalWeight n 0 (alignmentWord a) = eval (witnessLikelihood a) n := by
  exact IntegerPAM.literal_likelihood a n

theorem alternating_winners (m : ℕ) (a : FiveAlignment) :
    (Optimal witnessLikelihood (2*m+1) a ↔ a = .right) ∧
    (Optimal witnessLikelihood (2*m+2) a ↔ a = .left) := by
  exact IntegerPAM.alternating_winners m a

end IntegerPAMChallenge
