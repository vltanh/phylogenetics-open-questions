import Mathlib

/-! Independent Palomar challenge. It imports no local proof module.
The theorem placeholders specify the obligations discharged by the Solution. -/
noncomputable section
open scoped BigOperators Topology Matrix Pointwise
open Filter

namespace IntegerPAM
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
-- BEGIN INDEPENDENT DEFINITIONS
abbrev ExpPoly := MonoidAlgebra ℝ ℝ

def powerHom (n : ℕ) : ℝ →* ℝ where
  toFun b := b ^ n
  map_one' := one_pow n
  map_mul' x y := mul_pow x y n

def evalHom (n : ℕ) : ExpPoly →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ ℝ ℝ (powerHom n)

abbrev eval (f : ExpPoly) (n : ℕ) : ℝ := evalHom n f

def PositiveBases (f : ExpPoly) : Prop := ∀ b : ℝ, b ≤ 0 → f.coeff b = 0

def NonnegativeBases (f : ExpPoly) : Prop := ∀ b : ℝ, b < 0 → f.coeff b = 0

def subsequence (step offset : ℕ) (f : ExpPoly) : ExpPoly :=
  ∑ b ∈ f.coeff.support,
    MonoidAlgebra.single (b ^ step) (f.coeff b * b ^ offset)

def productPoly.{u} {ι : Type u} (gap : ℝ) (factors : List ι) (table : ι → ExpPoly) : ExpPoly :=
  MonoidAlgebra.single 1 gap * (factors.map table).prod

 def Optimal.{u} {A : Type u} (likelihood : A → ExpPoly) (n : ℕ) (a : A) : Prop :=
  ∀ b : A, eval (likelihood b) n ≤ eval (likelihood a) n

structure SpectralCertificate.{u} (ι : Type u) [Fintype ι] [DecidableEq ι] where
  P : Matrix ι ι ℝ
  U : Matrix ι ι ℝ
  V : Matrix ι ι ℝ
  eigen : ι → ℝ
  stationary : ι → ℝ
  stationary_pos : ∀ i, 0 < stationary i
  positive : ∀ (i j : ι), (0 : ℝ) < P i j
  UV : U * V = 1
  VU : V * U = 1
  reconstruct : P = U * Matrix.diagonal eigen * V

 def spectralTable.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c : SpectralCertificate ι) (i j : ι) : ExpPoly :=
  ∑ r : ι, MonoidAlgebra.single (c.eigen r)
    (c.U i r * c.V r j / c.stationary j)

 def lowerMass (f : ExpPoly) (root : ℝ) : ℝ :=
  ∑ b ∈ f.coeff.support.erase root, |f.coeff b|

structure TailCertificate (f : ExpPoly) where
  root : ℝ
  ratio : ℝ
  start : ℕ
  root_mem : root ∈ f.coeff.support
  positive : PositiveBases f
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1
  lower_bound : ∀ b ∈ f.coeff.support.erase root, b ≤ ratio * root
  small : lowerMass f root * ratio ^ start < |f.coeff root|

structure PolynomialDAG.{u} (V : Type u) where
  edge : V → V → ExpPoly → Prop
  terminal : V → Prop
  rank : V → ℕ
  descends : ∀ {v u w}, edge v u w → rank u < rank v

inductive Path.{u} {V : Type u} (G : PolynomialDAG V) : V → Type u
  | nil (v : V) (h : G.terminal v) : Path G v
  | cons {v u : V} (w : ExpPoly) (h : G.edge v u w) (p : Path G u) : Path G v

 def pathPoly.{u} {V : Type u} {G : PolynomialDAG V} {v : V} : Path G v → ExpPoly
  | .nil _ _ => 1
  | .cons w _ p => w * pathPoly p

 def TightPath.{u} {V : Type u} {G : PolynomialDAG V} (F : V → ExpPoly) {v : V} :
    Path G v → Prop
  | .nil _ _ => True
  | @Path.cons _ _ v u w _ p => w * F u = F v ∧ TightPath F p

 def ScalarTightPath.{u} {V : Type u} {G : PolynomialDAG V} (F : V → ExpPoly)
    (n : ℕ) {v : V} : Path G v → Prop
  | .nil _ _ => True
  | @Path.cons _ _ v u w _ p =>
      eval w n * eval (F u) n = eval (F v) n ∧ ScalarTightPath F n p

 def MarginCertified (f : ExpPoly) (N : ℕ) : Prop :=
  f = 0 ∨ ∃ c : TailCertificate f, c.start ≤ N ∧ 0 < f.coeff c.root

def witnessP : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 3/4; 3/4, 1/4]

def witnessCertificate : SpectralCertificate (Fin 2) where
  P := witnessP
  U := !![1, 1; 1, -1]
  V := !![1/2, 1/2; 1/2, -1/2]
  eigen := ![1, -1/2]
  stationary := ![1/2, 1/2]
  stationary_pos := by intro i; fin_cases i <;> norm_num
  positive := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [witnessP]
  UV := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  VU := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  reconstruct := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [witnessP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

inductive FiveAlignment
  | left | right | gapsFirst | gapsMiddle | gapsLast
  deriving DecidableEq, Fintype

def witnessLikelihood : FiveAlignment → ExpPoly
  | .left => productPoly (1/2) [(0, 0)]
      (fun ij : Fin 2 × Fin 2 => spectralTable witnessCertificate ij.1 ij.2)
  | .right => productPoly (1/2) [(0, 1)]
      (fun ij : Fin 2 × Fin 2 => spectralTable witnessCertificate ij.1 ij.2)
  | .gapsFirst | .gapsMiddle | .gapsLast =>
      productPoly (1/8) ([] : List (Fin 2 × Fin 2))
        (fun ij => spectralTable witnessCertificate ij.1 ij.2)

inductive Column
  | H | V | D
  deriving DecidableEq

 def consumed : List Column → ℕ × ℕ
  | [] => (0, 0)
  | .H :: rest => ((consumed rest).1 + 1, (consumed rest).2)
  | .V :: rest => ((consumed rest).1, (consumed rest).2 + 1)
  | .D :: rest => ((consumed rest).1 + 1, (consumed rest).2 + 1)

 def alignmentWord : FiveAlignment → List Column
  | .left => [.D, .V]
  | .right => [.V, .D]
  | .gapsFirst => [.H, .V, .V]
  | .gapsMiddle => [.V, .H, .V]
  | .gapsLast => [.V, .V, .H]

 def literalWeight (n cursor : ℕ) : List Column → ℝ
  | [] => 1
  | .H :: rest => (1/2) * literalWeight n cursor rest
  | .V :: rest => (1/2) * literalWeight n (cursor + 1) rest
  | .D :: rest => eval (spectralTable witnessCertificate 0
      (if cursor = 0 then 0 else 1)) n * literalWeight n (cursor + 1) rest
-- END INDEPENDENT DEFINITIONS
end IntegerPAM

namespace IntegerPAMChallenge
open IntegerPAM
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eval_subsequence (step offset n : ℕ) (f : ExpPoly) :
    eval (subsequence step offset f) n = eval f (step * n + offset) := by
  sorry

theorem eval_product {ι : Type*} (gap : ℝ) (factors : List ι)
    (table : ι → ExpPoly) (n : ℕ) :
    eval (productPoly gap factors table) n =
      gap * (factors.map (fun i => eval (table i) n)).prod := by
  sorry

theorem spectral_power (c : SpectralCertificate ι) (n : ℕ) :
    c.P ^ n = c.U * Matrix.diagonal (fun i => c.eigen i ^ n) * c.V := by
  sorry

theorem table_eval (c : SpectralCertificate ι) (i j : ι) (n : ℕ) :
    eval (spectralTable c i j) n = (c.P ^ n) i j / c.stationary j := by
  sorry

theorem likelihood_positive [Nonempty ι] (c : SpectralCertificate ι)
    (gap : ℝ) (hgap : 0 < gap) (factors : List (ι × ι)) (n : ℕ) :
    0 < eval (productPoly gap factors (fun ij => spectralTable c ij.1 ij.2)) (n + 1) := by
  sorry

theorem likelihood_nonnegative (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (gap : ℝ) (factors : List (ι × ι)) :
    NonnegativeBases (productPoly gap factors (fun ij => spectralTable c ij.1 ij.2)) := by
  sorry

theorem tail_error (f : ExpPoly) (c : TailCertificate f) (n : ℕ) :
    |eval f n - f.coeff c.root * c.root ^ n| ≤
      lowerMass f c.root * c.ratio ^ n * c.root ^ n := by
  sorry

theorem tail_exists (f : ExpPoly) (hpositive : PositiveBases f) (hf : f ≠ 0) :
    Nonempty (TailCertificate f) := by
  sorry

theorem tail_sign (f : ExpPoly) (c : TailCertificate f)
    (n : ℕ) (hn : c.start ≤ n) :
    (0 < eval f n ↔ 0 < f.coeff c.root) ∧
    (eval f n < 0 ↔ f.coeff c.root < 0) := by
  sorry

theorem optimizer_parity {A : Type*} [Finite A] (L : A → ExpPoly) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      (Optimal L (2 * n + 1) a ↔ Optimal L (2 * N + 1) a) ∧
      (Optimal L (2 * n + 2) a ↔ Optimal L (2 * N + 2) a) := by
  sorry

theorem optimizer_constant {A : Type*} [Finite A] (L : A → ExpPoly)
    (hL : ∀ a, NonnegativeBases (L a)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      Optimal L (n + 1) a ↔ Optimal L (N + 1) a := by
  sorry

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
  sorry

theorem pam_optimizer_constant {ι A : Type*} [Fintype ι] [DecidableEq ι] [Finite A]
    (c : SpectralCertificate ι) (he : ∀ i, 0 ≤ c.eigen i)
    (gap : A → ℝ) (factors : A → List (ι × ι)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (n+1) a ↔
      Optimal (fun b => productPoly (gap b) (factors b)
          (fun ij => spectralTable c ij.1 ij.2)) (N+1) a := by
  sorry

theorem bellman_attainment {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly)
    (ht : ∀ v, G.terminal v → F v = 1)
    (next : ∀ v, ¬G.terminal v → ∃ u w, G.edge v u w ∧ w * F u = F v)
    (v : V) : ∃ p : Path G v, pathPoly p = F v := by
  sorry

theorem tail_bellman {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly) (N : ℕ)
    (ht : ∀ v, G.terminal v → F v = 1)
    (next : ∀ v, ¬G.terminal v → ∃ u w, G.edge v u w ∧ w * F u = F v)
    (hw : ∀ n, N ≤ n → ∀ v u w, G.edge v u w → 0 < eval w n)
    (hm : ∀ v u w, G.edge v u w → MarginCertified (F v - w * F u) N)
    (n : ℕ) (hn : N ≤ n) (v : V) :
    (∃ p : Path G v, eval (pathPoly p) n = eval (F v) n) ∧
    (∀ p : Path G v, eval (pathPoly p) n ≤ eval (F v) n) ∧
    (∀ p : Path G v, eval (pathPoly p) n = eval (F v) n ↔ TightPath F p) := by
  sorry

theorem witness_stochastic : ∀ i : Fin 2, ∑ j : Fin 2, witnessP i j = 1 := by
  sorry

theorem witness_reversible : ∀ i j : Fin 2,
    witnessCertificate.stationary i * witnessP i j =
      witnessCertificate.stationary j * witnessP j i := by
  sorry

theorem words_exact (l : List Column) :
    consumed l = (1, 2) ↔ ∃ a : FiveAlignment, alignmentWord a = l := by
  sorry

theorem literal_likelihood (a : FiveAlignment) (n : ℕ) :
    literalWeight n 0 (alignmentWord a) = eval (witnessLikelihood a) n := by
  sorry

theorem alternating_winners (m : ℕ) (a : FiveAlignment) :
    (Optimal witnessLikelihood (2*m+1) a ↔ a = .right) ∧
    (Optimal witnessLikelihood (2*m+2) a ↔ a = .left) := by
  sorry

end IntegerPAMChallenge
