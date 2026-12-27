module
public import Mathlib
@[expose] public section
noncomputable section
namespace WindowEntropy

def phi (z : ℝ) := z*Real.log z-z+1
def gamma (R : ℝ) := phi R/(R-1)^2
def kl {A : Type*} [Fintype A] (p q : A → ℝ) := ∑ a,p a*Real.log (p a/q a)
def energy {A : Type*} [Fintype A] (p q : A → ℝ) := ∑ a,(p a-q a)^2/q a

def walsh {b : Nat} (a j : Finset (Fin b)) : ℝ := (-1)^((a∩j).card)
def coeff {b : Nat} (s : Finset (Fin b) → ℝ) (a : Finset (Fin b)) :=
  (∑ j,walsh a j*s j)/(2^b)

abbrev Space (d : Nat) := EuclideanSpace ℝ (Fin d)

def feasible {n d : Nat} (rows : Fin n → Finset (Space d)) (S : Space d) :=
  ∃ v : Fin n → Space d, (∀ i,v i∈rows i) ∧ S=∑ i,v i

structure Input where
  alphabet : Nat
  n : Nat
  L : Nat
  strings : Fin n → List (Fin alphabet)
  q : Fin alphabet → ℚ
  positiveRows : 0 < n
  positiveWidth : 0 < L
  long : ∀ i,L≤(strings i).length
  qpos : ∀ a,0<q a
  qsum : ∑ a,q a=1

def legal (I : Input) (start : Fin I.n → Nat) := ∀ i,start i+I.L≤(I.strings i).length

def profile (I : Input) (start : Fin I.n → Nat) (j : Fin I.L) (a : Fin I.alphabet) : ℝ :=
  ((Finset.univ.filter (fun i : Fin I.n => (I.strings i)[start i+j.val]?=some a)).card : ℝ)/I.n

def information (I : Input) (start : Fin I.n → Nat) : ℝ :=
  (∑ j,kl (profile I start j) (fun a => (I.q a : ℝ)))/(I.L*Real.log 2)

def windows (I : Input) (i : Fin I.n) : Finset (List (Fin I.alphabet)) :=
  ((List.range ((I.strings i).length-I.L+1)).map
    (fun p => ((I.strings i).drop p).take I.L)).toFinset

def largest (I : Input) := Finset.univ.sup (fun i => (windows I i).card)
def padSize (m : Nat) := 2^(Nat.clog 2 m)
def loss (I : Input) : ℝ := if largest I≤2 then 1 else padSize (largest I)
def R (I : Input) : ℝ := ((Finset.univ.sup (fun a => ((I.q a)⁻¹).toNNRat) : NNRat) : ℝ)

def natCode (n : Nat) : List Bool :=
  if n=0 then [false] else
    let digits := Nat.digits 2 n
    List.replicate digits.length true ++ [false] ++ digits.map (fun d => decide (d=1))
def inputCode (I : Input) := natCode I.alphabet ++ natCode I.n ++ natCode I.L ++
  (List.ofFn I.q).flatMap (fun z => natCode z.num.natAbs ++ natCode z.den) ++
  (List.ofFn I.strings).flatMap (fun s => natCode s.length ++ s.flatMap (fun a => natCode a.val))

def startCode {n : Nat} (start : Fin n → Nat) := (List.ofFn start).flatMap natCode

inductive Symbol where | blank | bit (b : Bool)
structure Machine where
  states : Nat
  transition : Fin (states+1) → Symbol → Option (Fin (states+1) × Symbol × Bool)
structure Config (M : Machine) where
  state : Fin (M.states+1)
  left : List Symbol
  here : Symbol
  right : List Symbol
def bits : List Symbol → List Bool
  | [] | .blank::_ => []
  | .bit b::xs => b::bits xs
def run (M : Machine) : Nat → Config M → Option (List Bool)
  | 0,_ => none
  | k+1,c =>
    match M.transition c.state c.here with
    | none => some (bits (c.here::c.right))
    | some (n,x,true) => run M k ⟨n,x::c.left,c.right.headD .blank,c.right.tail⟩
    | some (n,x,false) => run M k ⟨n,c.left.tail,c.left.headD .blank,x::c.right⟩
def executes (M : Machine) (input output : List Bool) (time : Nat) :=
  let tape := input.map Symbol.bit
  run M time ⟨0,[],tape.headD .blank,tape.tail⟩=some output

/-- A self-delimiting input precedes the random bits on the tape.
Polynomial budgets bound the running time and random bits. -/
def approximation (restrict : Input → Prop) (factor : Input → ℝ) (random : Bool) :=
  ∃ (M : Machine) (C D a b : Nat), ∀ I : Input, restrict I →
    let size := (inputCode I).length+1
    let seeds := if random then D*size^b else 0
    ∃ output : (Fin seeds → Bool) → (Fin I.n → Nat),
      (∀ s, legal I (output s) ∧ executes M (inputCode I ++ List.ofFn s)
        (startCode (output s)) (C*size^a)) ∧
      ∀ best,legal I best → (∑ s, information I (output s))/(2^seeds) ≥ factor I*information I best

section
open Real Set
def H (u : ℝ) := ((1+u)*log (1+u)+(1-u)*log (1-u))/2
def slopeH (u : ℝ) := (log (1+u)-log (1-u))/2
end

section
open Finset
def signal (p t : ℕ) : ℝ := (-1:ℝ)^(t%p)
end

section
open Finset
/-- A projection constraint on every edge. The right side has common degree d. -/
structure Game (n m k d : ℕ) where
  edge : Fin n → Fin m → Bool
  project : Fin n → Fin m → Fin k → Fin k
  positive : 0 < n ∧ 0 < m ∧ 0 < k ∧ 0 < d
  regular : ∀ v, ∑ i, (if edge i v then 1 else 0 : ℝ) = d
abbrev Row (n r : ℕ) := Fin r × Fin n
variable {n m k d r : ℕ}
def vote (G : Game n m k d) (i : Fin n) (a : Fin k) (v : Fin m) (c : Fin k) : ℝ :=
  if G.edge i v ∧ G.project i v a = c then 1 else 0
def satisfied (G : Game n m k d) (f : Fin n → Fin k) (g : Fin m → Fin k) : ℝ :=
  ∑ v, ∑ i, vote G i (f i) v (g v)
def Perfect (G : Game n m k d) :=
  ∃ f : Fin n → Fin k, ∃ g : Fin m → Fin k, ∀ i v, G.edge i v → G.project i v (f i) = g v
def Sparse (G : Game n m k d) (ε : ℝ) :=
  ∀ f g, satisfied G f g ≤ ε * m * d
def common (G : Game n m k d) (i j : Fin n) (a b : Fin k) (v : Fin m) : ℝ :=
  ∑ c, vote G i a v c * vote G j b v c
def coll (G : Game n m k d) (f : Row n r → Fin k) :=
  ∑ i, ∑ j, ∑ v, common G i.2 j.2 (f i) (f j) v
def scale (m d r : ℕ) : ℝ := (m:ℝ) * ((r:ℝ)*d)^2
def freq (G : Game n m k d) (f : Row n r → Fin k) (v : Fin m) (c : Fin k) :=
  ∑ i, vote G i.2 (f i) v c
end

section
open Finset
abbrev Tile (k m : ℕ) := (Fin k × Fin 2) × Fin m
abbrev Key (n m k r : ℕ) := (Fin m × Fin k) ⊕ (Row n r × Tile k m)
variable {n m k r d T : ℕ}
def index : Tile k m ≃ Fin (k*2*m) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
def beginAt (T : ℕ) (x : Tile k m) := (index x).val*T
def Covers (T : ℕ) (x : Tile k m) (z : ℕ) := beginAt T x ≤ z ∧ z < beginAt T x + T
def startAt (m T : ℕ) (a : Fin k) := a.val * (2*(m*T))
def touches (T : ℕ) (s : ℕ) (a : Fin k) (m : ℕ) :=
  ∃ j < m*T, startAt m T a ≤ s+j ∧ s+j < startAt m T a + m*T
def key (G : Game n m k d) (i : Row n r) (x : Tile k m) : Key n m k r :=
  if x.1.2 = 0 ∧ G.edge i.2 x.2 then .inl (x.2,G.project i.2 x.2 x.1.1) else .inr (i,x)
def Admissible (m k T : ℕ) (s : Row n r → ℕ) := ∀ i, s i+m*T ≤ k*2*m*T
end

section
open Finset
open scoped Classical
variable {n m k r d T : ℕ}
def GoodCode {ι : Type} (P : ι → ℕ) (T : ℕ) (δ : ℝ) :=
  0 < T ∧ 0 ≤ δ ∧ (∀ i, 0 < P i) ∧ ∀ i j, i ≠ j →
    (P i).Coprime (P j) ∧ 1/((P i:ℝ)*P j) ≤ δ/2 ∧ (P i:ℝ)*P j ≤ δ/2*T
def patch (T p : ℕ) (x : Tile k m) (u : ℕ) : ℝ :=
  if Covers T x u then signal p (u-beginAt T x) else 0
def overlap (T p q : ℕ) (x y : Tile k m) (s t : ℕ) :=
  ∑ j ∈ range (m*T), patch T p x (s+j)*patch T q y (t+j)
def both (T : ℕ) (x y : Tile k m) (s t : ℕ) :=
  (range (m*T)).filter (fun j => Covers T x (s+j) ∧ Covers T y (t+j))
def lo (T : ℕ) (x y : Tile k m) (s t : ℕ) :=
  max (beginAt T x - s) (beginAt T y - t)
def hi (T : ℕ) (x y : Tile k m) (s t : ℕ) :=
  min (m*T) (min (beginAt T x + T - s) (beginAt T y + T - t))
def letter (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ) (i : Row n r) (u : ℕ) :=
  ∑ x, patch T (P (key G i x)) x u
def dot (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ)
    (i j : Row n r) (s t : ℕ) :=
  ∑ u ∈ range (m*T), letter G P T i (s+u) * letter G P T j (t+u)
end

section
open Finset
variable {n m k r d T : ℕ} {G : Game n m k d} {P : Key n m k r → ℕ} {δ : ℝ}
def charge (G : Game n m k d) (i j : Row n r) (a b : Fin k) (x y : Tile k m) :=
  ∑ v : Fin m, if x=((a,0),v) then
    if y=((b,0),v) then common G i.2 j.2 a b v else 0 else 0
def Reads (m T : ℕ) (s : ℕ) (a : Fin k) :=
  ∀ (v : Fin m) (b : Fin k), (∃ t < m*T, Covers T ((b,0),v) (s+t)) → a=b
end

section
open Finset
variable {n m k d T r : ℕ} {G : Game n m k d} {P : Key n m k r → ℕ} {δ : ℝ}
def totalPower (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ)
    (s : Row n r → ℕ) := ∑ t ∈ range (m*T), (∑ i, letter G P T i (s i+t))^2
end

section
open Finset
variable {n m k d T r : ℕ} {G : Game n m k d} {P : Key n m k r → ℕ} {δ : ℝ}
def numRow : Row n r ≃ Fin (r*n) := finProdFinEquiv
def bitSign (x : ℝ) : Fin 2 := if x = 1 then 0 else 1
def words (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ) (i : Fin (r*n)) :=
  (List.range (k*2*m*T)).map fun u => bitSign (letter G P T (numRow.symm i) u)
abbrev encode (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ) (hr : 0<r) (ht : 0<T) : Input where
  alphabet := 2
  n := r*n
  L := m*T
  strings := words G P T
  q := fun _ => 1/2
  positiveRows := Nat.mul_pos hr G.positive.1
  positiveWidth := Nat.mul_pos G.positive.2.1 ht
  long := by
    intro i
    simp [words]
    exact Nat.mul_le_mul_right T (Nat.le_mul_of_pos_left m
      (Nat.mul_pos G.positive.2.2.1 (Nat.succ_pos 1)))
  qpos := by intro; norm_num
  qsum := by norm_num [Fin.sum_univ_two]
def positions (s : Row n r → ℕ) (i : Fin (r*n)) := s (numRow.symm i)
def colSum (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ) (s : Row n r → ℕ) (u : ℕ) :=
  ∑ i, letter G P T i (s i + u)
def weight (I : Input) := 2*((I.n:ℝ)^2)*(I.L*Real.log 2)
end

section
open Finset
variable {n m k d T r : ℕ} {P : Key n m k r → ℕ} {δ ε : ℝ}
/-- Error allowances for distinct keys and diagonal terms. -/
def Budget (n m k d r : ℕ) (δ ε : ℝ) :=
  ((r:ℝ)*n)^2*(m*δ) ≤ ε*scale m d r ∧
  ((r:ℝ)*n)^2*((k*2*m:ℝ)^2*δ) ≤ ε*scale m d r ∧
  (r:ℝ)*n*m ≤ ε*scale m d r
end

section
open Finset Real
variable {n A : ℕ}
def hist (x : Fin n → Fin A) (a : Fin A) : ℝ :=
  (∑ i, if x i = a then (1:ℝ) else 0)/n
def colKL (I : Input) (s : Fin I.n → ℕ) (j : Fin I.L) :=
  kl (profile I s j) (fun a => (I.q a:ℝ))
def observed (I : Input) (s : Fin I.n → ℕ) (j : Fin I.L) (hs : legal I s)
    (i : Fin I.n) : Fin I.alphabet :=
  (I.strings i)[s i+j.val]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (hs i))
end

section
open Finset Real
def deviation (I : Input) (s : Fin I.n → ℕ) :=
  ∑ j, energy (profile I s j) (fun a => (I.q a:ℝ))
end

section
open Finset
variable {b : Nat}
def toggle (i : Fin b) (j : Finset (Fin b)) := if i ∈ j then j.erase i else insert i j
end

section
def quadraticMachine (restrict : Input → Prop) (factor : Input → ℝ) (random : Bool) :=
  ∃ (M : Machine) (C D a b : Nat), ∀ I : Input, restrict I →
    let size := (inputCode I).length+1
    let seeds := if random then D*size^b else 0
    ∃ output : (Fin seeds → Bool) → (Fin I.n → Nat),
      (∀ s, legal I (output s) ∧ executes M (inputCode I ++ List.ofFn s)
        (startCode (output s)) (C*size^a)) ∧
      ∀ best,legal I best → (∑ s, deviation I (output s))/(2^seeds) ≥ factor I*deviation I best
end

end WindowEntropy

namespace WindowEntropyChallenge
open WindowEntropy

theorem divergence_phi {A : Type*} [Fintype A] (p q : A → ℝ)
    (qp : ∀ a,0<q a) (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) :
    kl p q = ∑ a,q a*phi (p a/q a) := by
  sorry

theorem scalar_bounds (B z : ℝ) (hB : 1<B) (hz : 0≤z) (upper : z≤B) :
    gamma B*(z-1)^2≤phi z ∧ phi z≤(z-1)^2 := by
  sorry

theorem kl_bounds {A : Type*} [Fintype A] (p q : A → ℝ) (B : ℝ)
    (hB : 1<B) (pp : ∀ a,0≤p a) (qp : ∀ a,0<q a)
    (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) (hb : ∀ a,p a/q a≤B) :
    gamma B*energy p q≤kl p q ∧ kl p q≤energy p q := by
  sorry

theorem binary_bounds (u : ℝ) (hu : |u|≤1) :
    u^2/2 ≤ ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ∧
    ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ≤ Real.log 2*u^2 := by
  sorry

theorem walsh_point (b : Nat) (a x : Finset (Fin b)) :
    coeff (fun j => walsh x j) a = if a=x then 1 else 0 := by
  sorry

theorem affine_coefficients (b : Nat) (s : Finset (Fin b) → ℝ)
    (one : s ∅=1) (signs : ∀ j, |s j|=1) :
    (∑ a,coeff s a)=1 ∧ (∑ a,(coeff s a)^2)=1 ∧
    (∑ a,|coeff s a|)^2 ≤ (2:ℝ)^b := by
  sorry

theorem support_bound {d : Nat}
    (u U V : Space d) (D H : ℝ) (hd : 0≤D) (hH : 0≤H)
    (decomp : u=(1+D)•U-D•V) (boundU : |inner ℝ u U|≤H)
    (boundV : |inner ℝ u V|≤H) : ‖u‖^2≤(1+2*D)*H := by
  sorry

theorem projected_energy {d : Nat} (u S : Space d) (K : ℝ) (nonneg : 0≤K)
    (witness : ‖u‖^2≤K*|inner ℝ u S|) : ‖u‖^2≤K^2*‖S‖^2 := by
  sorry

theorem orthogonal_row_mass (P : ℕ) (v : Fin P → ℝ) (unit : ∑ i,(v i)^2=1) :
    (∑ i,|v i|)^2≤P := by
  sorry

theorem directional_decoder {n d : Nat} (rows : Fin n → Finset (Space d))
    (live : ∀ i,(rows i).Nonempty) (lambda : (i : Fin n) → Space d → ℝ) (K : ℝ)
    (hK : 1≤K) (affine : ∀ i,∑ v∈rows i,lambda i v=1)
    (mass : ∀ i,∑ v∈rows i,|lambda i v|≤K)
    (u : Space d) (hu : u=∑ i,∑ v∈rows i,lambda i v • v) :
    ∃ S, feasible rows S ∧ ‖u‖^2≤K^2*‖S‖^2 := by
  sorry

open Finset Real
open scoped Classical
variable {n m k d T r : ℕ} {P : Key n m k r → ℕ} {δ ε : ℝ}

theorem correlation (p q a b n : ℕ) (hp : 0<p) (hq : 0<q) (co : p.Coprime q) :
    |∑ i ∈ range n, signal p (a+i)*signal q (b+i)| ≤ (n:ℝ)/(p*q)+p*q := by sorry

theorem primes_code (ι : Type) [Fintype ι] (δ : ℝ) (h : 0 < δ) :
    ∃ (P : ι → ℕ) (T : ℕ), GoodCode P T δ := by sorry

theorem parameters (G : Game n m k d) (ε : ℝ) (pos : 0<ε) :
    ∃ (r : ℕ) (δ : ℝ), 0<r ∧ 0<δ ∧ Budget n m k d r δ ε := by sorry

theorem power_information (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) (ok : Admissible m k T s) :
    totalPower G P T s ≤ weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) ∧
    weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) ≤
      2*Real.log 2 * totalPower G P T s := by sorry

theorem entropy_gap (G : Game n m k d) (hr : 0<r) (good : GoodCode P T δ)
    (b : Budget n m k d r δ ε) :
    let I := encode G P T hr good.1
    (Perfect G → ∃ u, legal I u ∧ (1-ε)*T*scale m d r ≤ weight I * information I u) ∧
    (Sparse G ε → ∀ u, legal I u → weight I * information I u ≤ 6*ε*T*scale m d r) := by sorry

theorem binary_reduction (G : Game n m k d) (ε : ℝ) (pos : 0<ε) :
    ∃ (I : Input) (Z : ℝ), I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ 0<Z ∧
      (Perfect G → ∃ u, legal I u ∧ (1-ε)*Z ≤ weight I * information I u) ∧
      (Sparse G ε → ∀ u, legal I u → weight I * information I u ≤ 6*ε*Z) := by sorry

theorem threshold_no (G : Game n m k d) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (h : Sparse G ε) (s : Row n r → ℕ) :
    totalPower G P T s ≤ 3*ε*T*scale m d r := by sorry

theorem threshold_yes {Ω : Type} [Fintype Ω] (G : Game n m k d)
    (hr : 0<r) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (ρ : ℝ) (pos : 0 < ρ) (small : ρ ≤ 1) (eps : ε ≤ ρ/48)
    (out : Ω → Row n r → ℕ) (legalOut : ∀ w, Admissible m k T (out w))
    (perfect : Perfect G)
    (quality : let I := encode G P T hr good.1
               ∀ u, legal I u → ρ * Fintype.card Ω * information I u ≤
                 ∑ w, information I (positions (out w))) :
    (ρ/16)*Fintype.card Ω ≤
      ((univ.filter (fun w => 3*ε*T*scale m d r < totalPower G P T (out w))).card:ℝ) := by sorry

theorem information_energy (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (B : ℝ) (hb : 1<B) (big : ∀ a, 1/(I.q a:ℝ) ≤ B) :
    gamma B * deviation I s ≤ I.L*log 2*information I s ∧
      I.L*log 2*information I s ≤ deviation I s := by sorry

theorem binary_energy (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (two : I.alphabet=2) (uniform : ∀ a,I.q a=1/2) :
    1/2 * deviation I s ≤ I.L*log 2*information I s ∧
      I.L*log 2*information I s ≤ log 2 * deviation I s := by sorry

theorem expected_transfer {Ω : Type} [Fintype Ω] (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (out : Ω → Fin I.n → ℕ) (ok : ∀ w, legal I (out w))
    (a b c : ℝ) (pa : 0≤a) (pb : 0<b) (pc : 0≤c)
    (comparison : ∀ u, legal I u →
      a * deviation I u ≤ I.L*log 2*information I u ∧
      I.L*log 2*information I u ≤ b * deviation I u)
    (quality : c * Fintype.card Ω * deviation I s ≤ ∑ w, deviation I (out w)) :
    c*a/b * Fintype.card Ω * information I s ≤ ∑ w, information I (out w) := by sorry

theorem machine_transfer (restrict : Input → Prop) (a b c : Input → ℝ) (random : Bool)
    (bounds : ∀ I, restrict I → 0 ≤ a I ∧ 0 < b I ∧ 0 ≤ c I)
    (comparison : ∀ I, restrict I → ∀ u, legal I u →
      a I * deviation I u ≤ I.L*Real.log 2*information I u ∧
      I.L*Real.log 2*information I u ≤ b I * deviation I u)
    (algorithm : quadraticMachine restrict c random) :
    approximation restrict (fun I => c I*a I/b I) random := by sorry

theorem column_order (x y : Fin n → Fin A) (hn : 0<n) (q : Fin A → ℝ) (qp : ∀ a,0<q a)
    (pick : ∀ i, hist x (x i)/q (x i) ≤ hist x (y i)/q (y i)) :
    kl (hist x) q ≤ kl (hist y) q := by sorry

theorem column_ratio (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (u : Fin I.L → Fin I.n → ℕ) (hu : ∀ j, legal I (u j))
    (pick : ∀ j i, let f := fun a => profile I s j a / (I.q a:ℝ);
                    f (observed I s j hs i) ≤ f (observed I (u j) j (hu j) i)) :
    ∃ j, 1/(I.L:ℝ)*information I s ≤ information I (u j) := by sorry

end WindowEntropyChallenge
