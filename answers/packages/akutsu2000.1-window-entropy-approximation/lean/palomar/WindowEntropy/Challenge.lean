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

/-- Fixed polynomial random-bit and time budgets; the self-delimiting input
is followed by the random bits. D=0 supplies one possible random tape. -/
def approximation (restrict : Input → Prop) (factor : Input → ℝ) (random : Bool) :=
  ∃ (M : Machine) (C D a b : Nat), ∀ I : Input, restrict I →
    let size := (inputCode I).length+1
    let seeds := if random then D*size^b else 0
    ∃ output : (Fin seeds → Bool) → (Fin I.n → Nat),
      (∀ s, legal I (output s) ∧ executes M (inputCode I ++ List.ofFn s)
        (startCode (output s)) (C*size^a)) ∧
      ∀ best,legal I best → (∑ s, information I (output s))/(2^seeds) ≥ factor I*information I best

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

theorem entropy_approx (η : ℚ) (pos : 0 < η) (small : (η:ℝ)<2/Real.pi) :
    approximation (fun I => 2≤I.alphabet)
      (fun I => (2/Real.pi-η)*gamma (R I)/loss I) true := by
  sorry

theorem two_binary (η : ℚ) (pos : 0 < η) (small : (η:ℝ)<2/Real.pi) :
    approximation (fun I => I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ largest I≤2)
      (fun _ => (2/Real.pi-η)/(2*Real.log 2)) true := by
  sorry

theorem column_guarantee (A : Nat) :
    approximation (fun I => I.alphabet=A) (fun I => 1/(I.L:ℝ)) false := by
  sorry

end WindowEntropyChallenge
