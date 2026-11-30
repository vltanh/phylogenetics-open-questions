import Mathlib

/-! Independent target statements. The target holes are intentional.
No project proof module is imported. -/

-- BEGIN SHARED DEFINITIONS
namespace ProfileDP

noncomputable section

open scoped Classical

def low {A : Type*} [Fintype A] [Nonempty A] (f : A → ℤ) : ℤ := by
  classical
  exact (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

def high {A : Type*} [Fintype A] [Nonempty A] (f : A → ℤ) : ℤ := by
  classical
  exact (Finset.univ.image f).max' (Finset.univ_nonempty.image f)

def normalized {A : Type*} [Fintype A] [Nonempty A] (f : A → ℤ) : A → ℤ :=
  fun a => f a - low f

abbrev Family (A : Type*) := Finset (A → ℤ)

def Covers {A : Type*} (S T : Family A) : Prop :=
  ∀ f ∈ S, ∃ g ∈ T, ∀ a, f a ≤ g a

def Equivalent {A : Type*} (S T : Family A) : Prop := Covers S T ∧ Covers T S

def compress {A : Type*} [Fintype A] [Nonempty A] (S : Family A) : Family A := by
  classical
  exact S.filter fun f => ∀ g ∈ S, normalized g = normalized f → low g ≤ low f

def Optimal {A : Type*} [Fintype A] [Nonempty A] (S : Family A) (v : ℤ) : Prop :=
  (∃ f ∈ S, low f = v) ∧ ∀ f ∈ S, low f ≤ v

def mapFamily {A B : Type*} (F : (A → ℤ) → (B → ℤ)) (S : Family A) : Family B := by
  classical
  exact S.image F

def sumFamily {A : Type*} (S T : Family A) : Family A := by
  classical
  exact (S ×ˢ T).image fun fg => fun a => fg.1 a + fg.2 a

def unionFamily {A C : Type*} [Fintype C] (S : C → Family A) : Family A := by
  classical
  exact Finset.univ.biUnion S

def responseFamily {O I A : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) : Family A := by
  classical
  exact Finset.univ.image fun o a => low (fun i => cost o i a)

def cutScore {V Q : Type*} [DecidableEq Q] (edges : Finset (V × V)) (c : V → Q) : ℤ :=
  ∑ e ∈ edges, if c e.1 = c e.2 then 0 else 1

def boundaryBudget {V : Type*} [DecidableEq V] (edges : Finset (V × V))
    (B : Finset V) : ℤ :=
  ∑ e ∈ edges, if e.1 ∈ B ∨ e.2 ∈ B then 1 else 0

def incidentDegree {V : Type*} [DecidableEq V] (edges : Finset (V × V)) (v : V) : ℤ :=
  ∑ e ∈ edges, if e.1 = v ∨ e.2 = v then 1 else 0

def recolor {V Q : Type*} [DecidableEq V] (B : Finset V)
    (b : {v // v ∈ B} → Q) (c : V → Q) : V → Q :=
  fun v => if h : v ∈ B then b ⟨v, h⟩ else c v

def graphResponse {V Q Z : Type*} [DecidableEq V] [DecidableEq Q]
    [Fintype Z] [Nonempty Z] (edges : Finset (V × V)) (B : Finset V)
    (inside : Z → V → Q) (offset : ℤ) (b : {v // v ∈ B} → Q) : ℤ :=
  low (fun z => cutScore edges (recolor B b (inside z))) - offset

def parsimony {X I Q : Type*} [Fintype Q] [Nonempty Q] [DecidableEq Q]
    [Fintype I] (edges : Finset ((X ⊕ I) × (X ⊕ I))) (χ : X → Q) : ℤ :=
  low (fun a : I → Q => cutScore edges (Sum.elim χ a))

def directedParsimony {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) : ℤ :=
  high (fun χ : X → Q => parsimony E χ - parsimony F χ)

def parsimonyDistance {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) : ℤ :=
  high (fun χ : X → Q => |parsimony E χ - parsimony F χ|)

def scoreGame {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) : ℤ :=
  high (fun cb : (X → Q) × (J → Q) =>
    low (fun a : I → Q =>
      cutScore E (Sum.elim cb.1 a) - cutScore F (Sum.elim cb.1 cb.2)))

abbrev Colors (q r : ℕ) := Fin r → Fin q
abbrev Responses (q r : ℕ) := Family (Colors q r)
abbrev Table (q s r : ℕ) := Colors q s → Responses q r

def headColor {q r : ℕ} (a : Colors q (r + 1)) : Fin q := a 0
def tailColor {q r : ℕ} (a : Colors q (r + 1)) : Colors q r := fun i => a i.succ
def consColor {q r : ℕ} (c : Fin q) (a : Colors q r) : Colors q (r + 1) := Fin.cases c a

def zeroTable (q s r : ℕ) : Table q s r := fun _ => {fun _ => 0}

def compressTable {q s r : ℕ} [NeZero q] (T : Table q s r) : Table q s r :=
  fun b => compress (T b)

def shiftTable {q s r : ℕ} (δ : Colors q s → Colors q r → ℤ)
    (T : Table q s r) : Table q s r :=
  fun b => mapFamily (fun f => fun a => f a + δ b a) (T b)

def introduceMin {q s r : ℕ} (T : Table q s r) : Table q s (r + 1) :=
  fun b => mapFamily (fun f => fun a => f (tailColor a)) (T b)

def forgetMin {q s r : ℕ} [NeZero q] (T : Table q s (r + 1)) : Table q s r :=
  fun b => mapFamily (fun f => fun a => low (fun c : Fin q => f (consColor c a))) (T b)

def introduceMax {q s r : ℕ} (T : Table q s r) : Table q (s + 1) r :=
  fun b => T (tailColor b)

def forgetMax {q s r : ℕ} (T : Table q (s + 1) r) : Table q s r :=
  fun b => unionFamily (fun c : Fin q => T (consColor c b))

def joinTable {q s r : ℕ} (T U : Table q s r) : Table q s r :=
  fun b => sumFamily (T b) (U b)

def renameTable {q s r : ℕ} (σ : Equiv.Perm (Fin s)) (τ : Equiv.Perm (Fin r))
    (T : Table q s r) : Table q s r :=
  fun b => mapFamily (fun f => fun a => f (a ∘ τ)) (T (b ∘ σ))

def TableEquivalent {q s r : ℕ} (T U : Table q s r) : Prop :=
  ∀ b, Equivalent (T b) (U b)

/-- A response program is the precise algebraic target of a nice decomposition.
Max choices are retained as whole response vectors; they are never moved inside
the minimization. Valid graph-to-program construction is described separately. -/
inductive Program (q : ℕ) : ℕ → ℕ → Type where
  | zero (s r : ℕ) : Program q s r
  | shift {s r : ℕ} (δ : Colors q s → Colors q r → ℤ)
      (p : Program q s r) : Program q s r
  | addMin {s r : ℕ} (p : Program q s r) : Program q s (r + 1)
  | dropMin {s r : ℕ} (p : Program q s (r + 1)) : Program q s r
  | addMax {s r : ℕ} (p : Program q s r) : Program q (s + 1) r
  | dropMax {s r : ℕ} (p : Program q (s + 1) r) : Program q s r
  | rename {s r : ℕ} (σ : Equiv.Perm (Fin s)) (τ : Equiv.Perm (Fin r))
      (p : Program q s r) : Program q s r
  | join {s r : ℕ} (p p' : Program q s r) : Program q s r

def exhaustive {q s r : ℕ} [NeZero q] (p : Program q s r) : Table q s r :=
  match p with
  | .zero s r => zeroTable q s r
  | .shift δ p => shiftTable δ (exhaustive p)
  | .addMin p => introduceMin (exhaustive p)
  | .dropMin p => forgetMin (exhaustive p)
  | .addMax p => introduceMax (exhaustive p)
  | .dropMax p => forgetMax (exhaustive p)
  | .rename σ τ p => renameTable σ τ (exhaustive p)
  | .join p p' => joinTable (exhaustive p) (exhaustive p')

def evaluate {q s r : ℕ} [NeZero q] (p : Program q s r) : Table q s r :=
  compressTable <| match p with
  | .zero s r => zeroTable q s r
  | .shift δ p => shiftTable δ (evaluate p)
  | .addMin p => introduceMin (evaluate p)
  | .dropMin p => forgetMin (evaluate p)
  | .addMax p => introduceMax (evaluate p)
  | .dropMax p => forgetMax (evaluate p)
  | .rename σ τ p => renameTable σ τ (evaluate p)
  | .join p p' => joinTable (evaluate p) (evaluate p')

end
end ProfileDP
-- END SHARED DEFINITIONS

namespace ProfileDPChallenge

open ProfileDP
noncomputable section

open scoped Classical

theorem cert_game {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) :
    scoreGame (Q := Q) E F = directedParsimony (Q := Q) E F := by
  sorry

theorem cert_distance {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) :
    parsimonyDistance (Q := Q) E F =
      max (scoreGame (Q := Q) E F) (scoreGame (Q := Q) F E) := by
  sorry

theorem cert_sensitivity {V Q : Type*} [DecidableEq V] [DecidableEq Q]
    (E : Finset (V × V)) (B : Finset V) (c d : V → Q)
    (hoff : ∀ v, v ∉ B → c v = d v) :
    cutScore E c ≤ cutScore E d + boundaryBudget E B := by
  sorry

theorem cert_budget {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (B : Finset V) (D : ℤ)
    (hdegree : ∀ v ∈ B, incidentDegree E v ≤ D) :
    boundaryBudget E B ≤ D * B.card := by
  sorry

theorem cert_graph_bound {V Q Z : Type*} [Fintype V] [DecidableEq V]
    [Fintype Q] [Nonempty Q] [DecidableEq Q] [Fintype Z] [Nonempty Z]
    (E : Finset (V × V)) (B : Finset V) (inside : Z → V → Q)
    (offset D : ℤ) (hdegree : ∀ v ∈ B, incidentDegree E v ≤ D) :
    ∀ b, 0 ≤ normalized (graphResponse E B inside offset) b ∧
      normalized (graphResponse E B inside offset) b ≤ D * B.card := by
  sorry

theorem cert_compression {A : Type*} [Fintype A] [Nonempty A] (S : Family A) :
    Equivalent (compress S) S := by
  sorry

theorem cert_cardinality {A : Type*} [Fintype A] [Nonempty A]
    (S : Family A) (D : ℕ)
    (hD : ∀ f ∈ S, ∀ a, normalized f a ≤ (D : ℤ)) :
    (compress S).card ≤ (D + 1) ^ Fintype.card A := by
  sorry

theorem cert_join {O O' I I' A : Type*} [Fintype O] [Fintype O']
    [Fintype I] [Nonempty I] [Fintype I'] [Nonempty I']
    (cost : O → I → A → ℤ) (cost' : O' → I' → A → ℤ) :
    responseFamily (fun (oo : O × O') (ii : I × I') a => cost oo.1 ii.1 a + cost' oo.2 ii.2 a) =
      sumFamily (responseFamily cost) (responseFamily cost') := by
  sorry

theorem cert_min_forget {O I C A : Type*} [Fintype O]
    [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    (cost : O → I → C × A → ℤ) :
    responseFamily (fun o (ci : C × I) a => cost o ci.2 (ci.1, a)) =
      mapFamily (fun f => fun a => low (fun c : C => f (c, a))) (responseFamily cost) := by
  sorry

theorem cert_max_forget {O I C A : Type*} [Fintype O]
    [Fintype I] [Nonempty I] [Fintype C]
    (cost : C → O → I → A → ℤ) :
    responseFamily (fun (co : C × O) i a => cost co.1 co.2 i a) =
      unionFamily (fun c => responseFamily (cost c)) := by
  sorry

theorem cert_edge {O I A : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (δ : A → ℤ) :
    responseFamily (fun o i a => cost o i a + δ a) =
      mapFamily (fun f => fun a => f a + δ a) (responseFamily cost) := by
  sorry

theorem cert_reindex {O I A B : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (ρ : B → A) :
    responseFamily (fun o i b => cost o i (ρ b)) =
      mapFamily (fun f => fun b => f (ρ b)) (responseFamily cost) := by
  sorry

theorem cert_evaluator {q s r : ℕ} [NeZero q] (p : Program q s r) :
    TableEquivalent (evaluate p) (exhaustive p) := by
  sorry

theorem cert_optimum {q s r : ℕ} [NeZero q] (p : Program q s r)
    (b : Colors q s) (v : ℤ) :
    Optimal (evaluate p b) v ↔ Optimal (exhaustive p b) v := by
  sorry

theorem cert_attainability {q s r : ℕ} [NeZero q] (p : Program q s r) :
    ∀ b, evaluate p b ⊆ exhaustive p b := by
  sorry

theorem cert_root_value {O I : Type*} [Fintype O] [Nonempty O]
    [Fintype I] [Nonempty I] (cost : O → I → ℤ) (v : ℤ) :
    Optimal (responseFamily (fun o i (_ : PUnit) => cost o i)) v ↔
      high (fun o => low (cost o)) = v := by
  sorry

theorem cert_records {q s r : ℕ} [NeZero q] (T : Table q s r)
    (hbound : ∀ b, ∀ f ∈ T b, ∀ a, normalized f a ≤ (3 * r : ℕ)) :
    (∑ b : Colors q s, (compress (T b)).card) ≤
      q ^ s * (3 * r + 1) ^ (q ^ r) := by
  sorry

theorem cert_parameters (k t K : ℕ) (hkt : k ≤ t) (htK : t ≤ K)
    (happrox : K ≤ 3 * t) (hstruct : t ≤ 1120 * k) :
    2 * k ≤ 2 * K ∧ 2 * K ≤ 6720 * k := by
  sorry

theorem cert_graph_program {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {q : ℕ} [NeZero q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J)))
    (p : Program q 0 0) (v : ℤ)
    (hrepresentation : exhaustive p Fin.elim0 =
      responseFamily (fun (cb : (X → Fin q) × (J → Fin q)) (a : I → Fin q)
        (_ : Colors q 0) =>
          cutScore E (Sum.elim cb.1 a) - cutScore F (Sum.elim cb.1 cb.2))) :
    Optimal (evaluate p Fin.elim0) v ↔ directedParsimony (Q := Fin q) E F = v := by
  sorry

end
end ProfileDPChallenge
