module
public import BNNICertificates.Results
public section

namespace BNNICertificatesChallenge
open BNNICertificates

theorem pairAlternative (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    (∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∃ V, step n (trueDistance T ℓ (fun _ => 0)) W V) ↔
    ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m :=
  BNNICertificates.pairAlternative n T W hT hW

theorem row_sum {n i : ℕ} {F : Topology} (h : binary n F) (hi : i ∈ «universe» n) :
    ∑ j ∈ («universe» n).erase i, weight F i j = 1 :=
  BNNICertificates.binary.row_sum h hi

theorem checked_row (n : ℕ) (T W : Topology) (l : List Topology) :
    verifiedRow n T W l ↔ certificate n T W l (1/6) :=
  BNNICertificates.checked_row n T W l

theorem finite_equivalence (d : ℕ) :
    Table d ↔ ∀ n ≤ d, ∀ T W, binary n T → binary n W → W ≠ T → Disjoint W T →
      ∃ l : List Topology, l.length ≤ 6 ∧ certificate n T W l (1/6) :=
  BNNICertificates.finite_equivalence d

theorem checkedSmallCertificate (d n : ℕ) (test : Table d) (T W : Topology) (hn : n ≤ d)
    (hT : binary n T) (hW : binary n W) (hne : W ≠ T) (hd : Disjoint W T) :
    ∃ moves : List Topology, moves.length ≤ 6 ∧ certificate n T W moves (1 / 6) :=
  BNNICertificates.checkedSmallCertificate d n test T W hn hT hW hne hd

theorem stable {n : ℕ} {F G : Topology} (h : neighbor n F G) {D E : Matrix} {δ : ℝ} (he : close n D E δ) :
    gain n F G D - gain n F G E ≤ δ :=
  BNNICertificates.neighbor.stable h he

theorem preserveSplit (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 2) (hs : step n D W V) : W ∩ T ⊆ V :=
  BNNICertificates.preserveSplit n T W V D ℓ p μ δ hT hm hl herr hδ hs

theorem disagreement (n d : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost d n T W) :
    ∃ k ≤ d, ∃ P : Ports n k, P.Refines W ∧ P.Refines T ∧
      P.view W ≠ P.view T ∧ Disjoint (P.view W) (P.view T) :=
  BNNICertificates.disagreement n d T W hT hW hne hw

theorem any_width (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    widthAtMost n n T W :=
  BNNICertificates.any_width n T W hT hW

theorem lift_move {n k : ℕ} (P : Ports n k) {F H : Topology} (h : binary n F) (a : P.Refines F) (v : neighbor k (P.view F) H) :
    neighbor n F (P.fill F H) :=
  BNNICertificates.Ports.lift_move P h a v

theorem exact_lift {n k : ℕ} (P : Ports n k) {F H : Topology} {G : Topology} (h : binary n F) (a : P.Refines F) (v : neighbor k (P.view F) H)
    (u : binary n G) (b : P.Refines G) (ℓ : Side → ℝ) (p : ℕ → ℝ) :
    gain n F (P.fill F H) (trueDistance G ℓ p) =
      gain k (P.view F) H (trueDistance (P.view G) (ℓ ∘ P.expand) (fun _ => 0)) :=
  BNNICertificates.Ports.exact_lift P h a v u b ℓ p

theorem certificate_move (n : ℕ) (T W : Topology) (l : List Topology) (m μ : ℝ)
    (h : certificate n T W l m) (hμ : 0 ≤ μ) (ℓ : Side → ℝ) (hl : ∀ s ∈ T, μ ≤ ℓ s) :
    ∃ V ∈ l, μ*m ≤ gain n W V (trueDistance T ℓ (fun _ => 0)) :=
  BNNICertificates.certificate_move n T W l m μ h hμ ℓ hl

theorem descent_from_table (d : ℕ) (test : Table d)
    (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost d n T W) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ) :
    ∃ V, neighbor n W V ∧ μ / 6 - δ ≤ gain n W V D :=
  BNNICertificates.descent_from_table d test n T W D ℓ p μ δ hT hW hne hw hm hl herr

theorem refine_width {n : ℕ} {F G H : Topology} {d : ℕ} (h : binary n F) (g : binary n G) (v : binary n H)
    (hw : widthAtMost d n F G) (keep : G ∩ F ⊆ H) : widthAtMost d n F H :=
  BNNICertificates.refine_width h g v hw keep

theorem recovery_from_table (d : ℕ) (test : Table d)
    (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost d n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6)
    (path : Relation.ReflTransGen (step n D) W V) (stop : terminal n D V) :
    V = T :=
  BNNICertificates.recovery_from_table d test n T W V D ℓ p μ δ hT hW hw hm hl herr hδ path stop

theorem no_infinite (n : ℕ) (D : Matrix) (run : ℕ → Topology) :
    ¬ ∀ i, step n D (run i) (run (i+1)) :=
  BNNICertificates.no_infinite n D run

theorem reaches_terminal (n : ℕ) (D : Matrix) (W : Topology) :
    ∃ V, Relation.ReflTransGen (step n D) W V ∧ terminal n D V :=
  BNNICertificates.reaches_terminal n D W

theorem reaches_truth (d : ℕ) (test : Table d)
    (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost d n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6) :
    Relation.ReflTransGen (step n D) W T ∧ terminal n D T :=
  BNNICertificates.reaches_truth d test n T W D ℓ p μ δ hT hW hw hm hl herr hδ

theorem universal_equivalence :
    (∀ n T W, binary n T → binary n W → ∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∀ p : ℕ → ℝ, terminal n (trueDistance T ℓ p) W → W = T) ↔
    (∀ n T W, binary n T → binary n W → W ≠ T → Disjoint W T →
      ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m) :=
  BNNICertificates.universal_equivalence

end BNNICertificatesChallenge
