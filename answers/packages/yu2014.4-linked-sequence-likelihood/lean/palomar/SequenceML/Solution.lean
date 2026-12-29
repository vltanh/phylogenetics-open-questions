module

public import SequenceML

set_option autoImplicit false

@[expose] public section

namespace SequenceML
open Finset
open scoped Classical

theorem shared_trace {n s : ℕ} (x : Alignment n s) (tr : Trace n) :
    density x tr = ∏ j, siteDensity (fun i => x i j) tr := by
  exact Proof.shared_trace x tr

theorem strand_transfer {s : ℕ} (r : Strand s) (t : ℝ) :
    ∑ z, increments (Real.exp (-t)) z * (chars r z : ℝ) =
      Real.exp (-(mismatch r : ℝ)*t) := by
  exact Proof.strand_transfer r t

theorem trace_likelihood {n s : ℕ} (x : Alignment n s) (tr : Trace n) :
    density x tr = ∑ r, (linearWeight x r : ℝ) * moment r tr := by
  exact Proof.trace_likelihood x tr

theorem merger_bound {n s : ℕ} (r : Alignment n s) (F : Forest n) :
    (mergers F).length = count F ∧
    ∀ G ∈ mergers F, G.length+1 = F.length ∧ 0 < G.length ∧ spent r G ≤ spent r F := by
  exact Proof.merger_bound r F

theorem full_integrals {n s : ℕ} (c : Clock) (x : Alignment n s) (V : Forest n → Trace n → ℝ)
    (k d : ℕ) (F : Forest n) (h : F.length ≤ k+1) (t : ℝ) (tr : Trace n) :
    finiteEdge c V (k+d) F t tr = finiteEdge c V k F t tr ∧
    ancestral c x (k+d) F tr = ancestral c x k F tr := by
  exact Proof.full_integrals c x V k d F h t tr

theorem hazard_drop {n s : ℕ} (c : Clock) (r : Alignment n s) (F G : Forest n)
    (h : G ∈ mergers F) : hazard c r G < hazard c r F := by
  exact Proof.hazard_drop c r F G h

theorem segment_weight {n s : ℕ} (c : Clock) (r : Alignment n s) (F : Forest n) (t : ℝ)
    (tr : Trace n) : survival F t * moment r (segment c F t tr) =
    Real.exp (-((hazard c r F : ℝ)/c.D)*t)*moment r tr := by
  exact Proof.segment_weight c r F t tr

theorem integrate_power (D A b : ℕ) (t : ℝ) (d : 0 < D) (l : b < A) :
    (∫ u in (0:ℝ)..t, Real.exp (-((A:ℝ)/D)*u) * Real.exp (-(t-u)/D)^b) =
    D / ((A:ℝ)-b) * (Real.exp (-t/D)^b - Real.exp (-t/D)^A) := by
  exact Proof.integrate_power D A b t d l

theorem integrate_spectrum {P : Type} (x : P → ℝ) (m : Spectrum P) (D A b : ℕ)
    (t : ℝ) (d : 0 < D) (l : b < A) (h : below b m) :
    (∫ u in (0:ℝ)..t, Real.exp (-((A:ℝ)/D)*u) * value x m (Real.exp (-(t-u)/D))) =
    value x (liftTerms D A m) (Real.exp (-t/D)) := by
  exact Proof.integrate_spectrum x m D A b t d l h

theorem spectrum_bound {n s : ℕ} {P : Type} (c : Clock) (r : Alignment n s)
    (B : Forest n → Poly P) (k : ℕ) (F : Forest n) :
    below (hazard c r F) (expandEdge c r B k F) := by
  exact Proof.spectrum_bound c r B k F

theorem edge_transfer {n s : ℕ} {P : Type} (c : Clock) (x : P → ℝ)
    (V : Forest n → Trace n → ℝ) (B : Alignment n s → Forest n → Poly P)
    (h : ∀ F, Represents x (V F) (fun r => B r F)) (k : ℕ) (F : Forest n) (t : ℝ)
    (tr : Trace n) :
    finiteEdge c V k F t tr = ∑ r, value x (expandEdge c r (B r) k F)
      (Real.exp (-t/c.D)) * moment r tr := by
  exact Proof.edge_transfer c x V B h k F t tr

theorem root_transfer {n s : ℕ} (c : Clock) (o : Alignment n s)
    (k : ℕ) (F : Forest n) (tr : Trace n) :
    ancestral c o k F tr =
      ∑ r, ((linearWeight o r * rootFactor c r k F : ℚ) : ℝ) * moment r tr := by
  exact Proof.root_transfer c o k F tr

theorem linkage :
    ancestral halfRate (constantData 1) 2 tips [] = 5/32 ∧
    ancestral halfRate (constantData 2) 2 tips [] = 7/256 ∧
    ancestral halfRate (constantData 2) 2 tips [] -
      (ancestral halfRate (constantData 1) 2 tips [])^2 = 3/1024 := by
  exact Proof.linkage

theorem settings {v : ℕ} {P : Type} (d : Design v P) (x : P → ℝ) (a : allowed d x) :
    Encoded d (parameters d x) x ∧ (∀ i p, 0 ≤ (parameters d x).duration i p) ∧
      ∀ i, (parameters d x).gamma i ∈ Set.Icc (0:ℝ) 1 := by
  exact Proof.settings d x a

theorem route_transfer {n s : ℕ} {P : Type} (x : P → ℝ) (g : P)
    (V : Forest n → Forest n → Trace n → ℝ)
    (B : Alignment n s → Forest n → Forest n → Poly P)
    (h : ∀ L M, Represents x (V L M) (fun r => B r L M)) (F L M : Forest n) :
    Represents x (fun tr => route (x g) (fun A C => V A C tr) F L M)
      (fun r => route (MvPolynomial.X g) (B r) F L M) := by
  exact Proof.route_transfer x g V B h F L M

theorem send_transfer {v n s : ℕ} {P : Type} (d : Design v P) (w : Settings v) (x : P → ℝ)
    (e : Encoded d w x) (i : Fin v) (p : Vertex v) (V : Law n v) (B : Table n s v P)
    (h : ∀ H, Represents x (V H) (fun r => B r H)) (F : Forest n) (H : State n v) :
    Represents x (send d w i p V F H) (fun r => sendPoly d i p B F r H) := by
  exact Proof.send_transfer d w x e i p V B h F H

theorem vertex_transfer {v n s : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (e : Encoded d w x) (i : Fin v)
    (V : Law n v) (B : Table n s v P)
    (h : ∀ H, Represents x (V H) (fun r => B r H)) (H : State n v) :
    Represents x (step N d w i V H) (fun r => stepPoly N d i B r H) := by
  exact Proof.vertex_transfer N d w x e i V B h H

theorem alignment_polynomial {v n s : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (e : Encoded d w x) (atNode : Fin n → Vertex v)
    (o : Alignment n s) :
    likelihood N d w atNode o = evaluate x (polynomial N d atNode o) := by
  exact Proof.alignment_polynomial N d w x e atNode o

theorem sequence_ml {v : ℕ} {P : Type} (N : Network v) (x : P → ℝ) (ls : List (Locus v P))
    (h : ∀ l ∈ ls, allowed l.design x) : joint N x ls = evaluate x (objective N ls) := by
  exact Proof.sequence_ml N x ls h

theorem normalization {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (e : Encoded d w x) (atNode : Fin n → Vertex v) :
    ∑ o : Alignment n s, likelihood N d w atNode o = 1 := by
  exact Proof.normalization N d w x e atNode

theorem network_law {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (x : P → ℝ) (h : allowed d x) (atNode : Fin n → Vertex v) :
    (∀ o : Alignment n s, 0 ≤ likelihood N d (parameters d x) atNode o) ∧
    ∑ o : Alignment n s, likelihood N d (parameters d x) atNode o = 1 := by
  exact Proof.network_law N d x h atNode

theorem column_product {n s : ℕ} (x : Alignment n s) (m : Mode n) :
    (profiles x).coeff m =
      ∑ r : Alignment n s, if profile r = m then linearWeight x r else 0 := by
  exact Proof.column_product x m

theorem profile_bound {n s : ℕ} (x : Alignment (n+1) s) :
    (profiles x).support.card ≤ (s+1)^(2^n-1) := by
  exact Proof.profile_bound x

theorem mode_response {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (r q : Alignment n s) (e : profile r = profile q) :
    response N d atNode r = response N d atNode q := by
  exact Proof.mode_response N d atNode r q e

theorem compress {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (x : Alignment n s) :
    compressed N d atNode x = polynomial N d atNode x := by
  exact Proof.compress N d atNode x

theorem ranked_clock {P : Type} (D C : ℕ) (hd : 0 < D) (hc : 0 < C)
    (divides : D ∣ C) (δ : P → ℝ) (h : ∀ i, 0 ≤ δ i) (l : List P) :
    let y := fun i => Real.exp (-δ i / C)
    (∀ i, y i ∈ Set.Ioc (0:ℝ) 1) ∧
    Parameter.read ⟨1, by decide, l.flatMap (fun i => List.replicate (C / D) i)⟩ y =
      Real.exp (-(l.map δ).sum / D) := by
  exact Proof.ranked_clock D C hd hc divides δ h l

theorem substitution {P : Type} (c : Candidate P) (x : P → ℝ) :
    (∀ p : Poly P, evaluate x (MvPolynomial.aeval (fun i => (c.parameter i).poly) p) =
      evaluate (c.inputs x) p) ∧ ((∀ i, x i ∈ Set.Ioc (0:ℝ) 1) → c.valid x) := by
  exact Proof.substitution c x

theorem program_score {P : Type} (c : Candidate P) (x : P → ℝ) (h : c.valid x) :
    c.trueScore x = evaluate x c.program := by
  exact Proof.program_score c x h

theorem box_bound {P : Type} (p : Poly P) (l x u : P → ℝ) (δ : ℝ)
    (h : cube l) (g : cube u) (a : l ≤ x) (b : x ≤ u) (e : ∀ i, u i-l i ≤ δ) :
    evaluate x p ≤ upper p l u ∧ upper p l u ≤ evaluate u p + variation p * δ := by
  exact Proof.box_bound p l x u δ h g a b e

theorem upper_certificate {I P : Type} [Fintype I] [Fintype P] (p : Poly P)
    (b : ℚ) (a : I → ℚ) (m k : I → P → ℕ) (r : ∀ i, 0 ≤ a i)
    (h : MvPolynomial.C b - p = ∑ i, MvPolynomial.C (a i) *
      ∏ v, (MvPolynomial.X v ^ m i v) * (1 - MvPolynomial.X v) ^ k i v)
    (x : P → ℝ) (c : cube x) : evaluate x p ≤ b := by
  exact Proof.upper_certificate p b a m k r h x c

theorem closed_maximum {P : Type} [Fintype P] (p : Poly P) :
    ∃ x, cube x ∧ ∀ y, cube y → evaluate y p ≤ evaluate x p := by
  exact Proof.closed_maximum p

theorem global_fit {I P : Type} [Fintype I] [Nonempty I] [Fintype P]
    (C : I → Candidate P) (m : ℕ) :
    ∃ (i : I) (j : P → Fin (m+1)), (C i).valid (hi m j) ∧
    (∀ (k : I) (q : P → Fin (m+1)), (C k).trueScore (hi m q) ≤ (C i).trueScore (hi m j)) ∧
    ∀ k x, cube x →
      evaluate x (C k).program ≤ (C i).trueScore (hi m j) + variation (C k).program / (m+1:ℝ) ∧
      ((C k).valid x →
        (C k).trueScore x ≤ (C i).trueScore (hi m j) + variation (C k).program / (m+1:ℝ)) := by
  exact Proof.global_fit C m

theorem fit_to_tolerance {I P : Type} [Fintype I] [Nonempty I] [Fintype P]
    (C : I → Candidate P) (ε : ℝ) (h : 0 < ε) :
    ∃ (m : ℕ) (i : I) (j : P → Fin (m+1)), (C i).valid (hi m j) ∧
    ∀ k x, cube x → (C k).valid x → (C k).trueScore x < (C i).trueScore (hi m j) + ε := by
  exact Proof.fit_to_tolerance C ε h

theorem trio_mixture {s : ℕ} {P : Type} (d : Design 6 P) (w : Settings 6)
    (o : Alignment 3 s) (g : ℝ) :
    hybrid d w o g = g*hybrid d w o 1 + (1-g)*hybrid d w o 0 := by
  exact Proof.trio_mixture d w o g

theorem paired_fit {s t : ℕ} {P : Type} (d : Design 6 P) (w : Settings 6)
    (o : Alignment 3 s) (u : Alignment 3 t)
    (h : hybrid d w o 1 = hybrid d w u 0) (k : hybrid d w o 0 = hybrid d w u 1)
    (e : hybrid d w o 1 ≠ hybrid d w o 0) (g : ℝ) :
    let L := fun p => hybrid d w o p * hybrid d w u p
    L (1/2) - L g = (g - 1/2)^2 * (hybrid d w o 1 - hybrid d w o 0)^2 ∧
      (g ≠ 1/2 → L g < L (1/2)) := by
  exact Proof.paired_fit d w o u h k e g

end SequenceML
