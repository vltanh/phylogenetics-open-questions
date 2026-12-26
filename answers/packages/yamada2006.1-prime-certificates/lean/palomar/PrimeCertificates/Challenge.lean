import PrimeCertificates.Model

open PrimeCertificates

namespace PrimeCertificatesChallenge

theorem grouped_gap_exact {m n L a b : ℕ} (P : Profile m n L)
    (lc : Fin m → Fin a) (rc : Fin n → Fin b)
    (lr : Fin a → Fin m) (rr : Fin b → Fin n)
    (sameL : ∀ p i, (glyph (P.left p) i).isSome = (glyph (P.left (lr (lc p))) i).isSome)
    (sameR : ∀ q i, (glyph (P.right q) i).isSome = (glyph (P.right (rr (rc q))) i).isSome)
    (as : List Move) :
    groupedScore P lc rc lr rr as = crossScore P as := by
  sorry

theorem regime_trace_exact {L : ℕ} (hL : 0 < L) (g : Lines L) (w : ℕ)
    (es : List Event) :
    pairTrace g w none es = (((w : ℤ) * gapsFrom g none 0 es) : Value) := by
  sorry

theorem grouped_joint_objective_exact {m n L a b : ℕ} (hL : 0 < L) (P : Profile m n L)
    (lc : Fin m → Fin a) (rc : Fin n → Fin b)
    (lr : Fin a → Fin m) (rr : Fin b → Fin n)
    (sameL : ∀ p i, (glyph (P.left p) i).isSome = (glyph (P.left (lr (lc p))) i).isSome)
    (sameR : ∀ q i, (glyph (P.right q) i).isSome = (glyph (P.right (rr (rc q))) i).isSome)
    (as : List Move) :
    groupedTraceScore P lc rc lr rr as = (crossScore P as : Value) := by
  sorry

theorem tensor_axes_exact {d L : ℕ} (g : Lines L) (w : Fin d → ℕ)
    (ev : Fin d → Event) (V : Joint d L → Value) (order : List (Fin d))
    (once : order.Nodup) (all : ∀ i, i ∈ order) (t : Joint d L) :
    order.foldl (applyAxis g w ev) V t = Finset.univ.sup (fun s => V s + jointStep g w ev s t) := by
  sorry

theorem projected_edge_bound {m n L : ℕ} (hL : 0 < L) (P : Profile m n L)
    (valid : P.valid) (as : List Move) (legal : complete P as)
    (e : Edge) (used : e ∈ edges (0, 0) as) :
    (crossScore P as : Value) ≤ throughBound P e := by
  sorry

theorem certified_anchor_mandatory {m n L : ℕ} (hL : 0 < L) (P : Profile m n L)
    (valid : P.valid) (a b : ℕ) (inc : List Move) (incOK : complete P inc)
    (screen : ∀ e : Edge, legalEdge P e → e.1.1 = a → (delta e.2).1 = 1 →
      e ≠ ((a, b), Move.both) → throughBound P e < (crossScore P inc : Value))
    (anchor : legalEdge P ((a, b), Move.both))
    (as : List Move) (legal : complete P as) (best : (crossScore P as : Value) = optimum P) :
    ((a, b), Move.both) ∈ edges (0, 0) as := by
  sorry

theorem skip_no_improvement {m n L : ℕ} (hL : 0 < L) (P : Profile m n L)
    (valid : P.valid) (inc : List Move) (incOK : complete P inc)
    (screen : splitBound P ≤ (crossScore P inc : Value)) :
    ∀ as : List Move, complete P as → crossScore P as ≤ crossScore P inc := by
  sorry

theorem synchronizing_block_factors {d L : ℕ} (g : Lines L) (w : Fin d → ℕ)
    (es : List (Fin d → Event)) (reset : ∀ i, ∃ e ∈ es, e i = some Move.both) :
    ∃ P Q : Joint d L → Value, ∀ s t, jointBlock g w s t es = P s + Q t := by
  sorry

end PrimeCertificatesChallenge
