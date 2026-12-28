import Mathlib

open scoped BigOperators

namespace ColouredEdges

noncomputable section

structure BlockModel (r s : ℕ) where
  prior : Fin r → ℝ
  edge : Fin r → Fin r → Fin s → ℝ

def valid (M : BlockModel r s) : Prop :=
  (∀ a, 0 < M.prior a) ∧ (∑ a, M.prior a = 1) ∧
  (∀ a b c, 0 ≤ M.edge a b c) ∧ (∀ a b, ∑ c, M.edge a b c = 1) ∧
  (∀ a b c, M.edge a b c = M.edge b a c)

def signature (M : BlockModel r s) (a : Fin r) (c : Fin s) : ℝ :=
  ∑ b, M.edge a b c * M.prior b

abbrev Word (d s : ℕ) := Fin d → Fin s

def evaluation (M : BlockModel r s) (u : Word d s) (a : Fin r) : ℝ :=
  ∏ j, signature M a (u j)

def fullStarRank (M : BlockModel r s) (d : ℕ) : Prop :=
  Function.Injective (fun z : Fin r → ℝ => fun u : Word d s =>
    ∑ a, evaluation M u a * z a)

def star (M : BlockModel r s) (u : Word d s) : ℝ :=
  ∑ a, M.prior a * evaluation M u a

def gram (M : BlockModel r s) (u v : Word d s) : ℝ :=
  ∑ a, M.prior a * evaluation M u a * evaluation M v a

def addedSpoke (M : BlockModel r s) (c : Fin s) (u v : Word d s) : ℝ :=
  ∑ a, M.prior a * evaluation M u a * evaluation M v a * signature M a c

def joinedStar (M : BlockModel r s) (c : Fin s) (u v : Word d s) : ℝ :=
  ∑ a, ∑ b, M.prior a * M.prior b * evaluation M u a * evaluation M v b * M.edge a b c

def sameMarginals (M : BlockModel r s) (M' : BlockModel r' s) (d : ℕ) : Prop :=
  (∀ u : Word d s, star M u = star M' u) ∧
  (∀ u v : Word d s, gram M u v = gram M' u v) ∧
  (∀ c (u v : Word d s), addedSpoke M c u v = addedSpoke M' c u v) ∧
  (∀ c (u v : Word d s), joinedStar M c u v = joinedStar M' c u v)

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def graphLaw (M : BlockModel r s) (X : Edge n → Fin s) : ℝ :=
  ∑ assignment : Fin n → Fin r,
    (∏ i, M.prior (assignment i)) *
      ∏ e : Edge n, M.edge (assignment e.val.1) (assignment e.val.2) (X e)

def sameParameters (M M' : BlockModel r s) : Prop :=
  ∃ permutation : Fin r ≃ Fin r,
    (∀ a, M'.prior a = M.prior (permutation a)) ∧
    (∀ a b c, M'.edge a b c = M.edge (permutation a) (permutation b) c)

def conditionalColours (M : BlockModel r s) (assignment : Fin n → Fin r)
    (X : Edge n → Fin s) : ℝ :=
  ∏ e : Edge n, M.edge (assignment e.val.1) (assignment e.val.2) (X e)

def conditionalCoarsened (M : BlockModel r s) (collapse : Fin s → Bool)
    (assignment : Fin n → Fin r) (Y : Edge n → Bool) : ℝ :=
  ∏ e : Edge n, ∑ c ∈ Finset.univ.filter (fun c => collapse c = Y e),
    M.edge (assignment e.val.1) (assignment e.val.2) c

def additiveBlockModel (prior : Fin r → ℝ) (profile : Fin r → Fin s → ℝ) :
    BlockModel r s :=
  ⟨prior, fun a b c => profile a c + profile b c - ∑ j, prior j * profile j c⟩

end

end ColouredEdges
