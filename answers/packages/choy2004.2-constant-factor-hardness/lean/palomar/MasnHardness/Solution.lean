module

public import MasnHardness

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
open Finset
open scoped Classical

theorem span_opt {V W α : Type} [DecidableEq V] [DecidableEq W] [DecidableEq α]
    (N : Network V α) (M : Network W α) : AgreementOpt N M = treeOpt N M := by
  exact Proof.span_opt N M

theorem board_score {q : ℕ} {M : Finset (Triple q)} (hq : 0 < q) (h : DegreeThree M)
    (t : ℕ) (tail : 11*(q+1) ≤ t+2+2*(q+1)) :
    AgreementOpt (canonical (base h t) (base_sound h t)) (board hq t) =
      t+2+2*(q+1)+MatchingOpt M := by
  exact Proof.board_score hq h t tail

theorem specified {q : ℕ} {M : Finset (Triple q)} (hq : 0 < q) (h : DegreeThree M) :
    let I := offsetBuild q M
    Good I ∧ cost I + 1 ≤ 200*(q+1)^2 ∧
      points I = Offset M + MatchingOpt M ∧ Offset M ≤ 31*q := by
  exact Proof.specified hq h

theorem exact_offset_reduction :
    ∃ c : ℕ, ∃ build : (q : ℕ) → Finset (Triple q) → Instance,
      ∀ (q : ℕ) (M : Finset (Triple q)), 0 < q → DegreeThree M →
        let I := build q M
        IsInstance I ∧ I.1.vertices.card + I.2.vertices.card ≤ c * (q + 1)^3 ∧
          AgreementOpt I.1 I.2 = Offset M + MatchingOpt M ∧ Offset M ≤ 31 * q := by
  exact Proof.exact_offset_reduction

theorem short_guard {q : ℕ} {M : Finset (Triple q)} (hq : 0 < q) (h : DegreeThree M) :
    let I := compactBuild q M
    Good I ∧ cost I + 2 = 6*(q+1)^2+80*(q+1) ∧
      points I = 11*(q+1) + MatchingOpt M := by
  exact Proof.short_guard hq h

theorem graft_general {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq α] [DecidableEq β]
    (N₁ : Network V α) (N₂ : Network W α) (P₁ : Network X β) (P₂ : Network Y β) :
    AgreementOpt (graft N₁ P₁) (graft N₂ P₂) =
      AgreementOpt N₁ N₂ * AgreementOpt P₁ P₂ := by
  exact Proof.graft_general N₁ N₂ P₁ P₂

theorem graft_opt {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq α] [DecidableEq β]
    (N₁ : Network V α) (N₂ : Network W α) (P₁ : Network X β) (P₂ : Network Y β)
    (hN : Labels N₁ = Labels N₂) (hP : Labels P₁ = Labels P₂) :
    AgreementOpt (graft N₁ P₁) (graft N₂ P₂) =
      AgreementOpt N₁ N₂ * AgreementOpt P₁ P₂ := by
  exact Proof.graft_opt N₁ N₂ P₁ P₂ hN hP

theorem power_score (I : Instance) (i : Good I) (n : ℕ) :
    Good (power I n) ∧ cost (power I n) + 1 ≤ (cost I + 1)^(n+1) ∧
      points (power I n) = points I ^ (n+1) := by
  exact Proof.power_score I i n

theorem fixed_factor_gap (δ C : ℚ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 1 ≤ C) :
    ∃ c d : ℕ, ∃ build : (q : ℕ) → Finset (Triple q) → Instance × ℚ,
      ∀ (q : ℕ) (M : Finset (Triple q)), 0 < q → DegreeThree M →
        let (I, threshold) := build q M
        let value := AgreementOpt I.1 I.2
        IsInstance I ∧ I.1.vertices.card + I.2.vertices.card ≤ c * (q + 1)^d ∧
          (MatchingOpt M = q → threshold < (value : ℚ) / C) ∧
          ((MatchingOpt M : ℚ) ≤ (1 - δ) * (q : ℚ) → (value : ℚ) ≤ threshold) := by
  exact Proof.fixed_factor_gap δ C hδ hδ₁ hC

theorem literal_score {q : ℕ} (W : LiteralCase.Switch q)
    (c : ∀ i, ¬ LiteralCase.Linked W i i) :
    let N := LiteralCase.frameNet (univ : Finset (Slot q))
    let M := LiteralCase.tower W
    IsReduced N ∧ IsReduced M ∧ Labels N = univ ∧ Labels M = univ ∧
      N.vertices.card ≤ 6*(q+1)+1 ∧
      M.vertices.card = 26*(q+1)^2+17*(q+1)+1 ∧
      StrictOpt N M = LiteralCase.optimum W + 1 := by
  exact Proof.literal_score W c

theorem literal_gap {X : Type} [Fintype X] [DecidableEq X]
    {E : X → X → Prop} {q : ℕ} (h : Loopless E) (hq : 0 < q) (f : Slot q ≃ Clone X) :
    let W := LiteralCase.replicate f h hq
    let N := LiteralCase.frameNet (univ : Finset (Slot q))
    let M := LiteralCase.tower W
    (Labels N).card = 4 * Fintype.card X + 1 ∧
    StrictOpt N M = 2 * independence E + 1 ∧
    ∀ (T : Network ℕ (Option (Slot q))) (K : Finset (Option (Slot q))),
      Literal N M T K →
      ∃ B : Finset X, Independent E B ∧ (Labels T).card ≤ 2 * B.card + 1 := by
  exact Proof.literal_gap h hq f

end MasnHardnessChallenge
