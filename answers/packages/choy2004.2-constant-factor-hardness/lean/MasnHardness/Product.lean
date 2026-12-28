module

public import MasnHardness.Prune

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}
variable [DecidableEq α] [DecidableEq β]
  {U H K : Set (GraftVertex V W α)} {x y : W}
  {z : GraftVertex V W α} {s i j : Form (α × β)} {q : Form β}
open GraftVertex

omit [DecidableEq β] in
lemma card_by_fiber {n : ℕ} (s : Finset (α × β)) (S : Finset α)
    (h : Set.MapsTo Prod.fst (s : Set (α × β)) (S : Set α)) (p : ∀ a ∈ S, (s.filter fun x => x.1 = a).card ≤ n) :
    s.card ≤ S.card * n := by
  rw [card_eq_sum_card_fiberwise h]
  exact sum_le_card_nsmul _ _ n p

lemma block_size (a : α) :
    (s.tags.filter fun x => x.1 = a).card ≤ (maybeTags (s.block a)).card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨x,y⟩ m
    obtain ⟨t,e⟩ := mem_filter.mp m
    change x = a at e
    subst x
    exact (block_tags s).mpr t
  · intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {M : Network X α} {R : Network Y β}

lemma graft_upper : treeOpt (graft N P) (graft M R) ≤ treeOpt N M * treeOpt P R := by
  apply opt_upper
  intro t h k
  have hn := factor (N:=N) (P:=P) (u:=N.root) h.at_start
  have hm := factor (N:=M) (P:=R) (u:=M.root) k.at_start
  refine (card_by_fiber t.tags t.collapse.tags ?_ ?_).trans
    (Nat.mul_le_mul_right (treeOpt P R) (opt_bound hn.1.anywhere hm.1.anywhere))
  · intro z hz
    rw [collapse_tags]
    exact mem_image_of_mem _ hz
  · intro a _
    refine (block_size a).trans ?_
    cases e : t.block a with
    | none => exact Nat.zero_le _
    | some q => exact opt_bound (hn.2 _ _ e).2 (hm.2 _ _ e).2

/-- `thm:prod` Grafting multiplies the optima even for unequal label sets. -/
theorem Proof.graft_general {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq α] [DecidableEq β]
    (N₁ : Network V α) (N₂ : Network W α) (P₁ : Network X β) (P₂ : Network Y β) :
    AgreementOpt (graft N₁ P₁) (graft N₂ P₂) =
      AgreementOpt N₁ N₂ * AgreementOpt P₁ P₂ := by
  rw [Proof.span_opt,Proof.span_opt,Proof.span_opt]
  exact le_antisymm graft_upper (graft_lower N₂ P₂)

/-- `cor:prod` The product identity specializes to equal input label sets. -/
theorem Proof.graft_opt {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq α] [DecidableEq β]
    (N₁ : Network V α) (N₂ : Network W α) (P₁ : Network X β) (P₂ : Network Y β)
    (hN : Labels N₁ = Labels N₂) (hP : Labels P₁ = Labels P₂) :
    AgreementOpt (graft N₁ P₁) (graft N₂ P₂) =
      AgreementOpt N₁ N₂ * AgreementOpt P₁ P₂ := by
  have _ := And.intro hN hP
  exact Proof.graft_general N₁ N₂ P₁ P₂

end
end MasnHardnessChallenge
