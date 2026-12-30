module

public import LocusQuartets.KingmanScore

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open scoped Classical
open Root (Tree Forest lineages pairEval initial orderedJoin step)

variable {F : Finset Tree} {x y : Tree} (σ : Equiv.Perm ℕ)

/-- Relabelling the underlying lineage indices permutes the bits of a mask. -/
def permute (m : ℕ) : ℕ :=
  lineages.symm ((lineages m).map σ.toEmbedding)

theorem permute_lineages (m : ℕ) :
    lineages (permute σ m) = (lineages m).map σ.toEmbedding :=
  lineages.apply_symm_apply _

theorem permute_bit (i : ℕ) : permute σ (2^i) = 2^(σ i) := by
  apply lineages.injective
  rw [permute_lineages]
  simp [lineages]

theorem permute_zero : permute σ 0 = 0 := by
  apply lineages.injective
  rw [permute_lineages, Root.lineages_zero, Finset.map_empty]

theorem permute_injective : Function.Injective (permute σ) := by
  intro a b h
  apply lineages.injective
  have he := congrArg lineages h
  rw [permute_lineages, permute_lineages] at he
  exact Finset.map_injective σ.toEmbedding he

theorem permute_or (a b : ℕ) : permute σ (a ||| b) = permute σ a ||| permute σ b := by
  apply lineages.injective
  rw [permute_lineages, Root.lineages_union, Root.lineages_union, Finset.map_union,
    permute_lineages, permute_lineages]

theorem permute_and (a b : ℕ) : permute σ (a &&& b) = permute σ a &&& permute σ b := by
  apply lineages.injective
  rw [permute_lineages, Root.lineages_inter, Root.lineages_inter, Finset.map_inter,
    permute_lineages, permute_lineages]

theorem permute_size (m : ℕ) : Root.size (permute σ m) = Root.size m := by
  rw [← Root.lineages_card, permute_lineages, Finset.card_map, Root.lineages_card]

def relabel : Tree → Tree
  | .leaf i => .leaf (permute σ i)
  | .join l r => orderedJoin (relabel l) (relabel r)

theorem relabel_mask (t : Tree) : (relabel σ t).mask = permute σ t.mask := by
  induction t with
  | leaf => rfl
  | join l r hl hr => rw [relabel, Root.ordered_mask, hl, hr, Tree.mask, permute_or]

theorem relabel_injOn (h : Forest F) : Set.InjOn (relabel σ) F := by
  intro t ht u hu he
  have he' := congrArg Tree.mask he
  rw [relabel_mask, relabel_mask] at he'
  by_contra hne
  exact h.mask_ne (Finset.mem_offDiag.mpr ⟨ht,hu,hne⟩) (permute_injective σ he')

theorem relabel_ordered (h : Forest F) (hp : (x,y) ∈ F.offDiag) :
    relabel σ (orderedJoin x y) = orderedJoin (relabel σ x) (relabel σ y) := by
  have hne : (relabel σ x).mask ≠ (relabel σ y).mask := by
    rw [relabel_mask, relabel_mask]
    exact fun e => h.mask_ne hp (permute_injective σ e)
  unfold orderedJoin
  split
  · rfl
  · rw [relabel, orderedJoin]
    split <;> split <;> first | rfl | omega

theorem relabel_step (h : Forest F) (hp : (x,y) ∈ F.offDiag) :
    (step F x y).image (relabel σ) = step (F.image (relabel σ)) (relabel σ x) (relabel σ y) := by
  rw [step, Finset.image_insert, relabel_ordered σ h hp, step]
  congr 1
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
  ext t
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨a,⟨hay,hax,ha⟩,rfl⟩
    exact ⟨fun e => hay (relabel_injOn σ h ha hy e),
      fun e => hax (relabel_injOn σ h ha hx e), ⟨a,ha,rfl⟩⟩
  · rintro ⟨hty,htx,a,ha,rfl⟩
    exact ⟨a, ⟨fun e => hty (congrArg _ e), fun e => htx (congrArg _ e), ha⟩, rfl⟩

theorem relabel_initial (m : ℕ) :
    (initial m).image (relabel σ) = initial (permute σ m) := by
  simp only [initial, permute_lineages, Finset.image_image, Finset.map_eq_image, Function.comp_def,
    Equiv.coe_toEmbedding, relabel, permute_bit]

private theorem eval_relabel (f : Tree → ℝ) (n : ℕ) (h : Forest F) (hc : F.card = n) :
    pairEval (f ∘ relabel σ) n F = pairEval f n (F.image (relabel σ)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    have hinj := relabel_injOn σ h
    cases n with
    | zero =>
      rw [pairEval, pairEval, Finset.sum_image hinj]
      rfl
    | succ n =>
      rw [pairEval, pairEval, Finset.offDiag_card, Finset.offDiag_card, Finset.card_image_of_injOn hinj]
      congr 1
      refine Finset.sum_bij (fun p _ => (relabel σ p.1, relabel σ p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy,
          fun e => hne (hinj hx hy e)⟩
      · intro p hp q hq e
        obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
        obtain ⟨hu,hv,_⟩ := Finset.mem_offDiag.mp hq
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
        exact Prod.ext (hinj hx hu e₁) (hinj hy hv e₂)
      · rintro ⟨u,v⟩ hp
        obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
        obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hu
        obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hv
        refine ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy, ?_⟩, Prod.ext ex ey⟩
        exact fun e => hne (ex.symm.trans ((congrArg (relabel σ) e).trans ey))
      · intro p hp
        dsimp only
        rw [ih (h.step hp) (Nat.add_right_cancel ((Root.step_card h hp).trans hc)),
          relabel_step σ h hp]

/-- Relabelling before or after all mergers gives the same distribution,
including for tests sensitive to the canonical ordering of the children. -/
theorem pairEval_relabel (f : Tree → ℝ) (m : ℕ) :
    pairEval (f ∘ relabel σ) (Root.size m) (initial m) =
      pairEval f (Root.size (permute σ m)) (initial (permute σ m)) := by
  rw [eval_relabel σ _ _ (Root.initial_forest m) (Root.initial_card m), relabel_initial,
    permute_size]

end LocusQuartets.Kingman
