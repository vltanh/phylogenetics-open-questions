module

public import ComparableLadder.StepDefs

open scoped Classical

public section

namespace ComparableLadderChallenge
open ComparableLadder ComparableLadder.Tree ComparableLadder.Net

theorem core_collision : R false emptyExtension = R true emptyExtension := by
  sorry

theorem single_leaf_matching (s t : Slot) (e : ℕ) (he : 4 ≤ e) :
    R false (singletonExtension s e) = R true (singletonExtension t e) ↔
      matchSlot s = some t := by
  sorry

theorem extension_classification (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset) :
    R false f = R true g ↔ Matches f g := by
  sorry

theorem elongation_separates (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset)
    (stretch : f .vS ≠ [] ∨ f .sU ≠ []) :
    R false f ≠ R true g := by
  sorry

theorem triples_determine (t u : Tree) (ht : t.leaves.Nodup)
    (hu : u.leaves.Nodup) (same : ∀ i, i ∈ t.leaves ↔ i ∈ u.leaves)
    (incl : ∀ x y z, x < y → z ≠ x → z ≠ y → t.displays x y z → u.displays x y z) :
    Iso t u := by
  sorry

theorem reduces (N : Net) (H : N.normal) (x y : ℕ) (e : N.edge x y) :
    (∃ a b, N.Ordinary a b) ∨ (∃ a b W, N.Oriented a b W) := by
  sorry

theorem ordinary_iff (N : Net) (H : N.normal) (a b : ℕ) :
    N.Ordinary a b ↔ CleanPair N.X N.displays a b := by
  sorry

theorem ladder_ascent (N : Net) (hN : N.normal)
    (b p r : ℕ) (e : N.pair p b r) (hr : N.retic r) :
    ∃ g u v d, N.ladder b u v ∧ N.pair g u d ∧ ¬ N.retic d := by
  sorry

theorem ladder_reroute (N : Net) (hN : N.normal) (a b p r g d q t : ℕ)
    (hl : N.ladder b p r) (e : N.pair g p d) (eq : N.edge q r)
    (hgq : ¬ N.reaches g q) (hdt : ¬ N.reaches d t) (hgt : ¬ N.tree g t)
    (h : N.displays a b t) :
    ∃ v : ℕ, ∃ T : Set ℕ, N.path T N.root t ∧ N.path Tᶜ v a ∧ N.path Tᶜ v g := by
  sorry

theorem ladder_separation (N : Net) (hN : N.normal) (a b p r g d q z y : ℕ)
    (hl : N.ladder b p r) (e : N.pair g p d) (nd : ¬ N.retic d)
    (eq : N.edge q r) (hgq : ¬ N.reaches g q)
    (hra : N.reaches r a) (hda : ¬ N.reaches d a) (hdz : N.tree d z)
    (ha : a ∈ N.X) (hall : ∀ x ∈ N.X, x ≠ a → x ≠ b → N.displays a b x)
    (hyx : y ∈ N.X) (hya : y ≠ a) (hy : N.displays b z y) :
    N.displays a z y := by
  sorry

theorem parent_is_retic (N : Net) (hN : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Candidate N.X N.displays a b W) (p : ℕ) (hp : N.edge p b) : N.retic p := by
  sorry

theorem side_recovery (X : Finset ℕ) (R : Triples) (a b : ℕ) (W : Finset ℕ)
    (D : Sides X R b) (h : Candidate X R a b W) :
    ∃ i, D.child i = a ∧ D.visible (!i) = W := by
  sorry

theorem recognized (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Candidate N.X N.displays a b W) (r : ℕ) (he : N.edge r b) (hr : N.retic r) :
    N.Oriented a b W := by
  sorry

theorem genuine (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (ho : N.Oriented a b W) : Candidate N.X N.displays a b W := by
  sorry

theorem oriented_iff (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ) :
    N.Oriented a b W ↔ Candidate N.X N.displays a b W := by
  sorry

theorem peel_preserves (N : Net) (H : N.normal) (D : Set ℕ) (b : ℕ) (h : N.Peel D b) :
    (N.erase D b).normal ∧
    (∀ x y z, x ∉ D → y ∉ D → z ∉ D →
      ((N.erase D b).displays x y z ↔ N.displays x y z)) ∧
    ∀ v x, v ∉ D → x ∉ D → ((N.erase D b).visible v x ↔ N.visible v x) := by
  sorry

theorem ordinary_deletion (N : Net) (H : N.normal) (a b p : ℕ) (T : N.Twig a b p)
    (hn : N.root ≠ p) : N.Peel (plain p b) b := by
  sorry

theorem oriented_deletion (N : Net) (H : N.normal) (a b p q r d : ℕ)
    (T : N.Tip a b p q r d) :
    N.Peel (forkDrop p q r b) b ∧
    (N.erase (forkDrop p q r b) b).zone d = N.zone q ∧
    (N.erase (forkDrop p q r b) b).Clear d := by
  sorry

theorem unique_head (N : Net) (H : N.normal) (p q : ℕ)
    (hp : N.Clear p) (hq : N.Clear q) (hv : (N.zone p).Nonempty)
    (he : N.zone p = N.zone q) : p = q := by
  sorry

theorem reconstruction (N M : Net) (H : N.normal) (G : M.normal) (s : N.Same M) :
    N.LabelIso M := by
  sorry

theorem reconstruction_iff (N M : Net) (H : N.normal) (G : M.normal) :
    N.Same M ↔ N.LabelIso M := by
  sorry

theorem one_witness (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (c : ℕ) (hc : c ∈ W) :
    N.Oriented a b W ↔ Screen N.X N.displays a b W {c} := by
  sorry

theorem selected_iff (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (ho : N.Oriented a b W) (c : ℕ) :
    c ∈ W ↔ Selected N.X N.displays a b c := by
  sorry

theorem display_terminal (N : Net) (x y z : ℕ) :
    (¬ N.displays x y x) ∧ (¬ N.displays x y y) ∧
      (N.displays x x z ↔ ¬ N.visible x z) := by
  sorry

theorem display_paired_step (N : Net) (inc : ∀ u v, N.edge u v → N.rank u < N.rank v)
    (x y z : ℕ) (hy : N.rank y < N.rank x) (hz : N.rank z < N.rank x) :
    N.displays x y z ↔ ∃ i, N.edge i x ∧ N.displays i y z := by
  sorry

theorem display_excluded_step (N : Net) (inc : ∀ u v, N.edge u v → N.rank u < N.rank v)
    (x y z : ℕ) (hx : N.rank x < N.rank z) (hy : N.rank y < N.rank z) (nz : N.root ≠ z) :
    N.displays x y z ↔ ∃ i, N.edge i z ∧ N.displays x y i := by
  sorry

end ComparableLadderChallenge
