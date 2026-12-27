module

public import ComparableLadder

open scoped Classical

public section

namespace ComparableLadderChallenge
open ComparableLadder ComparableLadder.Tree ComparableLadder.Net

theorem core_collision : R false emptyExtension = R true emptyExtension := by
  exact ComparableLadder.core_collision

theorem single_leaf_matching (s t : Slot) (e : ℕ) (he : 4 ≤ e) :
    R false (singletonExtension s e) = R true (singletonExtension t e) ↔
      matchSlot s = some t := by
  exact ComparableLadder.single_leaf_matching s t e he

theorem extension_classification (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset) :
    R false f = R true g ↔ Matches f g := by
  exact ComparableLadder.extension_classification f g hf hg sameLabels

theorem elongation_separates (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset)
    (stretch : f .vS ≠ [] ∨ f .sU ≠ []) :
    R false f ≠ R true g := by
  exact ComparableLadder.elongation_separates f g hf hg sameLabels stretch

theorem triples_determine (t u : Tree) (ht : t.leaves.Nodup)
    (hu : u.leaves.Nodup) (same : ∀ i, i ∈ t.leaves ↔ i ∈ u.leaves)
    (incl : ∀ x y z, x < y → z ≠ x → z ≠ y → t.displays x y z → u.displays x y z) :
    Iso t u := by
  exact ComparableLadder.Tree.triples_determine t u ht hu same incl

theorem reduces (N : Net) (H : N.normal) (x y : ℕ) (e : N.edge x y) :
    (∃ a b, N.Ordinary a b) ∨ (∃ a b W, N.Oriented a b W) := by
  exact ComparableLadder.Net.reduces N H x y e

theorem ordinary_iff (N : Net) (H : N.normal) (a b : ℕ) :
    N.Ordinary a b ↔ CleanPair N.X N.displays a b := by
  exact ComparableLadder.Net.ordinary_iff N H a b

theorem ladder_ascent (N : Net) (hN : N.normal)
    (b p r : ℕ) (e : N.pair p b r) (hr : N.retic r) :
    ∃ g u v d, N.ladder b u v ∧ N.pair g u d ∧ ¬ N.retic d := by
  exact ComparableLadder.ladder_ascent N hN b p r e hr

theorem ladder_reroute (N : Net) (hN : N.normal) (a b p r g d q t : ℕ)
    (hl : N.ladder b p r) (e : N.pair g p d) (eq : N.edge q r)
    (hgq : ¬ N.reaches g q) (hdt : ¬ N.reaches d t) (hgt : ¬ N.tree g t)
    (h : N.displays a b t) :
    ∃ v : ℕ, ∃ T : Set ℕ, N.path T N.root t ∧ N.path Tᶜ v a ∧ N.path Tᶜ v g := by
  exact ComparableLadder.ladder_reroute N hN a b p r g d q t hl e eq hgq hdt hgt h

theorem ladder_separation (N : Net) (hN : N.normal) (a b p r g d q z y : ℕ)
    (hl : N.ladder b p r) (e : N.pair g p d) (nd : ¬ N.retic d)
    (eq : N.edge q r) (hgq : ¬ N.reaches g q)
    (hra : N.reaches r a) (hda : ¬ N.reaches d a) (hdz : N.tree d z)
    (ha : a ∈ N.X) (hall : ∀ x ∈ N.X, x ≠ a → x ≠ b → N.displays a b x)
    (hyx : y ∈ N.X) (hya : y ≠ a) (hy : N.displays b z y) :
    N.displays a z y := by
  exact ComparableLadder.ladder_separation N hN a b p r g d q z y hl e nd eq hgq hra hda hdz ha hall hyx hya hy

theorem parent_is_retic (N : Net) (hN : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Candidate N.X N.displays a b W) (p : ℕ) (hp : N.edge p b) : N.retic p := by
  exact ComparableLadder.parent_is_retic N hN a b W h p hp

theorem side_recovery (X : Finset ℕ) (R : Triples) (a b : ℕ) (W : Finset ℕ)
    (D : Sides X R b) (h : Candidate X R a b W) :
    ∃ i, D.child i = a ∧ D.visible (!i) = W := by
  exact ComparableLadder.side_recovery X R a b W D h

theorem recognized (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Candidate N.X N.displays a b W) (r : ℕ) (he : N.edge r b) (hr : N.retic r) :
    N.Oriented a b W := by
  exact ComparableLadder.Net.recognized N H a b W h r he hr

theorem genuine (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (ho : N.Oriented a b W) : Candidate N.X N.displays a b W := by
  exact ComparableLadder.Net.genuine N H a b W ho

theorem oriented_iff (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ) :
    N.Oriented a b W ↔ Candidate N.X N.displays a b W := by
  exact ComparableLadder.Net.oriented_iff N H a b W

theorem peel_preserves (N : Net) (H : N.normal) (D : Set ℕ) (b : ℕ) (h : N.Peel D b) :
    (N.erase D b).normal ∧
    (∀ x y z, x ∉ D → y ∉ D → z ∉ D →
      ((N.erase D b).displays x y z ↔ N.displays x y z)) ∧
    ∀ v x, v ∉ D → x ∉ D → ((N.erase D b).visible v x ↔ N.visible v x) := by
  exact ComparableLadder.Net.peel_preserves N H D b h

theorem ordinary_deletion (N : Net) (H : N.normal) (a b p : ℕ) (T : N.Twig a b p)
    (hn : N.root ≠ p) : N.Peel (plain p b) b := by
  exact ComparableLadder.Net.ordinary_deletion N H a b p T hn

theorem oriented_deletion (N : Net) (H : N.normal) (a b p q r d : ℕ)
    (T : N.Tip a b p q r d) :
    N.Peel (forkDrop p q r b) b ∧
    (N.erase (forkDrop p q r b) b).zone d = N.zone q ∧
    (N.erase (forkDrop p q r b) b).Clear d := by
  exact ComparableLadder.Net.oriented_deletion N H a b p q r d T

theorem unique_head (N : Net) (H : N.normal) (p q : ℕ)
    (hp : N.Clear p) (hq : N.Clear q) (hv : (N.zone p).Nonempty)
    (he : N.zone p = N.zone q) : p = q := by
  exact ComparableLadder.Net.unique_head N H p q hp hq hv he

theorem reconstruction (N M : Net) (H : N.normal) (G : M.normal) (s : N.Same M) :
    N.LabelIso M := by
  exact ComparableLadder.Net.reconstruction N M H G s

theorem reconstruction_iff (N M : Net) (H : N.normal) (G : M.normal) :
    N.Same M ↔ N.LabelIso M := by
  exact ComparableLadder.Net.reconstruction_iff N M H G

theorem one_witness (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (c : ℕ) (hc : c ∈ W) :
    N.Oriented a b W ↔ Screen N.X N.displays a b W {c} := by
  exact ComparableLadder.Net.one_witness N H a b W c hc

theorem selected_iff (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (ho : N.Oriented a b W) (c : ℕ) :
    c ∈ W ↔ Selected N.X N.displays a b c := by
  exact ComparableLadder.Net.selected_iff N H a b W ho c

theorem display_terminal (N : Net) (x y z : ℕ) :
    (¬ N.displays x y x) ∧ (¬ N.displays x y y) ∧
      (N.displays x x z ↔ ¬ N.visible x z) := by
  exact ComparableLadder.Net.display_terminal N x y z

theorem display_paired_step (N : Net) (inc : ∀ u v, N.edge u v → N.rank u < N.rank v)
    (x y z : ℕ) (hy : N.rank y < N.rank x) (hz : N.rank z < N.rank x) :
    N.displays x y z ↔ ∃ i, N.edge i x ∧ N.displays i y z := by
  exact ComparableLadder.Net.display_paired_step N inc x y z hy hz

theorem display_excluded_step (N : Net) (inc : ∀ u v, N.edge u v → N.rank u < N.rank v)
    (x y z : ℕ) (hx : N.rank x < N.rank z) (hy : N.rank y < N.rank z) (nz : N.root ≠ z) :
    N.displays x y z ↔ ∃ i, N.edge i z ∧ N.displays x y i := by
  exact ComparableLadder.Net.display_excluded_step N inc x y z hx hy nz

end ComparableLadderChallenge
