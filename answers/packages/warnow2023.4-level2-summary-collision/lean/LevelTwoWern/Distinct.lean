module
public import LevelTwoWern.Validity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

private lemma graftOne_contacts (N : Network) (l z : ℕ) :
    (graftOne N l z).contacts = N.contacts := rfl

private lemma graft_link (N : Network) (hn : N = firstNet ∨ N = secondNet)
    (k : ℕ) {x : ℕ} (hx : x < 17) (hp : x ≠ 9) (hx0 : x ≠ 0) (y : ℕ) :
    RawAdj (graft N k) x y ↔ RawAdj N x y := by
  have ind (j : ℕ) : (x,0) ∉ (graft N j).genetic ∧
      (∀ w, RawAdj (graft N j) x w ↔ RawAdj N x w) := by
    induction j with
    | zero =>
      refine ⟨?_,fun _ => Iff.rfl⟩
      rcases hn with rfl|rfl <;> simp [graft,firstNet,secondNet,exchange,hp]
    | succ j ih =>
      rw [graft]
      have p : x ≠ 18+2*j := by omega
      have q : x ≠ 17+2*j := by omega
      refine ⟨by simp [graft_arc,p,ih.1],?_⟩
      intro w
      rw [← ih.2 w]
      by_cases hw : w = 0
      · subst w
        simp [RawAdj,graftOne_contacts,graft_arc,p,q,hx0,ih.1]
      · simp [RawAdj,graftOne_contacts,graft_arc,p,q,hx0,ih.1,hw]
  exact (ind k).2 y

private lemma graft_root (N : Network) (k : ℕ) : (graft N k).root = N.root := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private lemma graft_edge (N : Network) (hn : N = firstNet ∨ N = secondNet)
    (k : ℕ) {x : ℕ} (hx : x < 17) (hp : x ≠ 9) (hx0 : x ≠ 0) (y : ℕ) :
    UAdj (graft N k) x y ↔ UAdj N x y := by
  have v := (graft_valid N hn 0).1
  change Valid N at v
  have root : N.root = 16 := by rcases hn with rfl|rfl <;> rfl
  have old : N.vertices = range 17 := by rcases hn with rfl|rfl <;> rfl
  have nr {z w : ℕ} (h : RawAdj N z w) : w ∈ N.vertices := by
    rcases h with h|h
    · exact (v.2.2.1 _ h).2.1
    · exact (v.2.2.1 _ h).1
  unfold UAdj
  rw [graft_root, graft_link _ hn _ hx hp hx0, graft_link _ hn _ hx hp hx0,
    graft_link _ hn _ (show N.root < 17 by omega) (by omega) (by omega),
    (graft_valid N hn k).2]
  simp only [mem_erase,mem_range]
  constructor
  · rintro ⟨⟨u,_⟩,⟨w,_⟩,e,r⟩
    refine ⟨⟨u,by rwa [old,mem_range]⟩,⟨w,?_⟩,e,r⟩
    exact r.elim nr fun a => nr a.2
  · rw [old]
    simp only [mem_range]
    rintro ⟨⟨u,_⟩,⟨w,b⟩,e,r⟩
    exact ⟨⟨u,by omega⟩,⟨w,by omega⟩,e,r⟩


private lemma tip_one (x : ℕ) (e : UAdj secondNet 1 x) : x = 14 := by
  suffices ∀ u ∈ secondNet.vertices.erase secondNet.root, UAdj secondNet 1 u → u = 14 from
    this x e.2.1 e
  unfold UAdj RawAdj
  decide +kernel

private lemma tip_three (x : ℕ) (e : UAdj secondNet 3 x) : x = 12 := by
  suffices ∀ u ∈ secondNet.vertices.erase secondNet.root, UAdj secondNet 3 u → u = 12 from
    this x e.2.1 e
  unfold UAdj RawAdj
  decide +kernel

private lemma far (x : ℕ) (e : UAdj secondNet 14 x) : ¬ UAdj secondNet 12 x := by
  suffices ∀ u ∈ secondNet.vertices.erase secondNet.root,
      UAdj secondNet 14 u → ¬ UAdj secondNet 12 u from this x e.2.1 e
  unfold UAdj RawAdj
  decide +kernel

theorem graft_distinct (k : ℕ) :
    ¬ UnrootedIso (graft firstNet k) (graft secondNet k) := by
  rintro ⟨_,f,_,fix,adj⟩
  have preserve {x y : ℕ} (hx : x < 17) (hp : x ≠ 9) (hx0 : x ≠ 0)
      (e : UAdj firstNet x y) : UAdj (graft secondNet k) (f x) (f y) := by
    have r := (graft_edge firstNet (.inl rfl) k hx hp hx0 y).mpr e
    exact (adj _ r.1 _ r.2.1).mp r
  have u := @preserve 1 10 (by decide) (by decide) (by decide)
    (by unfold UAdj RawAdj; decide +kernel)
  have w := @preserve 3 12 (by decide) (by decide) (by decide)
    (by unfold UAdj RawAdj; decide +kernel)
  rw [fix 1 (by rw [graft_leaves]; exact mem_union_left _ (by decide)),
    graft_edge secondNet (.inr rfl) k (by decide) (by decide) (by decide)] at u
  rw [fix 3 (by rw [graft_leaves]; exact mem_union_left _ (by decide)),
    graft_edge secondNet (.inr rfl) k (by decide) (by decide) (by decide)] at w
  have e := @preserve 10 11 (by decide) (by decide) (by decide)
    (by unfold UAdj RawAdj; decide +kernel)
  have g := @preserve 12 11 (by decide) (by decide) (by decide)
    (by unfold UAdj RawAdj; decide +kernel)
  rw [tip_one _ u, graft_edge secondNet (.inr rfl) k (by decide) (by decide) (by decide)] at e
  rw [tip_three _ w, graft_edge secondNet (.inr rfl) k (by decide) (by decide) (by decide)] at g
  exact far _ e g

end LevelTwoWern
