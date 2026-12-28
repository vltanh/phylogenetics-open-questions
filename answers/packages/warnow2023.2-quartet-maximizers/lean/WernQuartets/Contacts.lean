module
public import WernQuartets.Selector
public import WernQuartets.ContactDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

namespace Selector
variable {n s : ℕ} (S : Scaffold n s) (i : Fin S.count) {x a b c : Fin n}

lemma identify_block (h : Apart (via S i x) (via S i a) (via S i b) (via S i c))
    (hx : (via S i x).val < 2) :
    bottomSet (networkSupport S) x a b c = portBlock S i (via S i x) := by
  ext z
  have test (u v : Fin n) (xu : via S i x ≠ via S i u)
      (xv : via S i x ≠ via S i v) (uv : via S i u ≠ via S i v) :
      conflict (networkSupport S) x u v z ↔
        via S i x ≠ via S i z ∧ via S i u ≠ via S i z ∧ via S i v ≠ via S i z := by
    constructor
    · intro p
      have q := diff (at_center i p xu xv uv)
      exact ⟨q.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2⟩
    · rintro ⟨xz,uz,vz⟩
      have ap : Apart (via S i x) (via S i u) (via S i v) (via S i z) :=
        ⟨xu,xv,xz,uv,uz,vz⟩
      exact (conf S _ i ap).mpr ((conflict_description ap).mpr (.inl hx))
  obtain ⟨xa,xb,xc,ab,ac,bc⟩ := h
  simp only [bottomSet,portBlock,Set.mem_ofPred_eq,via_iff,test a b xa xb ab,
    test a c xa xc ac,test b c xb xc bc]
  grind

lemma block_pair {x y a b c d : Fin n}
    (p : panel (cycleSupport (S.size i)) (via S i x) (via S i y) (via S i a)
      (via S i b) (via S i c) (via S i d)) :
    bottomSet (networkSupport S) x a b c = portBlock S i (via S i x) ∧
    bottomSet (networkSupport S) y a b c = portBlock S i (via S i y) := by
  obtain ⟨_,hx,hy,_⟩ := LocalSelect.panel_info p
  exact ⟨identify_block S i (diff p.2.1) hx,identify_block S i (diff p.2.2.1) hy⟩

end Selector

open Selector in
theorem direct_contacts {n s : ℕ} (S : Scaffold n s) :
    selectedContacts (networkSupport S) = contactBlocks S := by
  ext p
  constructor
  · rintro ⟨x,y,a,b,c,d,p,rfl⟩
    obtain ⟨i,h⟩ := project_panel p
    obtain ⟨ne,hx,hy,_⟩ := LocalSelect.panel_info h
    obtain ⟨left,right⟩ := block_pair S i h
    exact ⟨i,_,_,ne,hx,hy,Prod.ext left right⟩
  · rintro ⟨i,u,v,ne,hu,hv,rfl⟩
    have len := S.large i
    let a : Fin (S.size i) := ⟨2,by omega⟩
    let b : Fin (S.size i) := ⟨3,by omega⟩
    let c : Fin (S.size i) := ⟨4,by omega⟩
    let d : Fin (S.size i) := ⟨5,by omega⟩
    have h : panel (cycleSupport (S.size i)) u v a b c d := by
      apply LocalSelect.panel_of ne hu hv
      all_goals simp [a,b,c,d,Apart]
    let f := sample S i
    have g : panel (cycleSupport (S.size i)) (via S i (f u)) (via S i (f v))
        (via S i (f a)) (via S i (f b)) (via S i (f c)) (via S i (f d)) := by
      simpa only [f,via_sample] using h
    obtain ⟨left,right⟩ := block_pair S i g
    refine ⟨f u,f v,f a,f b,f c,f d,lift_panel S _ i g,?_⟩
    rw [left,right]
    simp only [f,via_sample]

theorem joint_consistency {n s : ℕ} (S : Scaffold n s)
    (μ : ℕ → Set (Profile n) → ℝ) (mono : ∀ m, Monotone (μ m))
    (one : ∀ m, μ m Set.univ = 1)
    (exactInput : Tendsto (fun m => μ m {networkSupport S}) atTop (nhds 1)) :
    Tendsto (fun m => μ m {Q | selectProfile Q = geneticProfile S ∧
      selectedContacts Q = contactBlocks S}) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le exactInput
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · intro m
    apply mono m
    exact Set.singleton_subset_iff.mpr ⟨direct_recovery S,direct_contacts S⟩
  · intro m
    exact (mono m (Set.subset_univ _)).trans (one m).le

end WernQuartets
