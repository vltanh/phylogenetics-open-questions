module

public import WidthExtrema.Defs
import all WidthExtrema.Defs

public noncomputable section
namespace WidthExtrema
open scoped BigOperators

variable {h : ℕ} {w : W h}

theorem children_relabelled (f : Maps w) (p : Relabellings w) (i : Fin h)
    (x : Fin (w i.castSucc)) :
    childrenAt (relabelMaps f p) i (p i.castSucc x) = childrenAt f i x := by
  unfold childrenAt
  symm
  apply Finset.card_bij (fun y _ => p i.succ y)
  · intro y hy
    simpa [relabelMaps] using hy
  · intro a _ b _ he
    exact (p i.succ).injective he
  · intro z hz
    refine ⟨(p i.succ).symm z, ?_, by simp⟩
    simpa [relabelMaps] using hz

theorem mapLeaves_relabelled (f : Maps w) (p : Relabellings w) :
    mapLeaves (relabelMaps f p) = mapLeaves f := by
  unfold mapLeaves
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.card_bij (fun x _ => p i.castSucc x)
  · intro y hy
    simpa [children_relabelled] using hy
  · intro a _ b _ he
    exact (p i.castSucc).injective he
  · intro z hz
    refine ⟨(p i.castSucc).symm z, ?_, by simp⟩
    have he := children_relabelled f p i ((p i.castSucc).symm z)
    rw [Equiv.apply_symm_apply] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm.trans (Finset.mem_filter.mp hz).2⟩

theorem eligible_relabelled (n : ℕ) (f : Maps w) (p : Relabellings w) :
    eligible n (relabelMaps f p) ↔ eligible n f := by
  unfold eligible
  rw [mapLeaves_relabelled]
  constructor
  · rintro ⟨hcount, hnone⟩
    refine ⟨hcount, fun i x => ?_⟩
    simpa only [children_relabelled] using hnone i (p i.castSucc x)
  · rintro ⟨hcount, hnone⟩
    refine ⟨hcount, fun i z => ?_⟩
    obtain ⟨x,rfl⟩ := (p i.castSucc).surjective z
    rw [children_relabelled]
    exact hnone i x

theorem eligible_on_orbit (n : ℕ) {f g : Maps w} (hg : g ∈ orbit f) :
    eligible n g ↔ eligible n f := by
  classical
  unfold orbit at hg
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hg
  apply eligible_relabelled

end WidthExtrema
