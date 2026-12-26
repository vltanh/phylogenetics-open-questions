module
public import LevelTwoWern.Template
public import LevelTwoWern.Moore
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

lemma ThreeArms.positions {N : Network} {B : Finset ℕ} (T : ThreeArms N B) :
    Function.Injective T.pos ∧ univ.image T.pos = B := by
  have enum : List.ofFn T.pos = [T.u,T.v,T.a,T.x,T.b,T.y,T.c,T.z] := by
    simp [List.ofFn_succ,ThreeArms.pos]
  have image : univ.image T.pos = B := by
    ext x
    conv_rhs => rw [← T.nodes, List.mem_toFinset]
    simp only [mem_image,mem_univ, true_and]
    rw [←List.mem_ofFn,enum]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  have size : B.card = 8 := by
    rw [← T.nodes, List.toFinset_card_of_nodup T.nodup]
    rfl
  refine ⟨?_,image⟩
  rw [← Set.injOn_univ,← Finset.coe_univ,← Finset.card_image_iff,image,size]
  simp

lemma ThreeArms.step {N : Network} {B : Finset ℕ} (T : ThreeArms N B) :
    ∀ i, ∀ j ∈ template i, UAdj N (T.pos i) (T.pos j) := by
  intro i
  fin_cases i <;> simp [template]
  · exact ⟨T.ua,T.ub,T.uc⟩
  · exact ⟨T.xv.symm,T.yv.symm,T.zv.symm⟩
  · exact ⟨T.ua.symm,T.ax⟩
  · exact ⟨T.ax.symm,T.xv⟩
  · exact ⟨T.ub.symm,T.by'⟩
  · exact ⟨T.by'.symm,T.yv⟩
  · exact ⟨T.uc.symm,T.cz⟩
  · exact ⟨T.cz.symm,T.zv⟩

lemma ThreeArms.neighbor_eq {N : Network} {B : Finset ℕ} (T : ThreeArms N B)
    (bound : (Edges N B).card ≤ 9) (i : Fin 8) :
    (template i).image T.pos = neighbors N B (T.pos i) := by
  obtain ⟨inj,im⟩ := T.positions
  have sub (k : Fin 8) : (template k).image T.pos ⊆ neighbors N B (T.pos k) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    refine mem_neighbors.mpr ⟨?_,T.step _ _ hj⟩
    exact im.subset (mem_image_of_mem _ (mem_univ _))
  have req : ∑ k, ((template k).image T.pos).card = 18 := by
    simp_rw [fun k => card_image_of_injective (template k) inj]
    decide +kernel
  have tot : ∑ k, (neighbors N B (T.pos k)).card = 2 * (Edges N B).card := by
    calc
      _ = ∑ a ∈ univ.image T.pos, (neighbors N B a).card := (sum_image inj.injOn).symm
      _ = _ := by rw [im,handshake]
  have each := fun k (_ : k ∈ univ) => card_le_card (sub k)
  have equal := (sum_eq_sum_iff_of_le each).mp
    (le_antisymm (sum_le_sum each) (by rw [tot,req]; omega))
  exact eq_of_subset_of_card_le (sub i) (equal i (mem_univ i)).ge

theorem arm_adjacency (N : Network) (B : Finset ℕ) (T : ThreeArms N B)
    (bound : (Edges N B).card ≤ 9) :
    Function.Injective T.pos ∧ univ.image T.pos = B ∧
    ∀ i j, UAdj N (T.pos i) (T.pos j) ↔ j ∈ template i := by
  obtain ⟨inj,im⟩ := T.positions
  refine ⟨inj,im,?_⟩
  intro i j
  refine ⟨?_,T.step i j⟩
  intro edge
  have mem : T.pos j ∈ neighbors N B (T.pos i) := by
    refine mem_neighbors.mpr ⟨?_,edge⟩
    exact im.subset (mem_image_of_mem _ (mem_univ _))
  rw [← T.neighbor_eq bound i,mem_image] at mem
  obtain ⟨k,hk,eq⟩ := mem
  exact inj eq ▸ hk

theorem normalized_core (N : Network) (B : Finset ℕ) (girth : GirthSix N)
    (size : B.card = 8) (edges : (Edges N B).card = 9) :
    ∃ pos : Fin 8 → ℕ, Function.Injective pos ∧ univ.image pos = B ∧
      ∀ i j, UAdj N (pos i) (pos j) ↔ j ∈ template i := by
  obtain ⟨T⟩ := core_eight N B girth (by omega) size
  exact ⟨T.pos,arm_adjacency N B T edges.le⟩

end LevelTwoWern
