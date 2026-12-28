module
public import StackOrientation.Blend
@[expose] public noncomputable section
namespace StackOrientation
open Finset

def options (H : Graph) (r v : ℕ) :=
  if v = r then powersetCard 0 (adj H v)
  else powersetCard 1 (adj H v) ∪ powersetCard 2 (adj H v)

theorem annotate {s : State} (n : (order s).Nodup) :
    (order s).map (fun v => (v,predSet s v)) = s := by
  rw [order,List.map_map]
  conv => rhs; rw [←List.map_id s]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext rfl (pred_lookup n ha)

theorem state_bound {G : Graph} {e : Arc} {r : ℕ} (hG : Binary G)
    (he : e ∈ G.edges) (hr : r ∉ G.vertices) (B : Finset ℕ)
    (hB : B ⊆ (split G e r).vertices) :
    {s : State | Fits (split G e r) r B s}.Finite ∧
    {s : State | Fits (split G e r) r B s}.ncard ≤ B.card.factorial * 6^B.card := by
  classical
  let H := split G e r
  let D := B.toList.permutations.toFinset
  let E := B.pi (fun v => options H r v)
  let F := fun s => (order s,fun (v) (_ : v ∈ B) => predSet s v)
  let X := {s | Fits H r B s}
  have map : Set.MapsTo F X (↑(D ×ˢ E) : Set _) := by
    intro s hs
    obtain ⟨n,eq,h⟩ := hs
    apply mem_product.mpr
    constructor
    · apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      apply (List.perm_ext_iff_of_nodup n B.nodup_toList).mpr
      intro v
      rw [←List.mem_toFinset,eq,mem_toList]
    apply mem_pi.mpr
    intro v hv
    obtain ⟨p,a,_⟩ := h _ hv
    simp only [F,options]
    unfold allowed at a
    split_ifs at a ⊢ <;> simp_all only [mem_union,mem_powersetCard,true_and]
    tauto
  have inj : Set.InjOn F X := by
    intro s hs t ht e
    obtain ⟨sn,se,_⟩ := hs
    obtain ⟨tn,_,_⟩ := ht
    have eq : order s = order t := congrArg Prod.fst e
    have k : (order s).map (fun v => (v,predSet s v)) =
        (order s).map (fun v => (v,predSet t v)) := by
      apply List.map_congr_left
      intro v hv
      have g : v ∈ B := se ▸ List.mem_toFinset.mpr hv
      exact Prod.ext rfl (congrFun (congrFun (congrArg Prod.snd e) v) g)
    rw [annotate sn,eq,annotate tn] at k
    exact k
  have ord : D.card ≤ B.card.factorial :=
    (List.toFinset_card_le _).trans (by simp [List.length_permutations])
  have size (v) (hv : v ∈ B) : (options H r v).card ≤ 6 := by
    unfold options
    split
    · simp
    next ne =>
      apply (card_union_le ..).trans
      rw [card_powersetCard,card_powersetCard]
      have deg := split_sizes hG he hr (hB hv)
      rw [ite_eq_right ne] at deg
      unfold H
      rcases deg with d|d <;> rw [d] <;> decide
  have nd : E.card ≤ 6 ^ B.card := by
    unfold E
    rw [card_pi]
    exact (prod_le_prod size).trans (by simp)
  have ft := (D ×ˢ E).finite_toSet
  refine ⟨Set.Finite.of_injOn map inj ft,(Set.ncard_le_ncard_of_injOn F map inj ft).trans ?_⟩
  rw [Set.ncard_coe_finset,card_product]
  exact Nat.mul_le_mul ord nd

end StackOrientation
