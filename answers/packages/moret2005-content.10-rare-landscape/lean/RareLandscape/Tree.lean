module

public import RareLandscape.TreeColor

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

lemma tree_next (T : Tree X V) (u : V) (hu : u ∉ Set.range T.leaf) (w : V) :
    ∃ v, (u,v) ∈ T.arcs ∧ v ≠ w := by
  classical
  let z := (rootWalk T u).penultimate
  by_contra! h
  have hs : T.shape.neighborSet u ⊆ {z,w} := by
    intro v hv
    rcases arc_adj T (u := u) (v := v) hv with ha | ha
    · simp [h v ha]
    · exact Or.inl (arc_parent T ha)
  have hm := Set.ncard_le_ncard hs
  have hc : ({z,w} : Set V).ncard ≤ 2 := by
    by_cases hz : z = w
    · simp [hz]
    · simp [hz]
  rw [T.other_degree u hu] at hm
  omega

lemma tree_arcs (T : Tree X V) : T.arcs.Nonempty := by
  obtain ⟨v,hv,_⟩ := tree_next T T.root T.internal_root T.root
  exact ⟨_,hv⟩

lemma leaf_value [Fintype V] (T : Tree X V) (e : V × V) (η : V → S)
    (hη : ∀ f ∈ T.arcs.erase e, η f.1 = η f.2) (v : V) :
    ∃ x, η (T.leaf x) = η v := by
  classical
  obtain ⟨r,hr⟩ := tree_rank T
  let s := Finset.univ.filter fun w => η w = η v
  obtain ⟨u,hu,hm⟩ := exists_max_image s r ⟨v,by simp [s]⟩
  have he := (Finset.mem_filter.mp hu).2
  by_cases h : u ∈ Set.range T.leaf
  · obtain ⟨x,rfl⟩ := h
    exact ⟨x,he⟩
  obtain ⟨w,hw,hn⟩ := tree_next T u h e.2
  have h' : η u = η w := hη (u,w) (mem_erase.mpr
    ⟨fun eq => hn (congrArg Prod.snd eq),hw⟩)
  have hw' : w ∈ s := mem_filter.mpr ⟨mem_univ _,h'.symm.trans he⟩
  exact False.elim ((hr (u,w) hw).not_ge (hm w hw'))

lemma tree_leaves [Fintype V] (T : Tree X V) : Nonempty X := by
  obtain ⟨x,_⟩ := leaf_value T (T.root,T.root) (fun _ => true) (fun _ _ => rfl) T.root
  exact ⟨x⟩

lemma edge_leaves [Fintype V] (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) :
    (∃ x, IsBelow T e.2 x) ∧ ∃ x, ¬IsBelow T e.2 x := by
  obtain ⟨C,_,ha,hb,hc,hx⟩ := edge_coloring T e he
  obtain ⟨x,h⟩ := leaf_value T e C hc e.2
  obtain ⟨y,g⟩ := leaf_value T e C hc e.1
  refine ⟨⟨x,(hx x).mp (h.trans hb)⟩,⟨y,fun hy => ?_⟩⟩
  exact Bool.false_ne_true ((g.trans ha).symm.trans ((hx y).mpr hy))

def numFlips (T : Tree X V) (η : V → Bool) : ℕ :=
  ∑ f ∈ T.arcs, if η f.1 = η f.2 then 0 else 1

lemma flips_flat (T : Tree X V) (η : V → Bool) (h : numFlips T η = 0) :
    ∀ v, η v = η T.root := by
  apply tree_flat
  unfold numFlips at h
  intro f hf
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h f hf
  simpa using this

lemma cut_pos (T : Tree X V) (y : X → Bool) (hne : ∃ x z, y x ≠ y z)
    (hfeas : ∃ η : V → Bool, LeafMatch T y η) : 0 < CutCost T y := by
  obtain ⟨η,hη⟩ := hfeas
  let s := {v | ∃ σ : V → Bool, LeafMatch T y σ ∧ v = numFlips T σ}
  have hs : s.Nonempty := ⟨_,η,hη,rfl⟩
  obtain ⟨σ,hσ,heq⟩ := Nat.sInf_mem hs
  change 0 < sInf s
  rw [heq]
  by_contra! hz
  have he := flips_flat T σ (Nat.eq_zero_of_le_zero hz)
  obtain ⟨x,z,h⟩ := hne
  exact h (by rw [← hσ x,← hσ z,he _,he (T.leaf z)])

lemma edge_cut_one [Fintype S] [Fintype V] (P : Truth S X V) (e : V × V)
    (he : e ∈ P.topology.arcs) : EdgeCut P P.topology e = 1 := by
  classical
  let T := P.topology
  let side := fun x => decide (IsBelow T e.2 x)
  obtain ⟨C,_,ha,hb,hc,hx⟩ := edge_coloring T e he
  have hm : LeafMatch T side C := by
    intro x
    simp [side,← hx x]
  have hp : 0 < CutCost T side := by
    apply cut_pos _ _ _ ⟨C,hm⟩
    obtain ⟨⟨x,hx⟩,⟨z,hz⟩⟩ := edge_leaves T e he
    exact ⟨x,z,by simp [side,hx,hz]⟩
  have hc' : numFlips T C = 1 := by
    unfold numFlips
    rw [sum_eq_single_of_mem e he]
    · simp [ha,hb]
    · intro f hf hne
      simp [hc f (mem_erase.mpr ⟨hne,hf⟩)]
  change CutCost T side = 1
  exact le_antisymm (Nat.sInf_le ⟨C,hm,hc'.symm⟩) hp

end RareLandscapeProof
