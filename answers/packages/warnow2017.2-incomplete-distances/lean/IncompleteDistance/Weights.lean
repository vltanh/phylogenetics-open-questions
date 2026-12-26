module

public import IncompleteDistance.Anchor

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {E : Mask n} {D : Distance n} {g ε : ℝ} {x y z : Fin n}

private theorem perturb {C : Clade n} (v : T.Valid 0) (h : C ∈ T.clades) :
    ∃ U : Tree n a, U.Valid 0 ∧ U.clades = T.clades ∧
       T.height C ≠ U.height C ∧ ∀ B, B ≠ C → U.height B = T.height B := by
  classical
  let F := insert (0 : ℝ) ((T.clades.filter (fun B => C ⊂ B)).image T.height)
  have hc : 0 < T.height C := by
    by_cases he : C = rest a
    · exact he.symm ▸ v.2.1
    have hs : C ⊂ rest a := ⟨(v.mem h).2,fun q => he (Subset.antisymm (v.mem h).2 q)⟩
    exact lt_trans v.2.1 (v.depth h v.1 hs).1
  obtain ⟨r,hr,hm⟩ := exists_max_image F id ⟨0,mem_insert_self _ _⟩
  have hr0 : 0 ≤ r := hm 0 (mem_insert_self _ _)
  have hrC : r < T.height C := by
    rcases mem_insert.mp hr with e|k
    · exact e.symm ▸ hc
    obtain ⟨B,hB,rfl⟩ := mem_image.mp k
    exact (v.depth h (mem_filter.mp hB).1 (mem_filter.mp hB).2).1
  let t := (r + T.height C)/2
  let U : Tree n a := ⟨T.clades,fun B => if B = C then t else T.height B⟩
  have hc' : U.height C = t := by simp [U]
  have hu (B : Clade n) (e : B ≠ C) : U.height B = T.height B := by simp [U,e]
  have ht : t < T.height C := by unfold t; linarith
  refine ⟨U,?_,rfl,by rw [hc']; exact ht.ne',hu⟩
  refine ⟨v.1,?_,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,?_⟩
  · by_cases he : rest a = C
    · rw [he,hc']; unfold t; linarith
    rw [hu _ he]
    exact v.2.1
  intro B hb K hk ss
  suffices U.height K < U.height B by exact ⟨this,fun _ => sub_nonneg.mpr this.le⟩
  have lb : U.height K ≤ T.height K := by
    by_cases he : K = C
    · rw [he,hc']
      exact ht.le
    exact (hu _ he).le
  by_cases he : B = C
  · subst B
    have le : T.height K ≤ r := hm _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨hk,ss⟩)))
    rw [hc']
    unfold t
    linarith
  rw [hu _ he]
  exact lt_of_le_of_lt lb (v.depth hb hk ss).1

private theorem heights {U : Tree n a} (v : T.Valid 0) (cov : anchorCover E T)
    (he : U.clades = T.clades) (acc : noise E T.distance U.distance 0) :
    ∀ C ∈ T.clades, T.height C = U.height C := by
  intro C hc
  by_cases nn : 1 < C.card
  · obtain ⟨i,hi,j,hj,ne,o,eq⟩ := cov.2 C hc nn
    have ea := v.off hc hi
    have eb := v.off hc hj
    have h := similarity_bound cov.1 acc ea eb ne o
    have h' := similarity_bound cov.1 (show noise E T.distance T.distance 0 by
      intro p q _ _; simp) ea eb ne o
    have lca : U.lca i j = T.lca i j := by simp [Tree.lca,he]
    rw [lca,eq] at h
    rw [eq] at h'
    linarith [abs_le.mp h,abs_le.mp h']
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show C.card = 1 from
      le_antisymm (le_of_not_gt nn) (card_pos.mpr (v.mem hc).1))
  have ea := v.off hc (mem_singleton_self i)
  have h := acc a i (Ne.symm ea) (cov.1 i ea)
  simpa [Tree.distance, Ne.symm ea,sub_eq_zero] using h

theorem weightsEquiv (v : T.Valid 0) (seen : ∀ i ≠ a, observed E a i) :
    anchorCover E T ↔
    ∀ U : Tree n a, U.Valid 0 → U.clades = T.clades →
      noise E T.distance U.distance 0 →
        ∀ C ∈ T.clades, T.height C = U.height C := by
  refine ⟨fun cov _ _ h e => heights v cov h e,fun uniq => ⟨seen,?_⟩⟩
  intro C hc nn
  by_contra bad
  obtain ⟨U,w,he,ne,same⟩ := perturb v hc
  apply ne
  apply uniq U w he _ C hc
  intro i j d o
  have single (b : Fin n) : U.height {b} = T.height {b} := by
    apply same
    intro e
    rw [← e,card_singleton] at nn
    exact (lt_irrefl _ nn)
  by_cases ea : i = a
  · simp [Tree.distance,ea,single]
  by_cases eb : j = a
  · simp [Tree.distance,eb,ea,single]
  have diff : T.lca i j ≠ C := by
    intro h
    obtain ⟨_,hi,hj⟩ := v.ancestor ea eb
    rw [h] at hi hj
    exact bad ⟨i,hi,j,hj,d,o,h⟩
  have lca : U.lca i j = T.lca i j := by simp [Tree.lca,he]
  simp [Tree.distance,d,ea,eb,single,lca,same _ diff]

end IncompleteDistance
