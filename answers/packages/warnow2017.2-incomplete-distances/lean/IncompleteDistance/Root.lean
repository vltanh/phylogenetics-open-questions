module

public import IncompleteDistance.GraftMetric

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {C D S : Clade n} {g : ℝ} {x y z r : Fin n}

noncomputable def above (T : Tree n a) (S : Clade n) (r : Fin n) (g : ℝ) : Tree n a :=
  ⟨insert (insert r S) (insert {r} T.clades),fun C =>
   if C = insert r S then g else if C = {r} then 2*g else T.height C + g⟩

namespace Frame

theorem above_mem :
    C ∈ (above T S r g).clades ↔ C = insert r S ∨ C = {r} ∨ C ∈ T.clades := by
  simp [above]

theorem above_recovers (f : Frame T S g) (hr : r ∉ S) (C : Clade n) :
    C ∈ T.clades ↔ C ⊆ S ∧ C ∈ (above T S r g).clades := by
  refine ⟨fun h => ⟨(f.inside _ h).2,above_mem.mpr (.inr (.inr h))⟩,?_⟩
  rintro ⟨hs,hm⟩
  rcases above_mem.mp hm with rfl|rfl|h
  · exact False.elim (hr (hs (mem_insert_self _ _)))
  · exact False.elim (hr (hs (mem_singleton_self _)))
  · exact h

theorem above_h (f : Frame T S g) (hr : r ∉ S) (hc : C ∈ T.clades) :
    (above T S r g).height C = T.height C + g := by
  have h := f.fresh hr hc
  simp [above,show C ≠ insert r S from fun e => h (by rw [e]; simp),
    show C ≠ {r} from fun e => h (by rw [e]; simp)]

theorem above_r (f : Frame T S g) (hr : r ∉ S) : (above T S r g).height {r} = 2*g := by
  obtain ⟨i,hi⟩ := (f.inside _ f.root).1
  have ir := f.orig hr f.root hi
  have h : ({r} : Clade n) ≠ insert r S := by
    intro e
    have h' : i ∈ ({r} : Clade n) := e.symm ▸ (mem_insert_of_mem hi : i ∈ insert r S)
    exact ir (mem_singleton.mp h')
  simp [above,h]

theorem above_frame (f : Frame T S g) (hg : 0 < g) (hr : r ∉ S) (ha : r ≠ a) :
    Frame (above T S r g) (insert r S) g := by
  have inside (B : Clade n) (hb : B ∈ (above T S r g).clades) :
      B.Nonempty ∧ B ⊆ insert r S := by
    rcases above_mem.mp hb with rfl|rfl|h
    · simp
    · simp
    · exact ⟨(f.inside _ h).1,Subset.trans (f.inside _ h).2 (subset_insert _ _)⟩
  refine ⟨by simp [Ne.symm ha,f.away],by simp [above],?_,inside,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · simp [above]
    exact (f.above_recovers hr _).mp (f.tip _ h) |>.2
  · intro B hb K hk
    rcases above_mem.mp hb with rfl|rfl|h
    · exact .inr (.inl (inside _ hk).2)
    · rcases above_mem.mp hk with rfl|rfl|k
      · simp
      · simp
      · simp [f.fresh hr k]
    rcases above_mem.mp hk with rfl|rfl|k
    · exact .inl (inside _ hb).2
    · exact .inr (.inr (by simp [f.fresh hr h]))
    · exact f.nested _ h _ k
  · intro B hb nn
    rcases above_mem.mp hb with rfl|rfl|h
    · exact ⟨{r},by simp [above],S,by simp [above,f.root],by simp,by simp [hr]⟩
    · simp at nn
    obtain ⟨L,hL,R,hR,eq,dis⟩ := f.split _ h nn
    exact ⟨L,((f.above_recovers hr _).mp hL).2,R,((f.above_recovers hr _).mp hR).2,eq,dis⟩
  · intro B hb
    rcases above_mem.mp hb with rfl|rfl|h
    · simp [above]
    · rw [f.above_r hr]; linarith
    · rw [f.above_h hr h]; linarith [f.pos _ h]
  intro B hb K hk ss
  rcases above_mem.mp hk with rfl|rfl|k
  · rcases above_mem.mp hb with rfl|rfl|h
    · exact False.elim (ss.2 (Subset.rfl))
    · rw [f.above_r hr]; simp [above]; linarith
    · rw [f.above_h hr h]; simp [above,f.pos _ h]
  · have h := card_lt_card ss
    rw [card_singleton] at h
    exact False.elim ((not_le.mpr h) (card_pos.mpr (inside _ hb).1))
  · rcases above_mem.mp hb with rfl|rfl|h
    · exact False.elim (f.fresh hr k (ss.1 (mem_insert_self _ _)))
    · exact False.elim (f.fresh hr k (ss.1 (mem_singleton_self _)))
    rw [f.above_h hr k,f.above_h hr h]
    linarith [f.gap _ h _ k ss]

private theorem above_lca (f : Frame T S g) (hg : 0 < g) (hr : r ∉ S)
    (ha : r ≠ a) (hi : x ∈ S) (hj : y ∈ S) :
    (above T S r g).lca x y = T.lca x y := by
  obtain ⟨hc,h1,h2⟩ := f.ancestor hi hj
  apply (f.above_frame hg hr ha).lcaEq ((f.above_recovers hr _).mp hc).2 h1 h2
  intro B hb hu hv
  rcases above_mem.mp hb with rfl|rfl|h
  · exact Subset.trans (f.inside _ hc).2 (subset_insert _ _)
  · exact False.elim (f.orig hr f.root hi (mem_singleton.mp hu))
  · exact Tree.Valid.below h hu hv

theorem above_metric (f : Frame T S g) (hg : 0 < g) (hr : r ∉ S)
    (ha : r ≠ a) : Extends T (above T S r g) S a r g := by
  let U := above T S r g
  have aux (i : Fin n) (hi : i ∈ S) : U.distance r i = T.distance a i + g := by
    have ir := f.orig hr f.root hi
    have ia := f.neq hi
    have hr' : {r} ∈ U.clades := by simp [U,above]
    have hh : S ∈ U.clades := ((f.above_recovers hr _).mp f.root).2
    have he := (f.above_frame hg hr ha).lcaSpan hr' hh (by simp [above])
      (by simp [hr]) (mem_singleton_self r) hi
    simp [U,Tree.distance,Ne.symm ir,Ne.symm ia,ia,ha,he,f.above_h hr (f.tip _ hi),
      f.above_r hr]
    simp [above]
  have tip (i : Fin n) (hi : i ∈ insert r S) : U.distance a i = T.distance a (collapse a r i) + g + extra a r i g := by
    rcases mem_insert.mp hi with rfl|k
    · simp [U,Tree.distance,Ne.symm ha,f.above_r hr,collapse,extra]
      ring
    have ir := f.orig hr f.root k
    have ia := f.neq k
    simp [U,Tree.distance,Ne.symm ia,collapse,extra,ir,ia,f.above_h hr (f.tip _ k)]
  intro i hi j hj ne
  have har := Ne.symm ha
  by_cases ia : i = a
  · subst i
    rw [collapse_eq har,tip j (by grind)]
    simp [extra]
  by_cases ja : j = a
  · subst j
    rw [U.distance_symm,collapse_eq har,tip i (by grind),T.distance_symm]
    simp [extra]
    ring
  by_cases ir : i = r
  · subst i
    have s : j ∈ S := by grind
    rw [aux j s]
    simp [collapse,Ne.symm ne,extra,ja]
  by_cases jr : j = r
  · subst j
    have s : i ∈ S := by grind
    rw [U.distance_symm,aux i s,T.distance_symm]
    simp [collapse,ir,extra,ia]
  have si : i ∈ S := by grind
  have sj : j ∈ S := by grind
  simp [Tree.distance,ne,ia,ja,collapse,extra,ir,jr,f.above_lca hg hr ha si sj,
    f.above_h hr (f.tip _ si),f.above_h hr (f.tip _ sj),f.above_h hr (f.ancestor si sj).1]
  ring

end Frame

end IncompleteDistance
