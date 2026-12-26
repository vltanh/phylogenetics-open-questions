import MinSGTGap.Trees

namespace MinSGTGap
variable {A : Type*} [DecidableEq A]

theorem displays_fork_swap (l r : Tree A) (a b c : A) :
    Displays (.fork l r) a b c ↔ Displays (.fork r l) a b c := by
  constructor <;> rintro ⟨u,hu,ha,hb,hc⟩
  · rcases hu with rfl | hu | hu
    · exact ⟨.fork r l,Or.inl rfl,by simpa [leaves,Finset.union_comm] using ha,
        by simpa [leaves,Finset.union_comm] using hb,
        by simpa [leaves,Finset.union_comm] using hc⟩
    · exact ⟨u,Or.inr (Or.inr hu),ha,hb,hc⟩
    · exact ⟨u,Or.inr (Or.inl hu),ha,hb,hc⟩
  · rcases hu with rfl | hu | hu
    · exact ⟨.fork l r,Or.inl rfl,by simpa [leaves,Finset.union_comm] using ha,
        by simpa [leaves,Finset.union_comm] using hb,
        by simpa [leaves,Finset.union_comm] using hc⟩
    · exact ⟨u,Or.inr (Or.inr hu),ha,hb,hc⟩
    · exact ⟨u,Or.inr (Or.inl hu),ha,hb,hc⟩

theorem anchor_oriented {l r : Tree A} {old dummy : Finset A} {a₀ z₀ : A}
    (hv : Valid (.fork l r)) (hfull : leaves (.fork l r) = old ∪ dummy)
    (ha : a₀ ∈ leaves l) (hz : z₀ ∈ leaves r)
    (haold : a₀ ∈ old) (hzdummy : z₀ ∈ dummy)
    (hanc : Anchors (.fork l r) old dummy a₀ z₀) :
    leaves l = old ∧ leaves r = dummy := by
  have hatotal : a₀ ∈ leaves (.fork l r) := Finset.mem_union.mpr (Or.inl ha)
  have hztotal : z₀ ∈ leaves (.fork l r) := Finset.mem_union.mpr (Or.inr hz)
  have hold : old ⊆ leaves l := by
    intro a ham
    by_cases heq : a = a₀
    · simpa [heq] using ha
    · have hall : a ∈ leaves (.fork l r) := by rw [hfull]; exact Finset.mem_union.mpr (Or.inl ham)
      rcases Finset.mem_union.mp hall with hl | hr
      · exact hl
      · exact False.elim (no_crossing_triple hv ha hr hztotal (hanc.1 a ham heq))
  have hdummy : dummy ⊆ leaves r := by
    intro z hzm
    by_cases heq : z = z₀
    · simpa [heq] using hz
    · have hall : z ∈ leaves (.fork l r) := by rw [hfull]; exact Finset.mem_union.mpr (Or.inr hzm)
      rcases Finset.mem_union.mp hall with hl | hr
      · exact False.elim (no_crossing_triple hv hl hz hatotal
          (displays_swap.mp (hanc.2 z hzm heq)))
      · exact hr
  constructor
  · apply Finset.Subset.antisymm _ hold
    intro a hal
    have hall : a ∈ old ∪ dummy := by rw [← hfull]; exact Finset.mem_union.mpr (Or.inl hal)
    rcases Finset.mem_union.mp hall with ho | hd
    · exact ho
    · exact False.elim ((Finset.disjoint_left.mp hv.2.2) hal (hdummy hd))
  · apply Finset.Subset.antisymm _ hdummy
    intro z hzr
    have hall : z ∈ old ∪ dummy := by rw [← hfull]; exact Finset.mem_union.mpr (Or.inr hzr)
    rcases Finset.mem_union.mp hall with ho | hd
    · exact False.elim ((Finset.disjoint_left.mp hv.2.2) (hold ho) hzr)
    · exact hd

theorem anchor_separation {l r : Tree A} {old dummy : Finset A} {a₀ z₀ : A}
    (hv : Valid (.fork l r)) (hfull : leaves (.fork l r) = old ∪ dummy)
    (ha : a₀ ∈ leaves l) (haold : a₀ ∈ old) (hzdummy : z₀ ∈ dummy)
    (hanc : Anchors (.fork l r) old dummy a₀ z₀) : z₀ ∈ leaves r := by
  have hzall : z₀ ∈ leaves (.fork l r) := by rw [hfull]; exact Finset.mem_union.mpr (Or.inr hzdummy)
  rcases Finset.mem_union.mp hzall with hzl | hzr
  · rcases leaves_nonempty r with ⟨x,hx⟩
    have hxall : x ∈ old ∪ dummy := by rw [← hfull]; exact Finset.mem_union.mpr (Or.inr hx)
    have hxa : x ≠ a₀ := by
      intro heq; subst x; exact (Finset.disjoint_left.mp hv.2.2) ha hx
    have hxz : x ≠ z₀ := by
      intro heq; subst x; exact (Finset.disjoint_left.mp hv.2.2) hzl hx
    rcases Finset.mem_union.mp hxall with hxo | hxd
    · exact False.elim (no_crossing_triple hv ha hx hzall (hanc.1 x hxo hxa))
    · have haall : a₀ ∈ leaves (.fork l r) := Finset.mem_union.mpr (Or.inl ha)
      exact False.elim (no_crossing_triple hv hzl hx haall (hanc.2 x hxd hxz))
  · exact hzr

/-- A linear number of rooted triples forces the exact old/dummy root split.
The proof rules out arbitrary mergers; it does not presume a normal form. -/
theorem anchors_iff_rootSplit (t : Tree A) (old dummy : Finset A) (a₀ z₀ : A)
    (hv : Valid t) (hfull : leaves t = old ∪ dummy) (hdis : Disjoint old dummy)
    (ha : a₀ ∈ old) (hz : z₀ ∈ dummy) :
    Anchors t old dummy a₀ z₀ ↔ RootSplit t old dummy := by
  constructor
  · intro hanc
    cases t with
    | leaf x =>
      have hax : a₀ = x := by
        have : a₀ ∈ leaves (.leaf x) := by rw [hfull]; exact Finset.mem_union.mpr (Or.inl ha)
        simpa [leaves] using this
      have hzx : z₀ = x := by
        have : z₀ ∈ leaves (.leaf x) := by rw [hfull]; exact Finset.mem_union.mpr (Or.inr hz)
        simpa [leaves] using this
      have haz : a₀ = z₀ := hax.trans hzx.symm
      exact False.elim ((Finset.disjoint_left.mp hdis) ha (haz.symm ▸ hz))
    | fork l r =>
      have hatotal : a₀ ∈ leaves (.fork l r) := by rw [hfull]; exact Finset.mem_union.mpr (Or.inl ha)
      rcases Finset.mem_union.mp hatotal with hal | har
      · have hzr := anchor_separation hv hfull hal ha hz hanc
        exact ⟨l,r,rfl,Or.inl (anchor_oriented hv hfull hal hzr ha hz hanc)⟩
      · have hv' : Valid (.fork r l) := ⟨hv.2.1,hv.1,hv.2.2.symm⟩
        have hfull' : leaves (.fork r l) = old ∪ dummy := by
          simpa [leaves,Finset.union_comm] using hfull
        have hanc' : Anchors (.fork r l) old dummy a₀ z₀ :=
          ⟨fun a hm he => (displays_fork_swap l r a₀ a z₀).mp (hanc.1 a hm he),
           fun z hm he => (displays_fork_swap l r z₀ z a₀).mp (hanc.2 z hm he)⟩
        have hzl := anchor_separation hv' hfull' har ha hz hanc'
        have heq := anchor_oriented hv' hfull' har hzl ha hz hanc'
        exact ⟨l,r,rfl,Or.inr ⟨heq.2,heq.1⟩⟩
  · rintro ⟨l,r,rfl,hshape⟩
    rcases hshape with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · constructor
      · intro a ham _
        exact ⟨l,Or.inr (Or.inl (subtree_refl l)),by simpa [hl] using ha,
          by simpa [hl] using ham,by rw [hl]; exact fun hzold => (Finset.disjoint_left.mp hdis) hzold hz⟩
      · intro z hzm _
        exact ⟨r,Or.inr (Or.inr (subtree_refl r)),by simpa [hr] using hz,
          by simpa [hr] using hzm,by rw [hr]; exact fun had => (Finset.disjoint_left.mp hdis) ha had⟩
    · constructor
      · intro a ham _
        exact ⟨r,Or.inr (Or.inr (subtree_refl r)),by simpa [hr] using ha,
          by simpa [hr] using ham,by rw [hr]; exact fun hzold => (Finset.disjoint_left.mp hdis) hzold hz⟩
      · intro z hzm _
        exact ⟨l,Or.inr (Or.inl (subtree_refl l)),by simpa [hl] using hz,
          by simpa [hl] using hzm,by rw [hl]; exact fun had => (Finset.disjoint_left.mp hdis) ha had⟩

end MinSGTGap
