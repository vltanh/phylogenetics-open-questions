module

public import IncompleteDistance.Frame

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {C D S : Clade n} {g : ℝ} {x y z r : Fin n}

noncomputable def graft (T : Tree n a) (x r : Fin n) (g : ℝ) : Tree n a :=
  ⟨insert {x} (insert {r} (T.clades.image (inflate x r))),fun C =>
   if C = {x} ∨ C = {r} then T.height {x} + g else T.height (C.erase r)⟩

namespace Frame

theorem fresh (f : Frame T S g) (hr : r ∉ S) (hc : C ∈ T.clades) : r ∉ C :=
  fun k => hr ((f.inside C hc).2 k)

theorem orig (f : Frame T S g) (hr : r ∉ S) (hc : C ∈ T.clades) (hi : y ∈ C) :
    y ≠ r := fun e => f.fresh hr hc (e ▸ hi)

theorem inflate_mem (x r : Fin n) (hc : C ∈ T.clades) :
    inflate x r C ∈ (graft T x r g).clades :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hc))

theorem graft_mem : C ∈ (graft T x r g).clades ↔
    C = {x} ∨ C = {r} ∨ ∃ B ∈ T.clades, inflate x r B = C := by
  simp [graft]

theorem inflated_h (f : Frame T S g) (hr : r ∉ S) (hc : C ∈ T.clades) (x : Fin n) :
    (graft T x r g).height (inflate x r C) = T.height C := by
  obtain ⟨i,hi⟩ := (f.inside _ hc).1
  have hIR := f.orig hr hc hi
  have h1 : inflate x r C ≠ {x} := by
    intro e
    have hx : i = x := mem_singleton.mp (e ▸ (meme hIR).mpr hi)
    subst i
    have k : r ∈ inflate x r C := mem_inflate.mpr (.inr ⟨rfl,hi⟩)
    rw [e,mem_singleton] at k
    exact hIR k.symm
  have h2 : inflate x r C ≠ {r} := by
    intro e; exact hIR (mem_singleton.mp (e ▸ (meme hIR).mpr hi))
  simp [graft,h1,h2,erase_inflate x (f.fresh hr hc)]

private theorem singleton_lam (y : Fin n) (B : Clade n) :
    {y} ⊆ B ∨ B ⊆ {y} ∨ Disjoint ({y} : Clade n) B := by
  by_cases h : y ∈ B <;> simp [h]

private theorem single_bound (f : Frame T S g) (hg : 0 < g) (hx : x ∈ S) (hr : r ∉ S)
    {i : Fin n} (hi : i = x ∨ i = r)
    (hd : D ∈ (graft T x r g).clades) (hs : {i} ⊂ D) :
    (graft T x r g).height D + g ≤ (graft T x r g).height {i} := by
  have lt := card_lt_card hs
  rcases graft_mem.mp hd with e|e|⟨B,hb,rfl⟩
  · simp [e] at lt
  · simp [e] at lt
  have hxB : x ∈ B := by
    have h := mem_inflate.mp (hs.1 (mem_singleton_self i))
    have hh := f.fresh hr hb
    grind
  have sub := singleton_subset_iff.mpr hxB
  have le : T.height B ≤ T.height {x} := by
    by_cases ss : B ⊆ {x}
    · exact (congrArg T.height (Subset.antisymm ss sub)).le
    have hd' := f.gap _ (f.tip x hx) _ hb ⟨sub,ss⟩
    linarith
  rw [f.inflated_h hr hb]
  rcases hi with h|h <;> simp [graft,h,le]

theorem graft_frame (f : Frame T S g) (hg : 0 < g) (hx : x ∈ S)
    (hr : r ∉ S) (ha : r ≠ a) : Frame (graft T x r g) (insert r S) g := by
  have hx' : x ≠ r := fun e => hr (e ▸ hx)
  have hs : inflate x r S = insert r S := inflate_root _ _ hx
  have inside (C : Clade n) (hc : C ∈ (graft T x r g).clades) :
      C.Nonempty ∧ C ⊆ insert r S := by
    rcases graft_mem.mp hc with e|e|⟨B,hb,rfl⟩
    · simp [e,hx]
    · simp [e]
    obtain ⟨h1,h2⟩ := f.inside _ hb
    rw [← hs]
    obtain ⟨i,hi⟩ := h1
    exact ⟨⟨i,mem_inflate.mpr (.inl hi)⟩,inflate_mono _ _ h2⟩
  refine ⟨by simp [Ne.symm ha,f.away],hs ▸ inflate_mem x r f.root,?_,inside,?_,?_,?_,?_⟩
  · intro i hi
    by_cases ir : i = r
    · simp [graft,ir]
    by_cases ix : i = x
    · simp [graft,ix]
    have k := f.tip i ((mem_insert.mp hi).resolve_left ir)
    simpa [inflate,Ne.symm ix] using (inflate_mem (g := g) x r k)
  · intro B hb K hk
    rcases graft_mem.mp hb with h|h|⟨M,hm,rfl⟩
    · rw [h]; exact singleton_lam _ _
    · rw [h]; exact singleton_lam _ _
    rcases graft_mem.mp hk with h|h|⟨N,hn,rfl⟩
    · rw [h,or_left_comm,disjoint_comm]; exact singleton_lam _ _
    · rw [h,or_left_comm,disjoint_comm]; exact singleton_lam _ _
    rcases f.nested M hm N hn with h|h|h
    · exact .inl (inflate_mono _ _ h)
    · exact .inr (.inl (inflate_mono _ _ h))
    · refine .inr (.inr (disjoint_left.mpr ?_))
      intro i hi hj
      have hm' := f.fresh hr hm
      have hn' := f.fresh hr hn
      rw [mem_inflate] at hi hj
      have hs : x ∈ M → x ∉ N := fun e => disjoint_left.mp h e
      have ht : i ∈ M → i ∉ N := fun e => disjoint_left.mp h e
      grind
  · intro B hb nn
    rcases graft_mem.mp hb with e|e|⟨M,hm,rfl⟩
    · simp [e] at nn
    · simp [e] at nn
    by_cases m : 1 < M.card
    · obtain ⟨L,hL,R,hR,rfl,dis⟩ := f.split _ hm m
      refine ⟨_,inflate_mem x r hL,_,inflate_mem x r hR,?_,?_⟩
      · ext i
        simp only [mem_inflate,mem_union]
        tauto
      · refine disjoint_left.mpr ?_
        intro i hi hj
        have hl := f.fresh hr hL
        have hr' := f.fresh hr hR
        rw [mem_inflate] at hi hj
        have hs : x ∈ L → x ∉ R := fun e => disjoint_left.mp dis e
        have ht : i ∈ L → i ∉ R := fun e => disjoint_left.mp dis e
        grind
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show M.card = 1 from le_antisymm (le_of_not_gt m)
      (card_pos.mpr (f.inside _ hm).1))
    by_cases e : x = j
    · subst j
      refine ⟨{r},by simp [graft],{x},by simp [graft],by simp [inflate],by simp [hx'.symm]⟩
    simp [inflate,e] at nn
  · intro B hb
    rcases graft_mem.mp hb with e|e|⟨M,hm,rfl⟩
    · simp [graft,e]; linarith [f.pos _ (f.tip x hx)]
    · simp [graft,e]; linarith [f.pos _ (f.tip x hx)]
    rw [f.inflated_h hr hm]
    exact f.pos _ hm
  intro B hb K hk ss
  rcases graft_mem.mp hb with e|e|⟨M,hm,rfl⟩
  · rw [e] at ss ⊢; exact f.single_bound hg hx hr (.inl rfl) hk ss
  · rw [e] at ss ⊢; exact f.single_bound hg hx hr (.inr rfl) hk ss
  have hlt := card_lt_card ss
  have hp := card_pos.mpr (inside _ hb).1
  rcases graft_mem.mp hk with e|e|⟨N,hn,rfl⟩
  · simp only [e,card_singleton] at hlt; omega
  · simp only [e,card_singleton] at hlt; omega
  rw [f.inflated_h hr hm, f.inflated_h hr hn]
  apply f.gap _ hm _ hn
  refine ⟨fun {i} hi => (meme (f.orig hr hm hi)).mp (ss.1 (mem_inflate.mpr (.inl hi))),
    fun h => ss.2 (inflate_mono _ _ h)⟩

end Frame

end IncompleteDistance
