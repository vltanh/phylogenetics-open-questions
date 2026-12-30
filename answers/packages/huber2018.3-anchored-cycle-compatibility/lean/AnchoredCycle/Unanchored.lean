module

public import AnchoredCycle.Pairs
public import AnchoredCycle.Repair

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {s : Color → α → α}
  {F : Finset α} {k : ℕ} {a b c d g h : α}

/-- `lem:swap` The residual pair of rows avoids any requested circular order. -/
theorem avoid_pair (hs : Safe (2*k) s) (hk : 2 ≤ k) (hn : [a,b,c,d].Nodup)
    (hne : g ≠ h) (he : privateTaxa s {g,h} = {a,b,c,d}) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s {g,h} f ∧ ¬ alternate (f a) (f b) (f c) (f d) := by
  have hc : (privateTaxa s {g,h}).card ≤ 4 := by
    rw [he, ← show [a,b,c,d].toFinset = {a,b,c,d} by simp, List.toFinset_card_of_nodup hn]
    simp
  obtain ⟨z,hz,hQ⟩ := common_label hs hk hne hc
  have hzQ : z ∉ ({a,b,c,d} : Finset α) := by rw [← he,hQ]; simp
  have nz : a ≠ z ∧ b ≠ z ∧ c ≠ z ∧ d ≠ z := by simpa [eq_comm] using hzQ
  obtain ⟨hg,hh⟩ := mem_inter.mp hz
  obtain ⟨u,v,A,hg',hA⟩ := decompose hs (by omega) hg
  obtain ⟨x,y,B,hh',hB⟩ := decompose hs (by omega) hh
  have hv : v ≠ z := by
    intro h
    subst v
    have h' : z ∈ (block s g).erase z := by rw [hg']; simp
    exact notMem_erase _ _ h'
  have hu : u ≠ z := by
    intro h
    subst u
    have h' : z ∈ (block s g).erase z := by rw [hg']; simp
    exact notMem_erase _ _ h'
  have hx : x ≠ z := by
    intro h
    subst x
    have h' : z ∈ (block s h).erase z := by rw [hh']; simp
    exact notMem_erase _ _ h'
  have hy : y ≠ z := by
    intro h
    subst y
    have h' : z ∈ (block s h).erase z := by rw [hh']; simp
    exact notMem_erase _ _ h'
  rw [hg',hh',insert_union,singleton_union] at hQ
  obtain ⟨f,r,hf,hhf,ha,fu,fv,fx,fy⟩ := arrange hn (hQ.symm.trans he) (breaks_swapped A B)
    (fun r => ⟨(swap_spec A B r).1,(swap_spec A B r).2.1⟩)
  refine ⟨Function.update f z 0, update_injective hf z ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨t,_,ht⟩ := mem_image.mp h0
    exact hhf t ht
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · apply hA
      simpa [hu,hv,fu,fv] using (swap_spec A B r).2.2.1
    · rw [mem_singleton] at hi
      subst i
      apply hB
      simpa [hx,hy,fx,fy] using (swap_spec A B r).2.2.2
  · simpa [nz.1,nz.2.1,nz.2.2.1,nz.2.2.2] using ha

theorem avoid_unanchored (hs : Safe (2*k) s) (hc : F.card ≤ k) (hn : [a,b,c,d].Nodup) :
    ∃ f : α → ℚ, Function.Injective f ∧ Fits s F f ∧ ¬ alternate (f a) (f b) (f c) (f d) := by
  let Q : Finset α := {a,b,c,d}
  have hcard : Q.card = 4 := by
    rw [show Q = [a,b,c,d].toFinset from by simp [Q], List.toFinset_card_of_nodup hn]
    rfl
  have hw (r : Bool) : (∀ i j : Fin 4, ordered r i = ordered r j → i = j) ∧
      (∀ i, ordered r i < 10 ∧ ordered r i ≠ 0) :=
    ⟨(ordered_spec r).1,(ordered_spec r).2.1⟩
  apply protect hs hc Q
  · intro f g h he
    rwa [he a (by simp [Q]), he b (by simp [Q]), he c (by simp [Q]), he d (by simp [Q])]
  intro S hS hp
  rcases S.eq_empty_or_nonempty with h | h
  · obtain ⟨f,_,hf,_,ha,_⟩ := arrange hn rfl breaks_ordered hw
    exact ⟨f,hf,by simp [Fits,h],ha⟩
  have he := (card_le_card hS).trans hc
  have hl := private_lower hs h he
  have hb := card_le_card hp
  have hpos := card_pos.mpr h
  by_cases h1 : S.card = 1
  · obtain ⟨g, rfl⟩ := card_eq_one.mp h1
    have hg : block s g ⊆ Q := by
      intro x hx
      exact hp (private_iff.mpr ⟨g, by simp, hx, by simp⟩)
    have hh : (Q \ block s g).card = 1 := by
      rw [card_sdiff_of_subset hg, hcard, block_size hs (by omega)]
    obtain ⟨y,hy⟩ := card_eq_one.mp hh
    have hk := union_sdiff_of_subset hg
    rw [hy, block_eq, insert_union, insert_union, singleton_union] at hk
    obtain ⟨f,r,hf,_,ha,hu,hv,hx,_⟩ := arrange hn hk breaks_ordered hw
    refine ⟨f,hf,?_,ha⟩
    simpa [Fits,hu,hv,hx] using (ordered_spec r).2.2
  · have h2 : S.card = 2 := by omega
    have hh := eq_of_subset_of_card_le hp (by omega)
    obtain ⟨g,h,hne,rfl⟩ := card_eq_two.mp h2
    exact avoid_pair hs (by omega) hn hne hh

/-- `lem:unanchored` Every unanchored cycle has a single-cycle counterexample. -/
theorem unanchored_counterexample (hs : Safe (2*k) s) (hc : F.card ≤ k) (hn : [a,b,c,d].Nodup) :
    ∃ l, Reads s F l ∧ ¬ Chord l a b c d := by
  obtain ⟨f,hf,he,hn⟩ := avoid_unanchored hs hc hn
  obtain ⟨l,hl,hb⟩ := order_of_fit hf he
  exact ⟨l,hl,by simpa only [Chord,hb,alternate] using hn⟩

end AnchoredCycle.Sparse
