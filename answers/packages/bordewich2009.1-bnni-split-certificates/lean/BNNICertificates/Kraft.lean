module
public import BNNICertificates.Laminar
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem Family.saturated (h : Family C F) (hc : C.Nonempty) :
    F.card + 1 ≤ C.card ∧
    (C.card = F.card + 1 →
      (∑ i ∈ C, mass F i) = 1 ∧ ∀ s ∈ F, (∑ i ∈ s, mass (below F s) i) = 1) := by
  induction C using Finset.strongInductionOn generalizing F with
  | _ C ih =>
    by_cases two : 2 ≤ C.card
    · obtain ⟨a,ha,ne,parts,dis⟩ := h.parts two
      have sub := ha.1
      have nb : (C \ a).Nonempty := by
        obtain ⟨x,hx,w⟩ := (Finset.ssubset_iff_of_subset sub).mp ha
        exact ⟨_,mem_sdiff.mpr ⟨hx,w⟩⟩
      have hb : C \ a ⊂ C := by
        refine ⟨sdiff_subset,?_⟩
        obtain ⟨x,hx⟩ := ne
        exact fun e => (mem_sdiff.mp (e (sub hx))).2 hx
      obtain ⟨u,v⟩ := ih a ha (h.sub a) ne
      obtain ⟨x,y⟩ := ih _ hb (h.sub _) nb
      have card := card_sdiff_add_card_eq_card sub
      have add := congrArg Finset.card parts
      change (F.erase C).card = _ at add
      rw [card_union_of_disjoint dis] at add
      by_cases mem : C ∈ F
      · have leaf := card_erase_add_one mem
        refine ⟨by omega,?_⟩
        intro full
        obtain ⟨l,ul⟩ := v (by omega)
        obtain ⟨r,ur⟩ := y (by omega)
        have swap : C \ (C \ a) = a := by
          ext i
          simp only [mem_sdiff]
          exact ⟨fun q => by by_contra e; exact q.2 ⟨q.1,e⟩,
            fun m => ⟨sub m,fun q => q.2 m⟩⟩
        have total : (∑ i ∈ C, mass F i) = 1 := by
          rw [← sum_sdiff sub]
          have ps : F.erase C = below F (C \ a) ∪ below F (C \ (C \ a)) := by
            rw [swap,union_comm,parts]
          have eql := sum_congr (f := mass F) (s₁ := a) rfl
            (fun i hi => mass_side mem hi ha parts)
          have eqr := sum_congr (f := mass F) (s₁ := C \ a) rfl
            (fun i hi => mass_side mem hi hb ps)
          rw [eql,eqr,← mul_sum,← mul_sum,l,r]
          norm_num
        refine ⟨total,?_⟩
        intro s hs
        by_cases eq : s = C
        · subst s
          have all : below F C = F := filter_true_of_mem (fun i hi => (h.1 i hi).1)
          rwa [all]
        have m := mem_erase.mpr ⟨eq,hs⟩
        rw [parts] at m
        rcases mem_union.mp m with u|u
        · have z := ul s u
          rwa [below_eq _ _ (mem_filter.mp u).2] at z
        have z := ur s u
        rwa [below_eq _ _ (mem_filter.mp u).2] at z
      rw [erase_eq_of_notMem mem] at add
      exact ⟨by omega,by intro impossible; omega⟩
    have empty : F = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro s hs
      exact two ((h.1 _ hs).2.trans (card_le_card (h.1 _ hs).1))
    have one := card_pos.mpr hc
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show C.card = 1 by omega)
    simp [empty,mass]

end BNNICertificates
