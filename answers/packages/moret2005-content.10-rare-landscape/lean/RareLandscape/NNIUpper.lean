module

public import RareLandscape.NNICenter

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable {T U : Tree X V} {a b x y : V}

open SimpleGraph

lemma central_candidate [Fintype V] (h : Switch T U a b x y) (C : V → Bool)
    (hc : flipEdges T C = {s(a,b)}) :
    ∃ η : V → Bool, (∀ i, η (U.leaf i) = C (U.leaf i)) ∧ numFlips U η ≤ 2 := by
  classical
  have hi := switch_b_internal h
  have hb := switch_three h C hc
  let A := U.shape.neighborFinset b
  have hcard : A.card = 3 := by
    rw [← U.other_degree b hi]
    simp [A]
  have ham (i : V) : i ∈ A ↔ U.shape.Adj b i := by simp [A]
  have hd := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  have ha : a ∈ A := (ham _).mpr (switch_ab h).symm
  have hx : x ∈ A.erase a := mem_erase.mpr ⟨Ne.symm hd.1.2.1,(ham _).mpr
    ((h.swap.2 _ _).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩))))⟩
  obtain ⟨v,hv⟩ := card_eq_one.mp (show ((A.erase a).erase x).card = 1 by
    rw [card_erase_of_mem hx,card_erase_of_mem ha,hcard])
  let η := fun u => if u = b then C a else C u
  have hax : C a = C x := by
    by_contra hn
    have he := (mem_flip T C a x).mpr ⟨h.ax,hn⟩
    rw [hc,mem_singleton] at he
    rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩|⟨rfl,_⟩ <;> simp at hd
  have aux (u : V) (hu : U.shape.Adj b u) (hn : η b ≠ η u) : u = v := by
    have hua : u ≠ a := by rintro rfl; simp [η] at hn
    have hux : u ≠ x := by
      intro eq
      subst u
      simp [η, hax] at hn
    have he : u ∈ (A.erase a).erase x := mem_erase.mpr
      ⟨hux,mem_erase.mpr ⟨hua,(ham _).mpr hu⟩⟩
    rwa [hv,mem_singleton] at he
  have hs : flipEdges U η ⊆ {s(b,v),s(a,y)} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u w =>
      intro he
      obtain ⟨had,hn⟩ := (mem_flip U η u w).mp he
      by_cases hu : u = b
      · subst u
        exact mem_insert.mpr (.inl (by rw [aux w had hn]))
      by_cases hw : w = b
      · subst w
        exact mem_insert.mpr (.inl (by rw [aux u had.symm hn.symm];exact Sym2.eq_swap))
      have hneq : C u ≠ C w := by simpa [η,hu,hw] using hn
      have h' := (mem_flip U C u w).mpr ⟨had,hneq⟩
      rw [hb,mem_insert,mem_insert,mem_singleton] at h'
      rcases h' with h'|h'|h'
      · rcases Sym2.eq_iff.mp h' with ⟨_,rfl⟩|⟨rfl,_⟩ <;> contradiction
      · simp [h']
      · rcases Sym2.eq_iff.mp h' with ⟨rfl,_⟩|⟨_,rfl⟩ <;> contradiction
  refine ⟨η,?_,?_⟩
  · intro i
    have hi' : U.leaf i ≠ b := fun eq => hi ⟨i,eq⟩
    simp [η,hi']
  · rw [← flip_card]
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

end RareLandscapeProof
