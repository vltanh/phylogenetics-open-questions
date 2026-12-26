module
public import ParsimonyTies.Switch
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem separate (A : Graph n) (p : Parameters n) (hp : legal r A p)
    (a b : Vertex n × Vertex n) (ha : a ∈ edges A) (ne : a ≠ b)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ q, legal r A q ∧ (∀ e ∈ edges A, |p e.1 e.2 - q e.1 e.2| < ε) ∧
      q a.1 a.2 ≠ q b.1 b.2 := by
  by_cases eq : p a.1 a.2 = p b.1 b.2
  · let d := min ε (p a.1 a.2) / 2
    have lo := (hp a ha).1
    have hi := (hp a ha).2
    have dp : 0 < d := half_pos (lt_min pos lo)
    have lt : d < ε := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      (half_lt_self pos)
    have sm : d < p a.1 a.2 := lt_of_le_of_lt
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (half_lt_self lo)
    let q : Parameters n := fun i j => if (i,j) = a then p i j - d else p i j
    refine ⟨q,?_,?_,?_⟩
    · intro e he
      by_cases h : e = a
      · subst e
        simp only [q,Prod.mk.eta,ite_true]
        exact ⟨sub_pos.mpr sm,by linarith⟩
      simpa only [q,Prod.mk.eta,ite_eq_right h] using hp e he
    · intro e _
      unfold q
      split
      · simpa only [sub_sub_cancel,abs_of_pos dp] using lt
      simpa only [sub_self,abs_zero] using pos
    simp only [q,Prod.mk.eta,ite_true,ite_eq_right ne.symm]
    linarith
  exact ⟨p,hp,fun _ _ => by simpa only [sub_self,abs_zero] using pos,eq⟩

theorem local_from_twigs (C : Finset (Graph n)) (g : hasPairs C r) : experiments C r := by
  intro A ha
  obtain ⟨B,hb,ne,O,ra,rb,res,minus,a,ea,b,_,diff,law⟩ := g A ha
  refine ⟨B,hb,ne,O,ra,rb,res,?_,minus,?_⟩
  · intro p hp
    obtain ⟨L,ok,_⟩ := law p hp
    exact ⟨L,ok⟩
  intro p hp ε ep
  obtain ⟨q,hq,cl,distinct⟩ := separate _ _ hp a b ea diff ε ep
  obtain ⟨L,ok,s,sp,eq⟩ := law q hq
  refine ⟨q,hq,cl,L,ok,?_⟩
  rw [eq]
  exact mul_ne_zero sp.ne' (sub_ne_zero.mpr distinct.symm)

theorem positive_ties (hr : 2 ≤ r) (hk : 4 ≤ k) (C : Finset (Graph n)) (g : hasPairs C r)
    (D : Rule n r k) (hD : stochastic C D)
    (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T) :
    ¬ admissible C D ∧ ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) := by
  have e := local_from_twigs C g
  exact ⟨inadmissible_from_pairs hr hk C e D hD hSupport,
    dominance_from_pairs hk C e D hD hSupport⟩

end ParsimonyTies
