module

public import RobustOrientations.Trim
public import RobustOrientations.Semantics

public section

namespace RobustOrientations
open Finset

variable {V E : Type} [DecidableEq E] (G : Graph V E) (d : E → Bool) (A : Finset E)

private def picked (A : Finset E) (t : Bool) (e : E) := t = decide (e ∈ A)

private theorem ends (e : E) (t : Bool) (h : picked A t e) :
    depart G d e t = G.tail (flip d A) e ∧ arrive G d e t = G.head (flip d A) e := by
  unfold picked at h
  subst t
  by_cases he : e ∈ A <;> cases hd : d e <;>
    simp [depart,arrive,Graph.head,Graph.tail,he,flip,hd]

private theorem raises {x y : V} {c : Counts}
    (h : Traversal G d (picked A) x y c) {p : V → ℚ}
    (rank : ∀ e, p (G.tail (flip d A) e) < p (G.head (flip d A) e)) : p x ≤ p y := by
  induction h with
  | start => exact le_rfl
  | step e t he _ ih =>
    obtain ⟨l,r⟩ := ends G d A e t he
    rw [l] at ih
    rw [r]
    exact ih.trans (rank e).le

private theorem initial_segment (e : E) {x y : V}
    (h : Relation.ReflTransGen (Arc G (flip d A)) x y) :
    let reach z := ∃ c, Traversal G d (fun b u => picked A b u ∧ u ≠ e) x z c
    reach y ∨ reach (G.tail (flip d A) e) := by
  induction h with
  | refl => exact Or.inl ⟨_,.start⟩
  | tail _ hu ih =>
    rcases ih with ⟨j,hj⟩ | r
    · rcases hu with ⟨u,rfl,rfl⟩
      by_cases he : u = e
      · subst u
        exact Or.inr ⟨_,hj⟩
      let t := decide (u ∈ A)
      have ht : picked A t u := rfl
      obtain ⟨l,r⟩ := ends G d A u t ht
      rw [← l] at hj
      apply Or.inl
      rw [← r]
      exact ⟨_,.step u t ⟨ht,he⟩ hj⟩
    · exact Or.inr r

private theorem cycle_ends [Fintype V] (h : ¬ Ranked G (flip d A)) :
    ∃ e t c, picked A t e ∧
      Traversal G d (fun b u => picked A b u ∧ u ≠ e)
        (arrive G d e t) (depart G d e t) c := by
  rw [ranked_iff_acyclic] at h
  unfold Acyclic at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have last : ∃ z, Relation.ReflTransGen (Arc G (flip d A)) x z ∧
      Arc G (flip d A) z x := by
    cases hx with
    | single h => exact ⟨_,.refl,h⟩
    | tail h f => exact ⟨_,h.to_reflTransGen,f⟩
  obtain ⟨z,hz,e,rfl,he⟩ := last
  let t := decide (e ∈ A)
  have ht : picked A t e := rfl
  obtain ⟨hl,hr⟩ := ends G d A e t ht
  have p := initial_segment G d A e hz
  obtain ⟨c,hc⟩ := p.elim id id
  refine ⟨e,t,c,ht,?_⟩
  rw [hl,hr,he]
  exact hc

private def adjoin (U : Bool → Finset E) (e : E) (t b : Bool) :=
  if b = t then insert e (U b) else U b

private theorem adjoin_card (U : Bool → Finset E) (e : E) (t b : Bool)
    (fresh : ∀ b u, u ∈ U b → u ≠ e) :
    (adjoin U e t b).card = addStep (fun i => (U i).card) t b := by
  have h : e ∉ U b := fun hu => fresh b e hu rfl
  unfold adjoin addStep
  split <;> simp [h]

private theorem adjoin_mem (U : Bool → Finset E) (e : E) (t b : Bool) (u : E) :
    u ∈ adjoin U e t b ↔ b = t ∧ u = e ∨ u ∈ U b := by
  by_cases h : b = t <;> simp [adjoin,h]

variable [Fintype E]

private theorem padded (W : Bool → Finset E) (r f : ℕ)
    (sep : Disjoint (W true) (W false)) (hr : (W true).card ≤ r)
    (hf : (W false).card ≤ f) (cap : Fintype.card E ≤ r+f) :
    ∃ A : Finset E, A.card ≤ r ∧ Aᶜ.card ≤ f ∧ ∀ b u, u ∈ W b → picked A b u := by
  have sub : W true ⊆ (W false)ᶜ := fun _ hu =>
    mem_compl.mpr (disjoint_left.mp sep hu)
  have le := card_le_card sub
  let k := max (W true).card (Fintype.card E - f)
  have hk : k ≤ (W false)ᶜ.card := by rw [card_compl] at *; unfold k; omega
  obtain ⟨B,hmin,hmax,hb⟩ := exists_subsuperset_card_eq sub (le_max_left _ _) hk
  refine ⟨B,by omega,by rw [card_compl]; omega,?_⟩
  intro b u hu
  cases b
  · have notin : u ∉ B := fun h => mem_compl.mp (hmax h) hu
    simp [picked,notin]
  · simp [picked,hmin hu]

variable [Fintype V]

theorem obstruction_iff (r f : ℕ) (cap : Fintype.card E ≤ r+f) :
    Obstruction G d r f ↔
    ∃ B : Finset E, B.card ≤ r ∧ Bᶜ.card ≤ f ∧ ¬ Ranked G (flip d B) := by
  constructor
  · rintro ⟨e,t,c,h,hr,hf⟩
    obtain ⟨U,hu,hs,j,hj,_⟩ := trim_traversal h
    let W := adjoin U e t
    have sep : Disjoint (W true) (W false) := by
      apply disjoint_left.mpr
      intro u h1 h2
      rcases (adjoin_mem _ _ _ _ _).mp h1 with ⟨h1,hu1⟩ | h1 <;>
        rcases (adjoin_mem _ _ _ _ _).mp h2 with ⟨h2,hu2⟩ | h2
      · exact Bool.false_ne_true (h2.trans h1.symm)
      · exact (hu _ _ h2).1 hu1
      · exact (hu _ _ h1).1 hu2
      · exact (hu _ _ h1).2 h2
    have size (b) : (W b).card ≤ addStep c t b := by
      unfold W
      rw [adjoin_card U e t b (fun z u m => (hu z u m).1)]
      exact Nat.add_le_add_right (hs b) _
    obtain ⟨B,hb,hfB,agree⟩ :=
      padded W r f sep ((size true).trans hr) ((size false).trans hf) cap
    refine ⟨B,hb,hfB,?_⟩
    rintro ⟨p,hp⟩
    have close := agree t e ((adjoin_mem _ _ _ _ _).mpr (Or.inl ⟨rfl,rfl⟩))
    have paths := traversal_mono hj (Q := picked B) (fun b u h =>
      agree b u ((adjoin_mem _ _ _ _ _).mpr (Or.inr h)))
    have le := raises G d B paths hp
    obtain ⟨l,r⟩ := ends G d B e t close
    rw [l,r] at le
    exact (hp e).not_ge le
  · rintro ⟨B,hr,hf,h⟩
    obtain ⟨e,t,c,ht,hc⟩ := cycle_ends G d B h
    obtain ⟨U,hu,_,j,hj,hs⟩ := trim_traversal hc
    have agree (b u) (mem : u ∈ adjoin U e t b) : picked B b u := by
      rcases (adjoin_mem _ _ _ _ _).mp mem with ⟨rfl,rfl⟩ | m
      · exact ht
      · exact (hu _ _ m).1.1
    have le (b) : addStep j t b ≤ (adjoin U e t b).card := by
      rw [adjoin_card U e t b (fun z u m => (hu z u m).1.2)]
      exact Nat.add_le_add_right (hs b) _
    have ins : adjoin U e t true ⊆ B := by
      intro u m
      simpa [picked] using (agree true u m).symm
    have out : adjoin U e t false ⊆ Bᶜ := by
      intro u m
      simpa [picked] using (agree false u m).symm
    exact ⟨e,t,j,traversal_mono hj (fun b u m => (hu b u m).1.2),
      (le true).trans ((card_le_card ins).trans hr),
      (le false).trans ((card_le_card out).trans hf)⟩

theorem test_exact (q : ℕ) (h : q ≤ Fintype.card E) :
    ExactlyRobust G d q ↔ ¬ Obstruction G d q (Fintype.card E - q) := by
  rw [obstruction_iff G d q _ (by omega)]
  constructor
  · rintro hx ⟨B,hb,he,hbad⟩
    rw [card_compl] at he
    exact hbad (hx B (by omega))
  · intro hx B hb
    by_contra hbad
    exact hx ⟨B,hb.le,by rw [card_compl,hb],hbad⟩

theorem test_robust (q : ℕ) :
    Robust G d q ↔ ¬ Obstruction G d q (Fintype.card E) := by
  rw [obstruction_iff G d q _ (by omega)]
  constructor
  · rintro hx ⟨B,hb,_,hbad⟩
    exact hbad (hx B hb)
  · intro hx B hb
    by_contra hbad
    exact hx ⟨B,hb,card_le_univ _,hbad⟩

end RobustOrientations
