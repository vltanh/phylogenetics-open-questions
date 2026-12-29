module

public import CharacterAnchors.Paths

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n}

def Timed (N : Network n) (t : Fin n → ℕ) :=
  (∀ u v, Arc N u v → t u < t v) ∧
    ∀ p q x, Arc N p x → Arc N q x → t p = t q

def ShortGraph (N : Network n) (t : Fin n → ℕ) :=
  Timed N t ∧ (∀ v, v ≠ N.root → ∃ u, Arc N u v) ∧ N.root ∈ N.observed ∧
  ∀ v, v ∈ N.observed ∨ 2 ≤ (Children N v).card ∧
    ∃ w ∈ N.observed, Arc N v w ∧ Normal N w

lemma rank_le {t : Fin n → ℕ} (h : ∀ u v, Arc N u v → t u < t v) {x y : Fin n}
    (p : Anc N x y) : t x ≤ t y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (h _ _ e).le

lemma rank_lt {t : Fin n → ℕ} (h : ∀ u v, Arc N u v → t u < t v) {x y : Fin n}
    (ne : x ≠ y) (p : Anc N x y) : t x < t y := by
  rcases p.cases_head with eq | ⟨z,e,q⟩
  · exact (ne eq).elim
  exact lt_of_lt_of_le (h _ _ e) (rank_le h q)

lemma timed_simple {t : Fin n → ℕ} (h : Timed N t) {x y : Fin n}
    (e : Arc N x y) : ¬ ∃ w, w ≠ x ∧ w ≠ y ∧ Anc N x w ∧ Anc N w y := by
  rintro ⟨w,wx,wy,xw,wyp⟩
  rcases wyp.cases_tail with eq | ⟨u,wu,uy⟩
  · exact wy eq.symm
  have c := lt_of_lt_of_le (rank_lt h.1 wx.symm xw) (rank_le h.1 wu)
  exact c.ne (h.2 _ _ _ e uy)

lemma timed_free {t : Fin n → ℕ} (h : Timed N t) (v : Fin n) :
    ¬ TransGen (Arc N) v v := by
  intro p
  cases p with
  | single e => exact lt_irrefl _ (h.1 _ _ e)
  | tail q e => exact not_le_of_gt (h.1 _ _ e) (rank_le h.1 q.to_reflTransGen)

lemma short_graph {t : Fin n → ℕ} (h : ShortGraph N t) : GraphAxioms N := by
  refine ⟨fun v => ⟨?_,timed_free h.1 v⟩,fun _ _ => timed_simple h.1,h.2.2.1,?_,?_⟩
  · induction eq : t v using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      by_cases e : v = N.root
      · subst v
        exact .refl
      obtain ⟨u,uv⟩ := h.2.1 _ e
      have lt := h.1.1 _ _ uv
      rw [eq] at lt
      exact (ih _ lt u rfl).tail uv
  · intro v hv
    rcases h.2.2.2 v with hv'|⟨big,_⟩
    · exact hv'
    exact (Nat.not_succ_le_self 1 (big.trans hv)).elim
  intro v
  rcases h.2.2.2 v with hv|⟨_,w,hw,vw,nw⟩
  · exact ⟨v,hv,.refl⟩
  exact ⟨w,hw,.single ⟨vw,nw⟩⟩

lemma timedTemporal {t : Fin n → ℕ} (h : ShortGraph N t) : Temporal N := ⟨t,h.1⟩

end CharacterAnchors
