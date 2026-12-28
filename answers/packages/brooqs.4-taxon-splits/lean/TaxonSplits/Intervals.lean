module

public import TaxonSplits.Isolation

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

abbrev dividesPair (s : Split n) (a b c d : Fin n) : Prop :=
  (a ∈ s.val ∧ b ∈ s.val ∧ c ∉ s.val ∧ d ∉ s.val) ∨
  (c ∈ s.val ∧ d ∈ s.val ∧ a ∉ s.val ∧ b ∉ s.val)

variable {p : Fin n → ℕ} {a b c d : Fin n}

/-- A circular split cannot separate interleaved pairs. -/
lemma apart (hs : IntervalSide p s) (h : dividesPair s a b c d) :
    (p a < p c ∧ p a < p d ∧ p b < p c ∧ p b < p d) ∨
    (p c < p a ∧ p c < p b ∧ p d < p a ∧ p d < p b) ∨
    (p a < p c ∧ p a < p d ∧ p c < p b ∧ p d < p b) ∨
    (p b < p c ∧ p b < p d ∧ p c < p a ∧ p d < p a) ∨
    (p c < p a ∧ p c < p b ∧ p a < p d ∧ p b < p d) ∨
    (p d < p a ∧ p d < p b ∧ p a < p c ∧ p b < p c) := by
  rcases h with ⟨ha,hb,hc,hd⟩ | ⟨hc,hd,ha,hb⟩
  · have h₁ := hs a ha b hb c
    have h₂ := hs a ha b hb d
    have h₃ := hs b hb a ha c
    have h₄ := hs b hb a ha d
    grind
  have h₁ := hs c hc d hd a
  have h₂ := hs c hc d hd b
  have h₃ := hs d hd c hc a
  have h₄ := hs d hd c hc b
  grind

lemma no_three {r : Split n} (hs : IntervalSide p s) (ht : IntervalSide p t)
    (hr : IntervalSide p r) (hs' : dividesPair s a b c d)
    (ht' : dividesPair t a c b d) (hr' : dividesPair r a d b c) : False := by
  have h₁ := apart hs hs'
  have h₂ := apart ht ht'
  have h₃ := apart hr hr'
  grind

lemma gap_witness (z : Fin n) (hz : z.val = 0) (s : Split n)
    (h : ¬IntervalSide p s) (hp : p z = 0) (hinj : Function.Injective p) :
    ∃ a ∈ s.val, ∃ b ∈ s.val, ∃ c ∈ opposite s, ∃ d ∈ opposite s,
      a ≠ b ∧ c ≠ d ∧ ∀ t, IntervalSide p t → dividesPair t a b c d → t = s := by
  unfold IntervalSide at h
  push Not at h
  obtain ⟨a,ha,b,hb,c,h₁,h₂,hc⟩ := h
  refine ⟨a,ha,b,hb,c,mem_opp.mpr hc,z,mem_opp.mpr (fun e => s.property.2.2 z e hz),?_,?_,?_⟩
  · intro e
    subst b
    exact hc ((hinj (le_antisymm h₁ h₂)) ▸ ha)
  · intro e
    subst c
    have he := hinj (show p a = p z by omega)
    exact hc (he ▸ ha)
  intro t ht h
  rcases h with ⟨ha,hb,hc,_⟩ | ⟨_,hz',_,_⟩
  · exact (hc (ht _ ha _ hb _ h₁ h₂)).elim
  exact (t.property.2.2 z hz' hz).elim

lemma unique_witness (z : Fin n) (hz : z.val = 0) (s : Split n)
    (hp : p z = 0) (hinj : Function.Injective p) :
    ∃ a ∈ s.val, ∃ b ∈ s.val, ∃ c ∈ opposite s, ∃ d ∈ opposite s,
      a ≠ b ∧ c ≠ d ∧ ∀ t, IntervalSide p t → dividesPair t a b c d → t = s := by
  by_cases h : IntervalSide p s
  case neg => exact gap_witness z hz s h hp hinj
  obtain ⟨hs,ho,_⟩ := counts s
  have hn := card_pos.mp (show 0 < s.val.card by omega)
  obtain ⟨a,ha,hmin⟩ := exists_min_image s.val p hn
  obtain ⟨b,hb,hmax⟩ := exists_max_image s.val p hn
  have hab : a ≠ b := by
    intro he
    obtain ⟨x,hx,hxa⟩ := exists_mem_ne hs a
    apply hxa
    subst b
    exact hinj (le_antisymm (hmax x hx) (hmin x hx))
  have hz' : z ∈ opposite s := mem_opp.mpr (fun e => s.property.2.2 z e hz)
  have paz : p z < p a := by
    have he : p z ≠ p a := fun e => mem_opp.mp hz' (hinj e ▸ ha)
    omega
  obtain ⟨c,hc,hleft⟩ := exists_max_image ((opposite s).filter fun x => p x < p a) p
    ⟨z,mem_filter.mpr ⟨hz',paz⟩⟩
  obtain ⟨hc,hca⟩ := mem_filter.mp hc
  obtain ⟨d,hd,hdb,hright⟩ :
      ∃ d ∈ opposite s, ((d = z ∧ ¬ ((opposite s).filter fun x => p b < p x).Nonempty) ∨ p b < p d) ∧ ∀ x ∈ opposite s, p b < p x → p d ≤ p x := by
    by_cases he : ((opposite s).filter fun x => p b < p x).Nonempty
    · obtain ⟨d,hd,hd'⟩ := exists_min_image _ p he
      obtain ⟨hd,hd''⟩ := mem_filter.mp hd
      exact ⟨d,hd,.inr hd'',fun x hx hx' => hd' x (mem_filter.mpr ⟨hx,hx'⟩)⟩
    exact ⟨z,hz',.inl ⟨rfl,he⟩,fun x hx hx' => (he ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩).elim⟩
  have hab' := hmin b hb
  have hcd : c ≠ d := by
    intro e
    subst d
    rcases hdb with ⟨e,hno⟩|h'
    · subst c
      obtain ⟨x,hx,hxz⟩ := exists_mem_ne ho z
      have he : ¬ p x < p a := fun lt => hxz (hinj
        (show p x = p z from le_antisymm (hleft x (mem_filter.mpr ⟨hx,lt⟩)) (by omega)))
      have hb' : p x ≤ p b := le_of_not_gt fun e => hno ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
      exact mem_opp.mp hx (h a ha b hb x (le_of_not_gt he) hb')
    omega
  refine ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,?_⟩
  intro t ht ht'
  rcases ht' with ⟨ha',hb',hc',hd'⟩|⟨hc',hd',ha',_⟩
  · apply Subtype.ext
    ext x
    constructor
    · intro hx
      by_contra hx'
      have hx'' := (mem_opp (s := s)).mpr hx'
      by_cases lt : p x < p a
      · exact hc' (ht x hx a ha' c (hleft x (mem_filter.mpr ⟨hx'',lt⟩)) hca.le)
      have gt : p b < p x := lt_of_not_ge (fun le => hx' (h a ha b hb x (le_of_not_gt lt) le))
      rcases hdb with ⟨_,hno⟩|le
      · exact hno ⟨x,mem_filter.mpr ⟨hx'',gt⟩⟩
      exact hd' (ht b hb' x hx d le.le (hright x hx'' gt))
    exact fun hx => ht a ha' b hb' x (hmin x hx) (hmax x hx)
  rcases hdb with ⟨e,_⟩|gt
  · subst d
    exact (t.property.2.2 z hd' hz).elim
  exact (ha' (ht c hc' d hd' a hca.le (by omega))).elim

end TaxonSplitsProof
