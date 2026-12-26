import CriticalHeight.Defs

noncomputable section

namespace CriticalHeight

/-!
The rank axioms below express ordinary order preservation by birth families.
They are local deterministic statements, not success assumptions: a surviving
site in a prefix has rank no larger than its descendant prefix count, and a
surviving site beyond a prefix has rank strictly larger than that count.
-/

theorem rank_inside {x y s e H : ℝ} (F : ℝ → ℝ)
    (hlo : s + H < x) (hhi : x ≤ e - H)
    (hleft : F (s + H) < y) (hright : y ≤ F (e - H))
    (hFleft : |F (s + H) - (s + H)| ≤ H)
    (hFright : |F (e - H) - (e - H)| ≤ H) :
    s < y ∧ y ≤ e := by
  rcases abs_le.mp hFleft with ⟨hl, _⟩
  rcases abs_le.mp hFright with ⟨_, hr⟩
  constructor <;> linarith

theorem ancestor_inside {x y s e H : ℝ} (F : ℝ → ℝ)
    (hlo : s < y) (hhi : y ≤ e)
    (hleft : x ≤ s - H → y ≤ F (s - H))
    (hright : e + H < x → F (e + H) < y)
    (hFleft : |F (s - H) - (s - H)| ≤ H)
    (hFright : |F (e + H) - (e + H)| ≤ H) :
    s - H < x ∧ x ≤ e + H := by
  rcases abs_le.mp hFleft with ⟨_, hl⟩
  rcases abs_le.mp hFright with ⟨hr, _⟩
  constructor
  · by_contra hn
    have hx : x ≤ s - H := le_of_not_gt hn
    have hy := hleft hx
    linarith
  · by_contra hn
    have hx : e + H < x := lt_of_not_ge hn
    have hy := hright hx
    linarith

theorem homology_sandwich {α : Type*} [DecidableEq α]
    (S : Finset α) (position left right : α → ℝ) (s e H : ℝ)
    (Fa Fb : ℝ → ℝ)
    (haBefore : ∀ x ∈ S, ∀ j, position x ≤ j → left x ≤ Fa j)
    (haAfter : ∀ x ∈ S, ∀ j, j < position x → Fa j < left x)
    (hbBefore : ∀ x ∈ S, ∀ j, position x ≤ j → right x ≤ Fb j)
    (hbAfter : ∀ x ∈ S, ∀ j, j < position x → Fb j < right x)
    (ha1 : |Fa (s - H) - (s - H)| ≤ H)
    (ha2 : |Fa (s + H) - (s + H)| ≤ H)
    (ha3 : |Fa (e - H) - (e - H)| ≤ H)
    (ha4 : |Fa (e + H) - (e + H)| ≤ H)
    (hb2 : |Fb (s + H) - (s + H)| ≤ H)
    (hb3 : |Fb (e - H) - (e - H)| ≤ H) :
    innerSites S position s e H ⊆ jointBlock S left right s e ∧
    jointBlock S left right s e ⊆ outerSites S position s e H := by
  classical
  constructor
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hlo, hhi⟩
    have ha := rank_inside Fa hlo hhi (haAfter x hxS _ hlo)
      (haBefore x hxS _ hhi) ha2 ha3
    have hb := rank_inside Fb hlo hhi (hbAfter x hxS _ hlo)
      (hbBefore x hxS _ hhi) hb2 hb3
    exact Finset.mem_filter.mpr ⟨hxS, ha.1, ha.2, hb.1, hb.2⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hlo, hhi, _, _⟩
    have hx' := ancestor_inside Fa hlo hhi
      (haBefore x hxS (s - H)) (haAfter x hxS (e + H)) ha1 ha4
    exact Finset.mem_filter.mpr ⟨hxS, hx'⟩

theorem homology_card_sandwich {α : Type*} [DecidableEq α]
    (I S O : Finset α) (hIS : I ⊆ S) (hSO : S ⊆ O) :
    (I.card : ℝ) ≤ S.card ∧ (S.card : ℝ) ≤ O.card := by
  constructor
  · exact_mod_cast Finset.card_le_card hIS
  · exact_mod_cast Finset.card_le_card hSO

theorem survival_deviation {Ni S No L H R p : ℝ}
    (hlo : Ni ≤ S) (hhi : S ≤ No) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hH : 0 ≤ H)
    (hNi : |Ni - (L - 2 * H) * p| ≤ R)
    (hNo : |No - (L + 2 * H) * p| ≤ R) :
    |S - L * p| ≤ 2 * H + R := by
  rcases abs_le.mp hNi with ⟨hNi1, _⟩
  rcases abs_le.mp hNo with ⟨_, hNo2⟩
  have hHp : H * p ≤ H := by nlinarith
  apply abs_le.mpr
  constructor <;> nlinarith

theorem enlarged_intervals_disjoint {s t L H x : ℝ}
    (hgap : s + 2 * L ≤ t) (hH : 2 * H < L)
    (hleft : x ≤ s + L + H) : ¬ t - H < x := by
  linarith

end CriticalHeight
