module

public import LogDetAnomalies.Expectations

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem law_nonneg {p α : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : α ∈ Set.Icc (0:ℝ) 1) (x : Bool × Bool) :
    0 ≤ localLaw p α x := by
  have hn (v) : 0 ≤ profile p v := by unfold profile; split; exact hp.1; exact sub_nonneg.mpr hp.2
  apply add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hn x.1)) (hn x.2))
  split
  · exact mul_nonneg ha.1 (hn _)
  · exact le_rfl

theorem switch_distribution {H : Type*} [Fintype H] [DecidableEq H] (p α : H → ℝ)
    (hp : ∀ h, p h ∈ Set.Icc (0:ℝ) 1) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1) :
    Distribution (switchProb p α) := by
  constructor
  · exact fun x => prod_nonneg (fun h _ => law_nonneg (hp h) (ha h) (x h))
  · have norm (h : H) : ∑ x : Bool × Bool, localLaw (p h) (α h) x = 1 := by
      rw [Fintype.sum_prod_type]
      simp [localLaw, profile]
      ring
    unfold switchProb
    rw [← Fintype.prod_sum]
    simp [norm]

theorem switch_allowed {H : Type*} [Fintype H] (p α : H → ℝ) (x : Draw H)
    (pos : 0 < switchProb p α x) : allowed α x := by
  intro h hh
  by_contra neq
  have z : switchProb p α x = 0 := by
    unfold switchProb
    exact prod_eq_zero (mem_univ h) (by simp [localLaw,hh,neq])
  exact pos.ne' z

theorem forced_hit {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (p α : H → ℝ) (hp : ∀ h, p h ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (e : E) (x : Draw H)
    (hx : 0 < switchProb p α x) (hA : e ∈ A (firstSwitch x)) (hB : e ∉ B (secondSwitch x))
    (hC : ∀ y, 0 < switchProb p α y → e ∈ C (secondSwitch y)) :
    hitMass (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch) e <
      hitMass (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch) e := by
  have hn := (switch_distribution p α hp ha).1
  apply sum_lt_sum
  · intro y _
    simp only [Function.comp_apply]
    rcases (hn y).eq_or_lt with hy | hy
    · simp [← hy]
    · simp only [hC y hy,and_true]
      split
      · next h => simp [h.1]
      · split <;> first | exact le_rfl | exact hy.le
  · exact ⟨x,mem_univ x,by simp [hA,hB,hC x hx,hx]⟩

theorem face_gap {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (sp : canSplice α A C) (wit : witness α A B C) :
    ∃ (e : E) (p : H → ℝ), (∀ h, p h ∈ Set.Icc (0:ℝ) 1) ∧
      hitMass (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch) e <
      hitMass (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch) e := by
  obtain ⟨x,hx,e,ax,cx,bx⟩ := wit
  obtain ⟨y,hy,hxy,ay,D,agree,force⟩ := sp x hx e ax cx
  let p (h : H) : ℝ := if h ∈ D then if (y h).2 then 1 else 0 else 1/2
  have hp (h : H) : p h ∈ Set.Icc (0:ℝ) 1 := by
    unfold p
    split_ifs <;> norm_num
  have pos : 0 < switchProb p α y := by
    apply prod_pos
    intro h _
    have h1 := (ha h).1
    have h2 := (ha h).2
    by_cases hd : h ∈ D
    · cases hc : (y h).2 <;> simp [p,hd,localLaw,profile,agree h hd,hc]
    · by_cases he : (y h).1 = (y h).2
      · cases hc : (y h).2 <;> simp [p,hd,localLaw,profile,he,hc] <;> linarith
      · have lt : α h < 1 := lt_of_le_of_ne h2 (fun hh => he (hy h hh))
        cases hfst : (y h).1 <;> cases hsnd : (y h).2 <;>
          simp [p,hd,localLaw,profile,hfst,hsnd] <;> linarith
  refine ⟨e,p,hp,forced_hit p α hp ha A B C e y pos ay (by rwa [hxy]) ?_⟩
  intro z hz
  apply force
  intro h hd
  change (z h).2 = (y h).2
  by_contra ne
  have zero : switchProb p α z = 0 := by
    apply prod_eq_zero (mem_univ h)
    have fail : profile (p h) (z h).2 = 0 := by
      cases h1 : (z h).2 <;> cases h2 : (y h).2 <;>
        simp [p,hd,profile,h1,h2] at ne ⊢
    unfold localLaw
    split
    · next he => rw [he, fail]; ring
    · rw [fail]; ring
  exact hz.ne' zero

end LogDetAnomalies
