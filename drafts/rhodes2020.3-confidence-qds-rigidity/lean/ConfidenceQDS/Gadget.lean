import ConfidenceQDS.Defs

namespace ConfidenceQDS

variable {n : ℕ}

@[simp] theorem rankOne_a (F : Five n) : rankOne F F.a = 0 := by
  simp [rankOne]

@[simp] theorem rankOne_b (F : Five n) : rankOne F F.b = 1 := by
  simp [rankOne, Ne.symm F.ab]

@[simp] theorem rankOne_r (F : Five n) : rankOne F F.r = n + 3 := by
  simp [rankOne, Ne.symm F.ar, Ne.symm F.br]

@[simp] theorem rankOne_s (F : Five n) : rankOne F F.s = n + 4 := by
  simp [rankOne, Ne.symm F.as_, Ne.symm F.bs, Ne.symm F.rs]

@[simp] theorem rankOne_t (F : Five n) : rankOne F F.t = n + 2 := by
  simp [rankOne, Ne.symm F.at_, Ne.symm F.bt, Ne.symm F.rt, Ne.symm F.st]

@[simp] theorem rankTwo_a (F : Five n) : rankTwo F F.a = 0 := by
  simp [rankTwo]

@[simp] theorem rankTwo_b (F : Five n) : rankTwo F F.b = 1 := by
  simp [rankTwo, Ne.symm F.ab]

@[simp] theorem rankTwo_r (F : Five n) : rankTwo F F.r = n + 3 := by
  simp [rankTwo, Ne.symm F.ar, Ne.symm F.br]

@[simp] theorem rankTwo_s (F : Five n) : rankTwo F F.s = n + 2 := by
  simp [rankTwo, Ne.symm F.as_, Ne.symm F.bs, Ne.symm F.rs]

@[simp] theorem rankTwo_t (F : Five n) : rankTwo F F.t = n + 4 := by
  simp [rankTwo, Ne.symm F.at_, Ne.symm F.bt, Ne.symm F.rt, Ne.symm F.st]

theorem rankOne_injective (F : Five n) : Function.Injective (rankOne F) := by
  intro x y hxy
  by_contra hne
  have hx := x.isLt
  have hy := y.isLt
  have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankOne at hxy
  split_ifs at hxy <;> subst_vars <;> simp_all <;> omega

theorem rankTwo_injective (F : Five n) : Function.Injective (rankTwo F) := by
  intro x y hxy
  by_contra hne
  have hx := x.isLt
  have hy := y.isLt
  have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankTwo at hxy
  split_ifs at hxy <;> subst_vars <;> simp_all <;> omega

theorem rankOne_first (F : Five n) : IsFirstCherry (rankOne F) F.a F.b := by
  refine ⟨F.ab, ?_⟩
  intro x hxa hxb
  simp only [rankOne_a, rankOne_b]
  unfold rankOne
  simp only [hxa, hxb, if_false]
  split_ifs <;> omega

theorem rankTwo_first (F : Five n) : IsFirstCherry (rankTwo F) F.a F.b := by
  refine ⟨F.ab, ?_⟩
  intro x hxa hxb
  simp only [rankTwo_a, rankTwo_b]
  unfold rankTwo
  simp only [hxa, hxb, if_false]
  split_ifs <;> omega

theorem rankOne_above_r (F : Five n) (x : Fin n) :
    rankOne F F.r < rankOne F x ↔ x = F.s := by
  have hx := x.isLt
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankOne
  split_ifs <;> subst_vars <;> simp_all <;> omega

theorem rankOne_above_s (F : Five n) (x : Fin n) :
    ¬ rankOne F F.s < rankOne F x := by
  have hx := x.isLt
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankOne
  split_ifs <;> subst_vars <;> simp_all <;> omega

theorem rankTwo_above_r (F : Five n) (x : Fin n) :
    rankTwo F F.r < rankTwo F x ↔ x = F.t := by
  have hx := x.isLt
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankTwo
  split_ifs <;> subst_vars <;> simp_all <;> omega

theorem rankTwo_above_s (F : Five n) (x : Fin n) :
    rankTwo F F.s < rankTwo F x ↔ x = F.r ∨ x = F.t := by
  have hx := x.isLt
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankTwo
  split_ifs <;> subst_vars <;> simp_all <;> omega

theorem rankOne_below_b (F : Five n) (x : Fin n) :
    rankOne F x < rankOne F F.b ↔ x = F.a := by
  have hx := x.isLt
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankOne
  split_ifs <;> subst_vars <;> simp_all <;> omega

theorem rankTwo_below_b (F : Five n) (x : Fin n) :
    rankTwo F x < rankTwo F F.b ↔ x = F.a := by
  have hx := x.isLt
  rcases F with ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  unfold rankTwo
  split_ifs <;> subst_vars <;> simp_all <;> omega

private theorem rankOne_lower_collision (F : Five n) (x u v : Fin n)
    (hx : x = F.a ∨ x = F.b)
    (hu : rankOne F u < rankOne F x) (hv : rankOne F v < rankOne F x) : u = v := by
  rcases hx with rfl | rfl
  · simp at hu
  · exact ((rankOne_below_b F u).mp hu).trans ((rankOne_below_b F v).mp hv).symm

private theorem rankTwo_lower_collision (F : Five n) (x u v : Fin n)
    (hx : x = F.a ∨ x = F.b)
    (hu : rankTwo F u < rankTwo F x) (hv : rankTwo F v < rankTwo F x) : u = v := by
  rcases hx with rfl | rfl
  · simp at hu
  · exact ((rankTwo_below_b F u).mp hu).trans ((rankTwo_below_b F v).mp hv).symm

theorem rankOne_separates_r (F : Five n) (x u v : Fin n)
    (hx : x = F.a ∨ x = F.b) (huv : u ≠ v) :
    ¬ Together (rankOne F) x F.r u v := by
  rintro (⟨_, _, hu, hv⟩ | ⟨hu, _, hv, _⟩)
  · exact huv (((rankOne_above_r F u).mp hu).trans ((rankOne_above_r F v).mp hv).symm)
  · exact huv (rankOne_lower_collision F x u v hx hu hv)

theorem rankTwo_separates_r (F : Five n) (x u v : Fin n)
    (hx : x = F.a ∨ x = F.b) (huv : u ≠ v) :
    ¬ Together (rankTwo F) x F.r u v := by
  rintro (⟨_, _, hu, hv⟩ | ⟨hu, _, hv, _⟩)
  · exact huv (((rankTwo_above_r F u).mp hu).trans ((rankTwo_above_r F v).mp hv).symm)
  · exact huv (rankTwo_lower_collision F x u v hx hu hv)

theorem rankOne_separates_s (F : Five n) (x u v : Fin n)
    (hx : x = F.a ∨ x = F.b) (huv : u ≠ v) :
    ¬ Together (rankOne F) x F.s u v := by
  rintro (⟨_, _, hu, _⟩ | ⟨hu, _, hv, _⟩)
  · exact rankOne_above_s F u hu
  · exact huv (rankOne_lower_collision F x u v hx hu hv)

theorem rankTwo_together_s (F : Five n) (x u v : Fin n)
    (hx : x = F.a ∨ x = F.b) (huv : u ≠ v) :
    Together (rankTwo F) x F.s u v ↔
      (u = F.r ∧ v = F.t) ∨ (u = F.t ∧ v = F.r) := by
  constructor
  · rintro (⟨_, _, hu, hv⟩ | ⟨hu, _, hv, _⟩)
    · have hu' := (rankTwo_above_s F u).mp hu
      have hv' := (rankTwo_above_s F v).mp hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all
    · exact (huv (rankTwo_lower_collision F x u v hx hu hv)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hx with rfl | rfl <;> left <;> simp <;> omega
    · rcases hx with rfl | rfl <;> left <;> simp <;> omega

theorem distance_r_invariant (W : Finset (Fin n) → ℝ) (F : Five n)
    (x : Fin n) (hx : x = F.a ∨ x = F.b) :
    distance W (rankOne F) x F.r = distance W (rankTwo F) x F.r := by
  classical
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hd : Distinct4 x F.r u v
  · have huv := hd.2.2.2.2.2
    simp [contribution, hd, rankOne_separates_r F x u v hx huv,
      rankTwo_separates_r F x u v hx huv]
  · simp [contribution, hd]

theorem contribution_s_loss (W : Finset (Fin n) → ℝ) (F : Five n)
    (x u v : Fin n) (hx : x = F.a ∨ x = F.b) :
    contribution W (rankOne F) x F.s u v - contribution W (rankTwo F) x F.s u v =
      (if u = F.r then if v = F.t then W {x, F.s, F.r, F.t} else 0 else 0) +
      (if u = F.t then if v = F.r then W {x, F.s, F.r, F.t} else 0 else 0) := by
  classical
  have hlegal : Distinct4 x F.s F.r F.t := by
    rcases hx with rfl | rfl
    · exact ⟨F.as_, F.ar, F.at_, Ne.symm F.rs, F.st, F.rt⟩
    · exact ⟨F.bs, F.br, F.bt, Ne.symm F.rs, F.st, F.rt⟩
  have hlegal' : Distinct4 x F.s F.t F.r := by
    rcases hx with rfl | rfl
    · exact ⟨F.as_, F.at_, F.ar, F.st, Ne.symm F.rs, Ne.symm F.rt⟩
    · exact ⟨F.bs, F.bt, F.br, F.st, Ne.symm F.rs, Ne.symm F.rt⟩
  by_cases hrt : u = F.r ∧ v = F.t
  · rcases hrt with ⟨rfl, rfl⟩
    have hs := rankOne_separates_s F x F.r F.t hx F.rt
    have ht := (rankTwo_together_s F x F.r F.t hx F.rt).mpr (Or.inl ⟨rfl,rfl⟩)
    simp [contribution, hlegal, hs, ht, F.rt]
  by_cases htr : u = F.t ∧ v = F.r
  · rcases htr with ⟨rfl, rfl⟩
    have hs := rankOne_separates_s F x F.t F.r hx (Ne.symm F.rt)
    have ht := (rankTwo_together_s F x F.t F.r hx (Ne.symm F.rt)).mpr
      (Or.inr ⟨rfl,rfl⟩)
    simp [contribution, hlegal', hs, ht, Ne.symm F.rt]
    apply congrArg W
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hz :
      (if u = F.r then if v = F.t then W {x, F.s, F.r, F.t} else 0 else 0) +
      (if u = F.t then if v = F.r then W {x, F.s, F.r, F.t} else 0 else 0) = 0 := by
    split_ifs <;> simp_all
  rw [hz]
  by_cases hd : Distinct4 x F.s u v
  · have huv := hd.2.2.2.2.2
    have hs := rankOne_separates_s F x u v hx huv
    have ht : ¬ Together (rankTwo F) x F.s u v := by
      rw [rankTwo_together_s F x u v hx huv]
      exact not_or.mpr ⟨hrt, htr⟩
    simp [contribution, hd, hs, ht]
  · simp [contribution, hd]

theorem distance_s_loss (W : Finset (Fin n) → ℝ) (F : Five n)
    (x : Fin n) (hx : x = F.a ∨ x = F.b) :
    distance W (rankOne F) x F.s - distance W (rankTwo F) x F.s =
      2 * W {x, F.s, F.r, F.t} := by
  classical
  unfold distance
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, contribution_s_loss W F x _ _ hx]
  simp only [Finset.sum_add_distrib]
  simp <;> ring

/-- The exact local switch identity, derived from genuine caterpillar ranks.
No hypothesis about the desired weight equality is used. -/
theorem local_defect_identity (W : Finset (Fin n) → ℝ) (F : Five n) :
    cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F =
      2 * (W {F.a, F.r, F.s, F.t} - W {F.b, F.r, F.s, F.t}) := by
  have har := distance_r_invariant W F F.a (Or.inl rfl)
  have hbr := distance_r_invariant W F F.b (Or.inr rfl)
  have has := distance_s_loss W F F.a (Or.inl rfl)
  have hbs := distance_s_loss W F F.b (Or.inr rfl)
  have hea : ({F.a, F.s, F.r, F.t} : Finset (Fin n)) = {F.a, F.r, F.s, F.t} := by
    ext z; simp; tauto
  have heb : ({F.b, F.s, F.r, F.t} : Finset (Fin n)) = {F.b, F.r, F.s, F.t} := by
    ext z; simp; tauto
  rw [hea] at has
  rw [heb] at hbs
  unfold cherryDefect
  linarith

theorem local_exchange (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) (F : Five n) :
    W {F.a, F.r, F.s, F.t} = W {F.b, F.r, F.s, F.t} := by
  have hd : Distinct4 F.a F.b F.r F.s :=
    ⟨F.ab, F.ar, F.as_, F.br, F.bs, F.rs⟩
  have h1 := h (rankOne F) (rankOne_injective F) F.a F.b F.r F.s hd (rankOne_first F)
  have h2 := h (rankTwo F) (rankTwo_injective F) F.a F.b F.r F.s hd (rankTwo_first F)
  have he := local_defect_identity W F
  unfold cherryDefect at he
  linarith

theorem local_witness (W : Finset (Fin n) → ℝ) (F : Five n)
    (hne : W {F.a, F.r, F.s, F.t} ≠ W {F.b, F.r, F.s, F.t}) :
    cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  have he := local_defect_identity W F
  by_contra h
  push_neg at h
  apply hne
  linarith [h.1, h.2]

end ConfidenceQDS
