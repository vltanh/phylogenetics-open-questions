module
public import RatioObstruction.Seed

public section
namespace RatioObstruction
set_option maxHeartbeats 0

lemma sum_nonneg_univ {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ ∑ x, f x := Finset.sum_nonneg (fun x _ => h x)

lemma zero_of_sum {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ x, 0 ≤ f x)
    (hz : ∑ x, f x = 0) (x : α) : f x = 0 := by
  classical
  have hl : f x ≤ ∑ y, f y :=
    Finset.single_le_sum (fun y _ => h y) (Finset.mem_univ x)
  exact le_antisymm (by simpa [hz] using hl) (h x)

lemma sum5_nonneg {t a b : ℕ} (f : Fin t → Fin a → Fin b → Fin b → Fin a → ℝ)
    (h : ∀ i u v w z, 0 ≤ f i u v w z) : 0 ≤ sum5 f := by
  exact sum_nonneg_univ _ (fun i => sum_nonneg_univ _ (fun u =>
    sum_nonneg_univ _ (fun v => sum_nonneg_univ _ (fun w =>
      sum_nonneg_univ _ (h i u v w)))))

lemma sum5_zero {t a b : ℕ} (f : Fin t → Fin a → Fin b → Fin b → Fin a → ℝ)
    (h : ∀ i u v w z, 0 ≤ f i u v w z) (hz : sum5 f = 0) :
    ∀ i u v w z, f i u v w z = 0 := by
  intro i u v w z
  have hi := zero_of_sum _ (fun i => sum_nonneg_univ _ (fun u =>
    sum_nonneg_univ _ (fun v => sum_nonneg_univ _ (fun w =>
      sum_nonneg_univ _ (h i u v w))))) hz i
  have hu := zero_of_sum _ (fun u => sum_nonneg_univ _ (fun v =>
    sum_nonneg_univ _ (fun w => sum_nonneg_univ _ (h i u v w)))) hi u
  have hv := zero_of_sum _ (fun v => sum_nonneg_univ _ (fun w =>
    sum_nonneg_univ _ (h i u v w))) hu v
  have hw := zero_of_sum _ (fun w => sum_nonneg_univ _ (h i u v w)) hv w
  exact zero_of_sum _ (h i u v w) hw z

/-- Each transversal quartet is repeated exactly enough times to cancel its seed weight. -/
lemma replication {t a b : ℕ}
    (f0 : Fin t → Fin a → Fin b → ℝ)
    (f1 : Fin t → Fin a → Fin a → ℝ)
    (f2 : Fin t → Fin b → Fin a → ℝ) :
    sum5 (fun i u v w z => (a:ℝ)*b*f0 i u w + (a:ℝ)^2*f1 i u z +
      (a:ℝ)*b*f2 i v z) =
    (a:ℝ)^2*(b:ℝ)^2*((∑ i, ∑ u, ∑ w, f0 i u w) +
      (∑ i, ∑ u, ∑ z, f1 i u z) + (∑ i, ∑ v, ∑ z, f2 i v z)) := by
  simp_rw [sum5,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

lemma lifted_good {t a b : ℕ} (c : Taxon t a b → Bool) :
    sum5 (fun i u v w z => seedGood ((a:ℝ)*b) ((a:ℝ)^2) (project c i u v w z)) =
      (a:ℝ)^2*(b:ℝ)^2*actualGood c := by
  simpa [seedGood,project,expanded] using replication
    (fun i u w => good4 (c (x0 i)) (c (x2 u)) (c x1) (c (x4 w)))
    (fun i u z => good4 (c (x0 i)) (c x1) (c (x2 u)) (c (x5 z)))
    (fun i v z => good4 (c (x0 i)) (c (x3 v)) (c x1) (c (x5 z)))

lemma lifted_bad {t a b : ℕ} (c : Taxon t a b → Bool) :
    sum5 (fun i u v w z => seedBad ((a:ℝ)*b) ((a:ℝ)^2) (project c i u v w z)) =
      (a:ℝ)^2*(b:ℝ)^2*actualBad c := by
  simpa [seedBad,project,expanded] using replication
    (fun i u w => bad4 (c (x0 i)) (c (x2 u)) (c x1) (c (x4 w)))
    (fun i u z => bad4 (c (x0 i)) (c x1) (c (x2 u)) (c (x5 z)))
    (fun i v z => bad4 (c (x0 i)) (c (x3 v)) (c x1) (c (x5 z)))

lemma lifted_identity {t a b : ℕ} (c : Taxon t a b → Bool) :
    sum5 (fun i u v w z => seedDeficit ((a:ℝ)*b) ((a:ℝ)^2) (project c i u v w z)) =
      (a:ℝ)^2*(b:ℝ)^2*liftedDeficit c := by
  calc
    _ = (4*((a:ℝ)*b)+(a:ℝ)^2) *
          sum5 (fun i u v w z => seedBad ((a:ℝ)*b) ((a:ℝ)^2) (project c i u v w z)) -
        (a:ℝ)^2 *
          sum5 (fun i u v w z => seedGood ((a:ℝ)*b) ((a:ℝ)^2) (project c i u v w z)) := by
      simp [sum5,seedDeficit,Finset.mul_sum,Finset.sum_sub_distrib]
    _ = _ := by rw [lifted_good,lifted_bad]; unfold liftedDeficit; ring

lemma clone_threshold (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) :
    0 < 4*((a:ℝ)*b)^2-((a:ℝ)*b)*(a:ℝ)^2-2*((a:ℝ)^2)^2 := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  calc
    _ = (a:ℝ)^2*(4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) := by ring
    _ > 0 := mul_pos (sq_pos_of_pos ha') h

lemma projections_coherent {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (c : Taxon t a b → Bool) :
    (∀ i u v w z, CoreSpecial (project c i u v w z)) ↔ Coherent c := by
  let i0 : Fin t := ⟨0,ht⟩
  let u0 : Fin a := ⟨0,ha⟩
  let v0 : Fin b := ⟨0,hb⟩
  constructor
  · intro h
    have hh (i : Fin t) (u : Fin a) (v w : Fin b) (z : Fin a) :
        c (x0 i) = c (x2 u) ∧ c (x2 u) = c (x3 v) ∧
        c x1 = c (x4 w) ∧ c (x4 w) = c (x5 z) := by
      simpa [CoreSpecial,project] using h i u v w z
    refine ⟨c (x0 i0),c x1,?_⟩
    intro x
    rcases x with i | x
    · change c (x0 i) = c (x0 i0)
      exact (hh i u0 v0 v0 u0).1.trans (hh i0 u0 v0 v0 u0).1.symm
    rcases x with x | x
    · cases x; rfl
    rcases x with u | x
    · change c (x2 u) = c (x0 i0)
      exact (hh i0 u v0 v0 u0).1.symm
    rcases x with v | x
    · change c (x3 v) = c (x0 i0)
      exact ((hh i0 u0 v v0 u0).1.trans (hh i0 u0 v v0 u0).2.1).symm
    rcases x with w | z
    · change c (x4 w) = c x1
      exact (hh i0 u0 v0 w u0).2.2.1.symm
    · change c (x5 z) = c x1
      exact ((hh i0 u0 v0 v0 z).2.2.1.trans (hh i0 u0 v0 v0 z).2.2.2).symm
  · rintro ⟨l,r,h⟩ i u v w z
    simp [CoreSpecial,project,h,target,x0,x1,x2,x3,x4,x5]

lemma coherent_nontrivial {t a b : ℕ} (c : Taxon t a b → Bool)
    (hc : Nontrivial c) : Coherent c ↔ IsTarget c := by
  constructor
  · rintro ⟨l,r,h⟩
    rcases hc with ⟨x,y,hxy⟩
    cases l <;> cases r
    · have : c x = c y := by simp [h]
      exact False.elim (hxy this)
    · left; funext z; simpa using h z
    · right; funext z; simpa using h z
    · have : c x = c y := by simp [h]
      exact False.elim (hxy this)
  · rintro (rfl | rfl)
    · exact ⟨false,true,by intro x; cases target x <;> rfl⟩
    · exact ⟨true,false,by intro x; dsimp only; cases target x <;> rfl⟩

theorem lifted_deficit_nonneg {t a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) (c : Taxon t a b → Bool) :
    0 ≤ liftedDeficit c := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hp := mul_pos ha' hb'
  have hq := sq_pos_of_pos ha'
  have hs := sum5_nonneg _ (fun i u v w z => seed_deficit_nonneg _ _ hp hq
    (le_of_lt (clone_threshold a b ha hb h)) (project c i u v w z))
  rw [lifted_identity] at hs
  exact nonneg_of_mul_nonneg_right hs (mul_pos hq (sq_pos_of_pos hb'))

theorem lifted_deficit_zero {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) (c : Taxon t a b → Bool) :
    liftedDeficit c = 0 ↔ Coherent c := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hp := mul_pos ha' hb'
  have hq := sq_pos_of_pos ha'
  have H := clone_threshold a b ha hb h
  rw [← projections_coherent ht ha hb c]
  constructor
  · intro hz i u v w z
    have hs : sum5 (fun i u v w z => seedDeficit ((a:ℝ)*b) ((a:ℝ)^2)
        (project c i u v w z)) = 0 := by rw [lifted_identity,hz,mul_zero]
    have hz' := sum5_zero _ (fun i u v w z =>
      seed_deficit_nonneg _ _ hp hq (le_of_lt H) _) hs i u v w z
    exact (seed_deficit_zero _ _ hp hq H _).mp hz'
  · intro hh
    have hs : sum5 (fun i u v w z => seedDeficit ((a:ℝ)*b) ((a:ℝ)^2)
        (project c i u v w z)) = 0 := by
      have hzero : (fun i u v w z => seedDeficit ((a:ℝ)*b) ((a:ℝ)^2)
          (project c i u v w z)) = fun _ _ _ _ _ => 0 := by
        funext i u v w z
        exact (seed_deficit_zero _ _ hp hq H _).mpr (hh i u v w z)
      rw [hzero]; simp [sum5]
    rw [lifted_identity] at hs
    exact (mul_eq_zero.mp hs).resolve_left (ne_of_gt (mul_pos hq (sq_pos_of_pos hb')))

lemma expanded_nonneg {t a b : ℕ} (f : Bool → Bool → Bool → Bool → ℝ)
    (hf : ∀ a b c d, 0 ≤ f a b c d) (c : Taxon t a b → Bool) : 0 ≤ expanded f c := by
  unfold expanded
  repeat' apply add_nonneg
  all_goals exact sum_nonneg_univ _ (fun i => sum_nonneg_univ _ (fun u =>
    sum_nonneg_univ _ (fun z => hf _ _ _ _)))

lemma target_values {t a b : ℕ} :
    actualGood (@target t a b) = 8*(t:ℝ)*a*b+2*(t:ℝ)*(a:ℝ)^2 ∧
    actualBad (@target t a b) = 2*(t:ℝ)*(a:ℝ)^2 := by
  constructor <;>
    simp [expanded,target,x0,x1,x2,x3,x4,x5,good4,bad4,cross] <;> ring

lemma good_complement {t a b : ℕ} (c : Taxon t a b → Bool) :
    actualGood (fun x => !(c x)) = actualGood c := by simp [expanded,good4_compl]
lemma bad_complement {t a b : ℕ} (c : Taxon t a b → Bool) :
    actualBad (fun x => !(c x)) = actualBad c := by simp [expanded,bad4_compl]

lemma actual_bad_positive {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) (c : Taxon t a b → Bool)
    (hc : Nontrivial c) : 0 < actualBad c := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hB := expanded_nonneg bad4 bad4_nonneg c
  have hG := expanded_nonneg good4 good4_nonneg c
  have hprod : 0 ≤ (a:ℝ)^2 * actualGood c := mul_nonneg (sq_nonneg _) hG
  have hD := lifted_deficit_nonneg ha hb h c
  by_contra hn
  have hz : actualBad c = 0 := le_antisymm (le_of_not_gt hn) hB
  have hd0 : liftedDeficit c = 0 := by unfold liftedDeficit at *; rw [hz] at *; nlinarith
  have htarget := (coherent_nontrivial c hc).mp ((lifted_deficit_zero ht ha hb h c).mp hd0)
  rcases htarget with rfl | rfl
  · rw [(target_values (t:=t) (a:=a) (b:=b)).2] at hz
    have : 0 < 2*(t:ℝ)*(a:ℝ)^2 := by positivity
    linarith
  · rw [bad_complement,(target_values (t:=t) (a:=a) (b:=b)).2] at hz
    have : 0 < 2*(t:ℝ)*(a:ℝ)^2 := by positivity
    linarith

/-- Unique maximizing split; no behavior of an approximate solver is postulated. -/
theorem unique_ratio {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) (c : Taxon t a b → Bool)
    (hc : Nontrivial c) :
    actualGood c / actualBad c ≤ (4*(a:ℝ)*b+(a:ℝ)^2)/(a:ℝ)^2 ∧
    (actualGood c / actualBad c = (4*(a:ℝ)*b+(a:ℝ)^2)/(a:ℝ)^2 ↔ IsTarget c) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hq : 0 < (a:ℝ)^2 := sq_pos_of_pos ha'
  have hB := actual_bad_positive ht ha hb h c hc
  constructor
  · rw [div_le_div_iff₀ hB hq]
    have := lifted_deficit_nonneg ha hb h c
    unfold liftedDeficit at this
    nlinarith
  · rw [div_eq_div_iff (ne_of_gt hB) (ne_of_gt hq)]
    have heq : actualGood c*(a:ℝ)^2 =
        (4*(a:ℝ)*b+(a:ℝ)^2)*actualBad c ↔ liftedDeficit c = 0 := by
      unfold liftedDeficit; constructor <;> intro h' <;> nlinarith
    rw [heq,lifted_deficit_zero ht ha hb h c,coherent_nontrivial c hc]

end RatioObstruction
