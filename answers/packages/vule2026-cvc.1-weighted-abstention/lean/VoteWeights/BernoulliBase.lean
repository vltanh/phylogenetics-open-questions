module

public import VoteWeights.NetDefs

public noncomputable section

namespace VoteWeights

open Finset
open scoped Classical

theorem binMass_sum (n : ℕ) (q : ℝ) : ∑ i ∈ range (n + 1), binMass n q i = 1 := by
  have h := add_pow q (1 - q) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  unfold binMass
  ring

theorem binMass_nonneg (n : ℕ) (q : ℝ) (i : ℕ) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ binMass n q i := by
  unfold binMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _))
    (pow_nonneg (sub_nonneg.mpr hq.2) _)

theorem binTail_nonneg (n : ℕ) (q t : ℝ) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ binTail n q t := by
  exact sum_nonneg fun i _ => binMass_nonneg n q i hq

theorem binTail_le_one (n : ℕ) (q t : ℝ) (hq : q ∈ Set.Icc 0 1) :
    binTail n q t ≤ 1 := by
  apply le_trans _ (binMass_sum n q).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _ => binMass_nonneg n q i hq

variable {E : Type} [DecidableEq E]

theorem graphMass_nonneg (U : Finset E) (p : E → ℝ) (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (G : Finset E) (hG : G ⊆ U) : 0 ≤ graphMass U p G := by
  exact mul_nonneg (prod_nonneg fun e he => (hp e (hG he)).1)
    (prod_nonneg fun e he => sub_nonneg.mpr (hp e (mem_sdiff.mp he).1).2)

theorem graphMass_sum (U : Finset E) (p : E → ℝ) :
    ∑ G ∈ U.powerset, graphMass U p G = 1 := by
  unfold graphMass
  rw [← prod_add p (fun e => 1 - p e)]
  simp

theorem chance_eq_sum (U : Finset E) (p : E → ℝ) (ev : Finset E → Prop) [DecidablePred ev] :
    chance U p ev = ∑ G ∈ U.powerset.filter ev, graphMass U p G := by
  unfold chance
  congr 2

theorem chance_true (U : Finset E) (p : E → ℝ) : chance U p (fun _ => True) = 1 := by
  simpa [chance] using graphMass_sum U p

theorem chance_nonneg (U : Finset E) (p : E → ℝ) (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (ev : Finset E → Prop) : 0 ≤ chance U p ev := by
  exact sum_nonneg fun G hG =>
    graphMass_nonneg U p hp G (mem_powerset.mp (mem_filter.mp hG).1)

theorem chance_le_one (U : Finset E) (p : E → ℝ) (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (ev : Finset E → Prop) : chance U p ev ≤ 1 := by
  apply le_trans _ (graphMass_sum U p).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun G hG _ =>
    graphMass_nonneg U p hp G (mem_powerset.mp hG)

theorem chance_mono (U : Finset E) (p : E → ℝ) (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (ev ev' : Finset E → Prop) (h : ∀ G, G ⊆ U → ev G → ev' G) :
    chance U p ev ≤ chance U p ev' := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro G hG
    obtain ⟨m, e⟩ := mem_filter.mp hG
    exact mem_filter.mpr ⟨m, h G (mem_powerset.mp m) e⟩
  · intro G hG _
    exact graphMass_nonneg U p hp G (mem_powerset.mp (mem_filter.mp hG).1)

theorem chance_not (U : Finset E) (p : E → ℝ) (ev : Finset E → Prop) :
    chance U p (fun G => ¬ ev G) = 1 - chance U p ev := by
  rw [eq_sub_iff_add_eq', ← graphMass_sum U p]
  rw [chance_eq_sum U p ev, chance_eq_sum U p (fun G => ¬ ev G)]
  exact sum_filter_add_sum_filter_not U.powerset ev (graphMass U p)

theorem chance_or_le (U : Finset E) (p : E → ℝ) (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (ev ev' : Finset E → Prop) :
    chance U p (fun G => ev G ∨ ev' G) ≤ chance U p ev + chance U p ev' := by
  simp only [chance, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro G hG
  have nn := graphMass_nonneg U p hp G (mem_powerset.mp hG)
  by_cases a : ev G <;> by_cases b : ev' G <;> simp [a, b, nn]

theorem chance_union_le {ι : Type*} (U : Finset E) (p : E → ℝ)
    (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1) (I : Finset ι) (ev : ι → Finset E → Prop) :
    chance U p (fun G => ∃ i ∈ I, ev i G) ≤ ∑ i ∈ I, chance U p (ev i) := by
  induction I using Finset.induction_on with
  | empty => simp [chance]
  | @insert i I hi ih =>
    rw [sum_insert hi]
    simp only [exists_mem_insert]
    exact (chance_or_le U p hp _ _).trans (add_le_add le_rfl ih)

private theorem graphMass_split (A B G : Finset E) (p : E → ℝ)
    (sep : Disjoint A B) (hG : G ⊆ A ∪ B) :
    graphMass (A ∪ B) p G = graphMass A p (G ∩ A) * graphMass B p (G ∩ B) := by
  have pieces : G ∩ A ∪ G ∩ B = G := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hG]
  have other : (A ∪ B) \ G = (A \ (G ∩ A)) ∪ (B \ (G ∩ B)) := by
    ext
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have d₁ : Disjoint (G ∩ A) (G ∩ B) :=
    sep.mono inter_subset_right inter_subset_right
  have d₂ : Disjoint (A \ (G ∩ A)) (B \ (G ∩ B)) :=
    sep.mono sdiff_subset sdiff_subset
  have hits := prod_union d₁ (f := p)
  rw [pieces] at hits
  unfold graphMass
  rw [other, prod_union d₂, hits]
  ring

private theorem chance_split (A B : Finset E) (p : E → ℝ) (sep : Disjoint A B)
    (ev ev' : Finset E → Prop) :
    chance (A ∪ B) p (fun G => ev (G ∩ A) ∧ ev' (G ∩ B)) =
      chance A p ev * chance B p ev' := by
  have restrict (X Y : Finset E) (hx : X ⊆ A) (hy : Y ⊆ B) :
      ((X ∪ Y) ∩ A, (X ∪ Y) ∩ B) = (X, Y) := by
    rw [disjoint_left] at sep
    apply Prod.ext <;> dsimp only <;> ext e <;>
      simp only [mem_inter, mem_union] <;> grind
  rw [chance_eq_sum (A ∪ B) p (fun G => ev (G ∩ A) ∧ ev' (G ∩ B))]
  unfold chance
  rw [sum_mul_sum, ← sum_product']
  apply sum_bij' (fun G _ => (G ∩ A, G ∩ B)) (fun z _ => z.1 ∪ z.2)
  · intro G hG
    obtain ⟨_, ha, hb⟩ := mem_filter.mp hG
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ha⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hb⟩⟩
  · rintro ⟨X, Y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    have x := mem_powerset.mp hx
    have y := mem_powerset.mp hy
    have eq := restrict X Y x y
    rw [Prod.mk.injEq] at eq
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union x y), ?_⟩
    simpa only [eq.1, eq.2] using And.intro ex ey
  · intro G hG
    exact (inter_union_distrib_left ..).symm.trans
      (inter_eq_left.mpr (mem_powerset.mp (mem_filter.mp hG).1))
  · rintro ⟨X, Y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    exact restrict X Y (mem_powerset.mp (mem_filter.mp hx).1)
      (mem_powerset.mp (mem_filter.mp hy).1)
  · intro G hG
    exact graphMass_split A B G p sep (mem_powerset.mp (mem_filter.mp hG).1)

theorem chance_inter (U : Finset E) (p : E → ℝ) (D : Finset E) (h : D ⊆ U)
    (ev : Finset E → Prop) :
    chance U p (fun G => ev (G ∩ D)) = chance D p ev := by
  have act := chance_split D (U \ D) p disjoint_sdiff ev (fun _ => True)
  rw [union_sdiff_of_subset h, chance_true, mul_one] at act
  simpa only [and_true] using act

theorem chance_independent (U : Finset E) (p : E → ℝ) (A B : Finset E)
    (ha : A ⊆ U) (hb : B ⊆ U) (sep : Disjoint A B)
    (ev ev' : Finset E → Prop) :
    chance U p (fun G => ev (G ∩ A) ∧ ev' (G ∩ B)) =
      chance U p (fun G => ev (G ∩ A)) * chance U p (fun G => ev' (G ∩ B)) := by
  rw [chance_inter U p A ha ev, chance_inter U p B hb ev', ← chance_split A B p sep]
  have both := chance_inter U p (A ∪ B) (union_subset ha hb)
    (fun G => ev (G ∩ A) ∧ ev' (G ∩ B))
  simpa only [inter_assoc, inter_eq_right.mpr (show A ⊆ A ∪ B from subset_union_left),
    inter_eq_right.mpr (show B ⊆ A ∪ B from subset_union_right)] using both

private theorem graphMass_constant (D : Finset E) (p : E → ℝ) (q : ℝ)
    (h : ∀ e ∈ D, p e = q) (G : Finset E) (hg : G ⊆ D) :
    graphMass D p G = q ^ G.card * (1 - q) ^ (D.card - G.card) := by
  have hits : (∏ e ∈ G, p e) = ∏ _e ∈ G, q :=
    prod_congr rfl (fun e he => h e (hg he))
  have misses : (∏ e ∈ D \ G, (1 - p e)) = ∏ _e ∈ D \ G, (1 - q) :=
    prod_congr rfl fun e he => by rw [h e (mem_sdiff.mp he).1]
  rw [graphMass, hits, misses, prod_const, prod_const, card_sdiff_of_subset hg]

theorem chance_binTail (U : Finset E) (p : E → ℝ) (D : Finset E) (q t : ℝ)
    (hDU : D ⊆ U) (h : ∀ e ∈ D, p e = q) :
    chance U p (fun G => ((G ∩ D).card : ℝ) ≤ t) = binTail D.card q t := by
  rw [chance_inter U p D hDU (fun G => (G.card : ℝ) ≤ t)]
  rw [chance_eq_sum D p (fun G => (G.card : ℝ) ≤ t), sum_filter, binTail, sum_filter]
  let f := fun i : ℕ => if (i : ℝ) ≤ t then q ^ i * (1 - q) ^ (D.card - i) else 0
  trans ∑ G ∈ D.powerset, f G.card
  · apply sum_congr rfl
    intro G hg
    rw [graphMass_constant D p q h G (mem_powerset.mp hg)]
  rw [sum_powerset_apply_card]
  apply sum_congr rfl
  intro i _
  simp only [f, nsmul_eq_mul, binMass, mul_ite, mul_zero, mul_assoc]

theorem chance_no_hits (U : Finset E) (p : E → ℝ) (D : Finset E) (q : ℝ)
    (hDU : D ⊆ U) (h : ∀ e ∈ D, p e = q) :
    chance U p (fun G => G ∩ D = ∅) = (1 - q) ^ D.card := by
  rw [chance_inter U p D hDU (fun G => G = ∅)]
  rw [chance_eq_sum D p (fun G => G = ∅), sum_filter, sum_ite_eq',
    ite_eq_left (mem_powerset.mpr (empty_subset D))]
  simp [graphMass_constant D p q h ∅ (empty_subset D)]

end VoteWeights
