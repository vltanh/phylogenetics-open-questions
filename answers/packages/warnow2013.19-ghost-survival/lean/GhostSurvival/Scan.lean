module
public import GhostSurvival.Power

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

section
variable {m : ℕ}

private lemma get_rank (dates : Fin m → ℝ) (u : ℕ) (hm : u < m) : ∃ t, RankDate dates u t := by
  let F := univ.filter (fun i => u+1 ≤ (univ.filter fun j => dates j ≤ dates i).card)
  have ne : F.Nonempty := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ dates
      (show (univ : Finset (Fin m)).Nonempty from ⟨⟨u,hm⟩,mem_univ _⟩)
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [filter_true_of_mem hi,card_univ,Fintype.card_fin]
    exact hm
  obtain ⟨i,hi,first⟩ := exists_min_image F dates ne
  refine ⟨dates i,?_,(mem_filter.mp hi).2⟩
  by_contra! bad
  let E := univ.filter (fun j => dates j < dates i)
  obtain ⟨k,hk,high⟩ := exists_max_image E dates (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) bad))
  have sub : E ⊆ univ.filter (fun j => dates j ≤ dates k) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,high x hx⟩
  have yes : k ∈ F := mem_filter.mpr ⟨mem_univ _,bad.trans_le (card_le_card sub)⟩
  exact (mem_filter.mp hk).2.not_ge (first k yes)

private lemma rank_le {t s : ℝ} {dates : Fin m → ℝ} {u : ℕ}
    (a : RankDate dates u t) (b : RankDate dates u s) : t ≤ s := by
  by_contra! bad
  have sub : (univ.filter fun i => dates i ≤ s) ⊆ univ.filter fun i => dates i < t :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hi).2 bad⟩
  exact Nat.not_succ_le_self _ (b.2.trans ((card_le_card sub).trans a.1))
end

theorem unique_cutoff {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (size : 3 ≤ Fintype.card X) (reported : Pair X → Fin m → ℝ) (h : ℝ) (u : ℕ) (hu : u < m) :
    ∃! s, Cutoff reported u h s := by
  choose rank ok using fun p => get_rank (reported p) u hu
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨q,_⟩ := clean_pair size x
  obtain ⟨p,_,high⟩ := exists_max_image univ rank (show (univ : Finset (Pair X)).Nonempty from
    ⟨q,mem_univ _⟩)
  refine ⟨rank p+h,⟨rank,ok,fun r => add_le_add_left (high r (mem_univ _)) _,p,rfl⟩,?_⟩
  rintro s ⟨a,b,c,r,rfl⟩
  exact le_antisymm (add_le_add_left ((rank_le (b r) (ok r)).trans (high r (mem_univ _))) _)
    ((add_le_add_left (rank_le (ok p) (b p)) _).trans (c p))

theorem finite_scan {X : Type} {m : ℕ} (reported : Pair X → Fin m → ℝ) (s e : ℝ) :
    Rejects reported s e ↔
      ∃ p q t, s ≤ t ∧ (t = s ∨ (∃ i, t = reported p i) ∨ ∃ i, t = reported q i) ∧
        4*e < |crossProduct (dateSurvival reported) p q s t| := by
  constructor
  · rintro ⟨p,q,t,hs,hit⟩
    let U := insert s ((univ.image (reported p) ∪ univ.image (reported q)).filter fun x => x ≤ t)
    have inside : s ∈ U := mem_insert_self _ _
    obtain ⟨z,hz,last⟩ := exists_max_image U id ⟨s,inside⟩
    have upper : z ≤ t := by
      rcases mem_insert.mp hz with rfl|h
      · exact hs
      exact (mem_filter.mp h).2
    have value (r : Pair X) (incl : r = p ∨ r = q) :
        dateSurvival reported r z = dateSurvival reported r t := by
      have iff (i : Fin m) : z < reported r i ↔ t < reported r i := by
        refine ⟨?_,fun h => upper.trans_lt h⟩
        intro h
        by_contra! bad
        have mem : reported r i ∈ U := by
          apply mem_insert_of_mem
          apply mem_filter.mpr
          refine ⟨?_,bad⟩
          rcases incl with rfl|rfl
          · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
          exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
        exact h.not_ge (last _ mem)
      simp [dateSurvival,iff]
    refine ⟨p,q,z,last s inside,?_,?_⟩
    · simpa [U,upper,eq_comm] using hz
    unfold GhostSurvival.crossProduct
    rw [value q (.inr rfl),value p (.inl rfl)]
    exact hit
  rintro ⟨p,q,t,le,_,hit⟩
  exact ⟨p,q,t,le,hit⟩

theorem one_donor_power {X : Type} [DecidableEq X] {m : ℕ} (hm : 0 < m) (G : GhostModel X)
    (dates reported : Pair X → Fin m → ℝ) (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, G.base.root ≤ dates p i)
    (cont : ∀ p, Continuous (observedSurvival G p))
    (modulus : ∀ p t, |observedSurvival G p (t+h) - observedSurvival G p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - observedSurvival G p t| ≤ delta)
    (p q : Pair X) (hp : G.recipient ∉ p.val) (hq : G.recipient ∈ q.val)
    (signal : let e := errorAllowance delta cap h u m
              8*e < G.base.native p G.base.root * G.inheritance *
                (1 - G.base.ancestral G.donorAge - (e + cap*h + (u:ℝ)/m)/(1-G.inheritance))) :
    Rejects reported s (errorAllowance delta cap h u m) := by
  rw [observed_eq] at cont modulus empirical
  apply mixture_power hm (singletonLaw G) dates reported delta cap h s u clock bound spans cont
    modulus empirical p q hp hq G.donorAge G.donor_old.le
  have eq : (singletonLaw G).total = G.inheritance := by simp [BasalMixture.total,singletonLaw]
  dsimp only
  rw [← observed_eq,eq,show (singletonLaw G).base = G.base from rfl,
    (ghost_determinant G p q hp hq G.base.root G.donorAge le_rfl G.donor_old le_rfl).1,
    G.base.ancestral_at_root]
  dsimp only at signal
  rw [mul_sub _ _ (_ / _)] at signal
  exact (lt_sub_iff_add_lt).mp signal

end GhostSurvivalProof
