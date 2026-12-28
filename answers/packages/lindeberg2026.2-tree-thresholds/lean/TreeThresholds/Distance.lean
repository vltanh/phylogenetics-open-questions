module

public import TreeThresholds.Model

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} {d : X → X → ℕ} {e : Thresholds X} {h t : ℕ}
    {p q : Label X} {x y z : X}

lemma diameter_le : DistanceOfLabel d p ≤ t ↔
    ∀ x ∈ p.val, ∀ y ∈ p.val, d x y ≤ t :=
  ⟨fun hd _ hx _ hy => le_trans (le_sup_of_le hx (le_sup hy)) hd,
    fun ha => Finset.sup_le (fun x hx => Finset.sup_le (ha x hx))⟩

lemma pairs_le (d : X → X → ℕ) (hx : x ∈ p.val) (hy : y ∈ p.val) :
    d x y ≤ DistanceOfLabel d p :=
  diameter_le.mp le_rfl _ hx _ hy

lemma diameter_attained (d : X → X → ℕ) (p : Label X) :
    ∃ x ∈ p.val, ∃ y ∈ p.val, DistanceOfLabel d p = d x y := by
  have ne := card_pos.mp p.property.1
  obtain ⟨x,hx,e⟩ := sup_mem_of_nonempty (f:=fun a => p.val.sup (d a)) ne
  obtain ⟨y,hy,f⟩ := sup_mem_of_nonempty (f:=d x) ne
  exact ⟨x,hx,y,hy,(f.trans e).symm⟩

lemma bounded (hd : Ultrametric d h) (x y : X) : d x y ≤ h := by
  by_cases he : x = y
  · subst y
    exact (hd.1 x).le.trans (Nat.zero_le _)
  exact (hd.2.2.1 x y he).2

lemma within (hd : Ultrametric d h) (a : d x y ≤ t) (b : d y z ≤ t) :
    d x z ≤ t :=
  (hd.2.2.2 x y z).trans (max_le a b)

lemma zero (hd : Ultrametric d h) : d x y ≤ 0 ↔ x = y := by
  constructor
  · intro hh
    by_contra he
    exact (hd.2.2.1 _ _ he).1.not_ge hh
  rintro rfl
  exact (hd.1 x).le

lemma cross_le (hd : Ultrametric d h) (hp : DistanceOfLabel d p ≤ t)
    (hq : DistanceOfLabel d q ≤ t) (hx : x ∈ p.val) (hy : y ∈ q.val)
    (hc : d x y ≤ t) : ∀ a ∈ p.val, ∀ b ∈ q.val, d a b ≤ t := by
  intro a ha b hb
  exact within hd ((pairs_le d ha hx).trans hp) (within hd hc ((pairs_le d hy hb).trans hq))

lemma weak_cross (hd : Ultrametric d h) :
    WeakDistance d p q ↔ ∀ x ∈ p.val, ∀ y ∈ q.val, d x y ≤ DistanceOfLabel d q := by
  refine ⟨And.right,fun hxy => ⟨diameter_le.mpr ?_,hxy⟩⟩
  obtain ⟨z,hz⟩ := card_pos.mp q.property.1
  intro a ha b hb
  exact within hd (hxy _ ha z hz) ((hd.2.1 z b).le.trans (hxy b hb z hz))

lemma comparable_cross (hd : Ultrametric d h) (hx : x ∈ p.val) (hy : y ∈ q.val) :
    WeakDistance d p q ∨ WeakDistance d q p ↔
      d x y ≤ max (DistanceOfLabel d p) (DistanceOfLabel d q) := by
  constructor
  · rintro (h|h)
    · exact (h.2 _ hx _ hy).trans (le_max_right _ _)
    exact (hd.2.1 x y).le.trans ((h.2 _ hy _ hx).trans (le_max_left _ _))
  intro hc
  have hall := cross_le hd (le_max_left _ _) (le_max_right _ _) hx hy hc
  rcases le_total (DistanceOfLabel d p) (DistanceOfLabel d q) with hp|hq
  · rw [max_eq_right hp] at hall
    exact .inl ⟨hp,hall⟩
  rw [max_eq_left hq] at hall
  exact .inr ⟨hq,fun a ha b hb => (hd.2.1 _ _).le.trans (hall _ hb _ ha)⟩

lemma rev_weak (hd : Ultrametric d h) (hp : WeakDistance d p q) :
    WeakDistance d q p ↔ DistanceOfLabel d p = DistanceOfLabel d q := by
  refine ⟨fun hq => le_antisymm hp.1 hq.1,fun he => ⟨he.ge,?_⟩⟩
  intro x hx y hy
  exact (hd.2.1 _ _).le.trans ((hp.2 _ hy _ hx).trans he.ge)

lemma output_laws (hd : Ultrametric d h) : ThresholdLaws (OfDistance d) h := by
  refine ⟨fun _ _ => zero hd,bounded hd,fun _ => ⟨?_,?_,?_⟩,fun _ _ _ h => Nat.le_succ_of_le h⟩
  · exact fun a => (hd.1 a).le.trans (Nat.zero_le _)
  · exact fun h => (hd.2.1 _ _).le.trans h
  exact fun h₁ h₂ => within hd h₁ h₂

lemma input_laws (he : ThresholdLaws e h) :
    ∃ d, Ultrametric d h ∧ e = OfDistance d := by
  classical
  have join (a b : X) : ∃ t, e t a b := ⟨h,he.2.1 a b⟩
  let d (a b : X) := Nat.find (join a b)
  have at_d (a b : X) : e (d a b) a b := Nat.find_spec (join a b)
  have eq (t : ℕ) (a b : X) : e t a b ↔ d a b ≤ t := by
    refine ⟨fun hy => Nat.find_min' (join a b) hy,?_⟩
    intro ht
    exact Nat.le_induction (motive:=fun t _ => e t a b) (at_d a b)
      (fun t _ ih => he.2.2.2 t _ _ ih) t ht
  refine ⟨d,⟨?_,?_,?_,?_⟩,funext fun t => funext fun a => funext fun b => propext (eq t a b)⟩
  · intro a
    exact Nat.eq_zero_of_le_zero ((eq 0 a a).mp ((he.1 a a).mpr rfl))
  · intro a b
    exact le_antisymm ((eq _ _ _).mp ((he.2.2.1 _).symm (at_d b a)))
      ((eq _ _ _).mp ((he.2.2.1 _).symm (at_d a b)))
  · intro a b hn
    exact ⟨lt_of_not_ge (fun hl => hn ((he.1 a b).mp ((eq 0 a b).mpr hl))),
      (eq h a b).mp (he.2.1 _ _)⟩
  intro a b c
  exact (eq _ a c).mp ((he.2.2.1 _).trans ((eq _ a b).mpr (le_max_left _ _))
    ((eq _ b c).mpr (le_max_right _ _)))

lemma at_iff : At (OfDistance d) t p ↔ DistanceOfLabel d p ≤ t := diameter_le.symm

lemma strict_iff (u v : ℕ) : (¬ v ≤ 0) ∧ (∀ t, v ≤ t+1 → u ≤ t) ↔ u < v := by
  constructor
  · rintro ⟨h,k⟩
    have := k (v-1) (by omega)
    omega
  intro h
  exact ⟨by omega,fun _ _ => by omega⟩

variable [DecidableEq X] {i : Input X}

lemma constraints_iff (hd : Ultrametric d h) :
    ThresholdConstraints i (OfDistance d) ↔ SatisfiesDistance i d := by
  unfold ThresholdConstraints
  simp only [at_iff,OfDistance]
  constructor
  · rintro ⟨raw,inc,comp⟩
    refine ⟨?_,?_,?_⟩
    · intro p q hpq
      obtain ⟨hraw,hret,hstr⟩ := raw _ _ hpq
      have hweak := (weak_cross (p:=p) (q:=q) hd).mpr (hraw _ le_rfl)
      exact ⟨hweak,fun k => le_antisymm hweak.1 (hret k _ le_rfl),
        fun k => (strict_iff _ _).mp (hstr k)⟩
    · intro p q hpq a ha b hb
      obtain ⟨hn,k⟩ := inc _ _ hpq _ ha _ hb
      exact (strict_iff _ _).mp ⟨hn,fun t ht => max_le (k t ht).1 (k t ht).2⟩
    intro p q hpq
    obtain ⟨a,ha⟩ := card_pos.mp p.property.1
    obtain ⟨b,hb⟩ := card_pos.mp q.property.1
    exact (comparable_cross hd ha hb).mpr (comp p q hpq _ (le_max_left _ _) (le_max_right _ _)
      _ ha _ hb)
  rintro ⟨raw,inc,comp⟩
  refine ⟨?_,?_,?_⟩
  · intro p q hpq
    obtain ⟨hraw,hret,hstr⟩ := raw _ _ hpq
    exact ⟨fun _ ht _ ha _ hb => (hraw.2 _ ha _ hb).trans ht,
      fun k _ ht => (hret k).ge.trans ht,fun k => (strict_iff _ _).mpr (hstr k)⟩
  · intro p q hpq a ha b hb
    obtain ⟨hn,k⟩ := (strict_iff _ _).mpr (inc _ _ hpq _ ha _ hb)
    exact ⟨hn,fun t ht => max_le_iff.mp (k t ht)⟩
  intro p q hpq t hp hq a ha b hb
  exact ((comparable_cross hd ha hb).mp (comp _ _ hpq)).trans (max_le hp hq)

/-- `thm:threshold` Threshold classes and their first merge levels. -/
theorem thresholds_equivalent_to_distances (i : Input X) (h : Nat) :
    (∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e) ↔
      ∃ d, Ultrametric d h ∧ SatisfiesDistance i d := by
  constructor
  · rintro ⟨e,he,hc⟩
    obtain ⟨d,hd,rfl⟩ := input_laws he
    exact ⟨d,hd,(constraints_iff hd).mp hc⟩
  rintro ⟨d,hd,hc⟩
  exact ⟨OfDistance d,output_laws hd,(constraints_iff hd).mpr hc⟩

end TreeThresholdsDraft.Proof
