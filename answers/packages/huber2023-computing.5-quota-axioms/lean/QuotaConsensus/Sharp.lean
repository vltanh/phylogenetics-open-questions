module

public import QuotaConsensus.Repair

@[expose] public section

namespace QuotaConsensus
open Finset

local instance (a : SP (Fin 4)) : Decidable (Valid a) := by
  unfold Valid
  infer_instance

local instance (a b : SP (Fin 4)) : Decidable (Below a b) := by
  unfold Below
  infer_instance

local instance (a b : SP (Fin 4)) : Decidable (PairOK a b) := by
  unfold PairOK ExactlyOne
  infer_instance

local instance (a b c : SP (Fin 4)) : Decidable (Forbidden a b c) := by
  unfold Forbidden
  infer_instance

private theorem compatible_of_checked_ballot (F : System (Fin 4))
    (hv : ∀ a : F, Valid a.val) (hr : (univ, ∅) ∈ F)
    (ht : ∀ x : Fin 4, ({x}, ∅) ∈ F)
    (hs : ∀ a : F, a.val.2 ≠ ∅ → stem a.val ∈ F)
    (hp : ∀ a b : F, a.val ≠ b.val → PairOK a.val b.val)
    (hf : ∀ a b c : F, ¬Forbidden a.val b.val c.val) : Compatible F :=
  ⟨fun a ha => hv ⟨a, ha⟩, hr, ht, fun a ha => hs ⟨a, ha⟩,
    fun a ha b hb => hp ⟨a, ha⟩ ⟨b, hb⟩,
    fun a ha b hb c hc => hf ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩⟩

section FiniteWitnesses
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem base_ok : Compatible base := by apply compatible_of_checked_ballot <;> decide
theorem treeA_ok : Compatible treeA := by apply compatible_of_checked_ballot <;> decide
theorem treeB_ok : Compatible treeB := by apply compatible_of_checked_ballot <;> decide
theorem omitA_ok : Compatible omitA := by apply compatible_of_checked_ballot <;> decide
theorem omitB_ok : Compatible omitB := by apply compatible_of_checked_ballot <;> decide
theorem omitC_ok : Compatible omitC := by apply compatible_of_checked_ballot <;> decide
theorem dependency_ok : Compatible dependency := by apply compatible_of_checked_ballot <;> decide
theorem dependencyCluster_ok : Compatible dependencyCluster := by
  apply compatible_of_checked_ballot <;> decide
theorem dependencyOther_ok : Compatible dependencyOther := by
  apply compatible_of_checked_ballot <;> decide

end FiniteWitnesses

theorem trees_bad : ¬PairOK ta tb := by decide
theorem triples_bad : Forbidden ra rb rc := by decide

def twoWeight (r : ℚ) (i : Fin 2) : ℚ := if i = 0 then r else 1 - r
def trees (i : Fin 2) : System (Fin 4) := if i = 0 then treeA else treeB
def depProfile (i : Fin 2) : System (Fin 4) := if i = 0 then dependency else base
def triples (i : Fin 3) : System (Fin 4) :=
  if i = 0 then omitA else if i = 1 then omitB else omitC
def thirds (_ : Fin 3) : ℚ := 1 / 3

theorem twoWeight_ok {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Weights (twoWeight r) := by
  constructor
  · intro i
    fin_cases i <;> simp [twoWeight] <;> linarith
  · norm_num [twoWeight, Fin.sum_univ_succ]

theorem thirds_ok : Weights thirds := by
  constructor
  · intro i; norm_num [thirds]
  · norm_num [thirds, Fin.sum_univ_succ]

theorem trees_ok : ∀ i, Compatible (trees i) := by
  intro i; fin_cases i
  · simpa [trees] using treeA_ok
  · simpa [trees] using treeB_ok

theorem depProfile_ok : ∀ i, Compatible (depProfile i) := by
  intro i; fin_cases i
  · simpa [depProfile] using dependency_ok
  · simpa [depProfile] using base_ok

theorem triples_ok : ∀ i, Compatible (triples i) := by
  intro i; fin_cases i
  · simpa [triples] using omitA_ok
  · simpa [triples] using omitB_ok
  · simpa [triples] using omitC_ok

theorem support_ta (r : ℚ) : support trees (twoWeight r) ta = r := by
  have hA : ta ∈ treeA := by decide
  have hB : ta ∉ treeB := by decide
  norm_num [support, trees, twoWeight, hA, hB, Fin.sum_univ_succ]
theorem support_tb (r : ℚ) : support trees (twoWeight r) tb = 1 - r := by
  have hA : tb ∉ treeA := by decide
  have hB : tb ∈ treeB := by decide
  norm_num [support, trees, twoWeight, hA, hB, Fin.sum_univ_succ]
theorem support_ra : support triples thirds ra = 2 / 3 := by
  norm_num [support, triples, thirds, omitA, omitB, omitC, base, ra, rb, rc,
    Fin.sum_univ_succ]
theorem support_rb : support triples thirds rb = 2 / 3 := by
  norm_num [support, triples, thirds, omitA, omitB, omitC, base, ra, rb, rc,
    Fin.sum_univ_succ]
theorem support_rc : support triples thirds rc = 2 / 3 := by
  norm_num [support, triples, thirds, omitA, omitB, omitC, base, ra, rb, rc,
    Fin.sum_univ_succ]
theorem support_dep (r : ℚ) : support depProfile (twoWeight r) dep = r := by
  norm_num [support, depProfile, twoWeight, dependency, base, dep, stem,
    Fin.sum_univ_succ]
theorem support_dep_stem (r : ℚ) : support depProfile (twoWeight r) (stem dep) = r := by
  have hA : stem dep ∈ dependency := by decide
  have hB : stem dep ∉ base := by decide
  norm_num [support, depProfile, twoWeight, hA, hB, Fin.sum_univ_succ]

theorem below_half_fails {p q : ℚ} (hp : p < 1 / 2) :
    ¬Compatible (consensus trees (twoWeight (1 / 2)) p q) := by
  intro hc
  have ha : ta ∈ consensus trees (twoWeight (1 / 2)) p q := by
    rw [mem_consensus, support_ta]
    simpa [quota, ta] using hp
  have hb : tb ∈ consensus trees (twoWeight (1 / 2)) p q := by
    rw [mem_consensus, support_tb]
    norm_num [quota, tb]
    exact hp
  exact trees_bad (hc.pairs ta ha tb hb (by decide))

theorem below_two_thirds_fails {p q : ℚ} (hq : q < 2 / 3) :
    ¬Compatible (consensus triples thirds p q) := by
  intro hc
  have ha : ra ∈ consensus triples thirds p q := by
    rw [mem_consensus, support_ra]; simpa [quota, ra] using hq
  have hb : rb ∈ consensus triples thirds p q := by
    rw [mem_consensus, support_rb]; simpa [quota, rb] using hq
  have hd : rc ∈ consensus triples thirds p q := by
    rw [mem_consensus, support_rc]; simpa [quota, rc] using hq
  exact hc.triples ra ha rb hb rc hd triples_bad

theorem reversed_quotas_fail {p q : ℚ} (hpq : q < p) :
    ¬Compatible (consensus depProfile (twoWeight ((p + q) / 2)) p q) := by
  intro hc
  have ha : dep ∈ consensus depProfile (twoWeight ((p + q) / 2)) p q := by
    rw [mem_consensus, support_dep]
    norm_num [quota, dep]
    linarith
  have hs := hc.stems dep ha (by decide)
  rw [mem_consensus, support_dep_stem] at hs
  norm_num [quota, stem] at hs
  linarith

/-- Exact universal domain for rational quotas and arbitrary rational weighted profiles. -/
theorem universal_iff {p q : ℚ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Universal p q ↔ (1 / 2 ≤ p ∧ 2 / 3 ≤ q ∧ p ≤ q) := by
  constructor
  · intro hu
    have hp : (1 : ℚ) / 2 ≤ p := by
      by_contra hn
      exact below_half_fails (lt_of_not_ge hn)
        (hu 4 2 trees (twoWeight (1 / 2)) (twoWeight_ok (by norm_num) (by norm_num)) trees_ok)
    have hq : (2 : ℚ) / 3 ≤ q := by
      by_contra hn
      exact below_two_thirds_fails (lt_of_not_ge hn)
        (hu 4 3 triples thirds thirds_ok triples_ok)
    have hpq : p ≤ q := by
      by_contra hn
      have hr0 : 0 ≤ (p + q) / 2 := by linarith only [hp0, hq0]
      have hr1 : (p + q) / 2 ≤ 1 := by linarith
      exact reversed_quotas_fail (lt_of_not_ge hn)
        (hu 4 2 depProfile (twoWeight ((p + q) / 2))
          (twoWeight_ok hr0 hr1) depProfile_ok)
    exact ⟨hp, hq, hpq⟩
  · rintro ⟨hp, hq, hpq⟩ n m P w hw hP
    exact consensus_compatible hw hP hp hq hpq hp1 hq1

theorem distinctProfile_ok : ∀ i, Compatible (distinctProfile i) := by
  intro i; fin_cases i
  · simpa [distinctProfile] using dependency_ok
  · simpa [distinctProfile] using dependencyCluster_ok
  · simpa [distinctProfile] using dependencyOther_ok
  · simpa [distinctProfile] using base_ok

theorem distinctProfile_injective : Function.Injective distinctProfile := by decide

theorem quarters_ok : Weights quarters := by
  constructor
  · intro i; norm_num [quarters]
  · norm_num [quarters, Fin.sum_univ_succ]

theorem published_lemma_counterexample :
    ¬Compatible (consensus distinctProfile quarters (3 / 4) (2 / 3)) := by
  have hA : support distinctProfile quarters dep = 3 / 4 := by
    norm_num [support, distinctProfile, quarters, dependency, dependencyCluster,
      dependencyOther, depCluster, depOther, dep, stem, base, Fin.sum_univ_succ]
  have hS : support distinctProfile quarters (stem dep) = 3 / 4 := by
    have h₀ : stem dep ∈ dependency := by decide
    have h₁ : stem dep ∈ dependencyCluster := by decide
    have h₂ : stem dep ∈ dependencyOther := by decide
    have h₃ : stem dep ∉ base := by decide
    norm_num [support, distinctProfile, quarters, h₀, h₁, h₂, h₃, Fin.sum_univ_succ]
  intro hc
  have ha : dep ∈ consensus distinctProfile quarters (3 / 4) (2 / 3) := by
    rw [mem_consensus, hA]; norm_num [quota, dep]
  have hs := hc.stems dep ha (by decide)
  rw [mem_consensus, hS] at hs
  norm_num [quota, stem] at hs

end QuotaConsensus
