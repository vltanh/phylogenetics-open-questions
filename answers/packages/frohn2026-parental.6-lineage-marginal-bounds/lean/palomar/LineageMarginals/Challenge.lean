module

public import LineageMarginals.PassDefs

@[expose] public section

namespace LineageMarginalsChallenge

open LineageMarginals

theorem factor_projection (N : Network) (hN : N.TreeChild) (S : Finset ℕ)
    (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P)
    (mu : Marginals) (hm : feasible N (factorRegions N) S label P mu) :
    ∃ p : PPS, p.feasible N S label false ∧
      (∀ pin ∈ P, p.a pin.1 pin.2.1 = if pin.2.2 then 1 else 0) ∧
      p.objective N S = objective N (factorRegions N) S mu := by
  sorry

theorem deterministic_lift (N : Network) (R : Regions) (hR : R.coversScopes N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin)
    (x : Configuration) (hx : legal N S label P x) :
    ∃ mu, feasible N R S label P mu ∧ objective N R S mu = (globalCost N x : ℚ) := by
  sorry

theorem exact_junction_bound (N : Network) (hN : N.TreeChild) (S : Finset ℕ)
    (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P) (J : Junction) (hj : J.valid N) (q : ℚ) :
    (∃ mu, feasible N J.region S label P mu ∧ objective N J.region S mu ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  sorry

theorem home_pin_propagates (N : Network) (hN : N.TreeChild) (J : Junction) (hJ : J.valid N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin) (mu : Marginals)
    (hm : feasible N J.region S label P mu) (p : Pin) (hp : p ∈ P)
    (i : ℕ) (hi : i ∈ J.region.ids) (hv : p.1 ∈ J.region.set i) :
    ∀ x ∈ support S (J.region.set i), ¬pinOK x p → mu i x = 0 := by
  sorry

theorem separator_potential_certificate (J : Junction) (N : Network) (hj : J.valid N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin) (mu : Marginals)
    (hm : feasible N J.region S label P mu) (message : ℕ → Configuration → ℚ)
    (hmsg : ∀ i ∈ J.region.ids, ∀ x ∈ support S (J.region.set i), 0 < mu i x →
      message i (x.project (J.separator i)) ≤
        (localCost N J.region i x : ℚ) +
        ∑ j ∈ J.children i, message j (x.project (J.separator j))) :
    message J.root ∅ ≤ objective N J.region S mu := by
  sorry

theorem native_positive (N : Network) (ht : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (p : PPS) (integral : Bool) (hf : p.feasible N S label integral)
    (v : ℕ) (hv : v ∈ N.internal) : 1 ≤ p.mass S v := by
  sorry

theorem integer_equivalence (N : Network) (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (S : Finset ℕ) (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P) (q : ℚ) :
    (∃ p : PPS, p.feasible N S label true ∧
       (∀ r ∈ P, p.a r.1 r.2.1 = if r.2.2 then 1 else 0) ∧ p.objective N S ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  sorry

theorem home_pin_general (N : Network) (R : Regions) (hR : R.coversScopes N)
    (hr : runningIntersection N R) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (mu : Marginals) (hm : feasible N R S label P mu)
    (p : Pin) (hp : p ∈ P) (i : ℕ) (hi : i ∈ R.ids) (hv : p.1 ∈ R.set i) :
    ∀ x ∈ support S (R.set i), ¬pinOK x p → mu i x = 0 := by
  sorry

theorem sweep_exists (J : Junction) (N : Network) (hj : J.valid N) (S : Finset ℕ) (w : Table) :
    ∃ m loss, UpPass J S w m ∧ DownPass J S w m loss := by
  sorry

theorem prescribed_row (J : Junction) (N : Network) (hj : J.valid N) (S : Finset ℕ)
    (w m loss : Table) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (i : ℕ) (hi : i ∈ J.region.ids) (x : Configuration) (hx : x ∈ support S (J.region.set i)) :
    IsLeast {c | ∃ t, Coherent J S t ∧ t i = x ∧ totalRows J w t = c}
      (m J.root ∅ + loss i x) := by
  sorry

theorem exact_regions (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (hp : validPins N S P) (J : Junction) (hj : J.valid N) (q : ℚ) :
    (∃ mu, feasible N J.region S label P mu ∧ objective N J.region S mu ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  sorry

theorem strong_branch (J : Junction) (N : Network) (hj : J.valid N) (S : Finset ℕ)
    (label : ℕ → ℕ) (P : Finset Pin) (hp : validPins N S P)
    (B : ℚ) (hb : (N.nodes.card * S.card : ℚ) < B)
    (m loss : Table) (hu : UpPass J S (priced N J.region label P B) m)
    (hd : DownPass J S (priced N J.region label P B) m loss)
    (p : Pin) (hv : p.1 ∈ N.internal) (hs : p.2.1 ∈ S)
    (i : ℕ) (hi : i ∈ J.region.ids) (ht : p.1 ∈ J.region.set i) (q : ℚ) :
    (∃ mu, feasible N J.region S label (insert p P) mu ∧ objective N J.region S mu ≤ q) ↔
      ∃ x ∈ support S (J.region.set i), pinOK x p ∧
        m J.root ∅ + loss i x < B ∧ m J.root ∅ + loss i x ≤ q := by
  sorry

theorem native_strong_branch (J : Junction) (N : Network) (hj : J.valid N)
    (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (S : Finset ℕ) (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P)
    (B : ℚ) (hb : (N.nodes.card * S.card : ℚ) < B)
    (m loss : Table) (hu : UpPass J S (priced N J.region label P B) m)
    (hd : DownPass J S (priced N J.region label P B) m loss)
    (p : Pin) (hv : p.1 ∈ N.internal) (hs : p.2.1 ∈ S) (q : ℚ) :
    (∃ z : PPS, z.feasible N S label true ∧
       (∀ r ∈ insert p P, z.a r.1 r.2.1 = if r.2.2 then 1 else 0) ∧ z.objective N S ≤ q) ↔
      ∃ x ∈ support S (J.region.set (J.region.home p.1)), pinOK x p ∧
        m J.root ∅ + loss (J.region.home p.1) x < B ∧ m J.root ∅ + loss (J.region.home p.1) x ≤ q := by
  sorry

theorem relaxed_passes (J : Junction) (hj : J.linkTree) (S : Finset ℕ) (w : Table) :
    ∃ m loss, UpPass J S w m ∧ DownPass J S w m loss := by
  sorry

theorem relaxed_row (J : Junction) (hj : J.linkTree) (S : Finset ℕ)
    (w m loss : Table) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (i : ℕ) (hi : i ∈ J.region.ids) (x : Configuration) (hx : x ∈ support S (J.region.set i)) :
    IsLeast {c | ∃ t, Coherent J S t ∧ t i = x ∧ totalRows J w t = c}
      (m J.root ∅ + loss i x) := by
  sorry

theorem relaxed_branch (J : Junction) (N : Network) (hj : J.linkTree)
    (hcov : J.region.coversScopes N) (S : Finset ℕ)
    (label : ℕ → ℕ) (P : Finset Pin) (B : ℚ) (hb : (N.nodes.card * S.card : ℚ) < B)
    (m loss : Table) (hu : UpPass J S (priced N J.region label P B) m)
    (hd : DownPass J S (priced N J.region label P B) m loss)
    (p : Pin) (i : ℕ) (hi : i ∈ J.region.ids) (ht : p.1 ∈ J.region.set i)
    (z : Configuration) (hz : legal N S label (insert p P) z) :
    ∃ x ∈ support S (J.region.set i), pinOK x p ∧
      m J.root ∅ + loss i x < B ∧ m J.root ∅ + loss i x ≤ (globalCost N z : ℚ) := by
  sorry

theorem screen_pin (J : Junction) (N : Network) (hj : J.linkTree)
    (hcov : J.region.coversScopes N) (S : Finset ℕ)
    (label : ℕ → ℕ) (P : Finset Pin) (B : ℚ) (hb : (N.nodes.card * S.card : ℚ) < B)
    (m loss : Table) (hu : UpPass J S (priced N J.region label P B) m)
    (hd : DownPass J S (priced N J.region label P B) m loss)
    (p : Pin) (i : ℕ) (hi : i ∈ J.region.ids) (ht : p.1 ∈ J.region.set i)
    (inherited incumbent : ℚ)
    (hlower : ∀ z, legal N S label P z → inherited ≤ (globalCost N z : ℚ))
    (hskip : ∀ x ∈ support S (J.region.set i), pinOK x p →
      m J.root ∅ + loss i x < B → incumbent ≤ max inherited (m J.root ∅ + loss i x)) :
    ∀ z, legal N S label (insert p P) z → incumbent ≤ (globalCost N z : ℚ) := by
  sorry

theorem state_projection (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (x : Configuration) (hx : legal N S label P x) (s : ℕ) :
    (∀ v ∈ N.nodes,
      classLabel s x v ∧
      (v = N.root → cappedSize x v = 1) ∧
      (v ∈ N.leaves → classes s x v = {classOf s (label v)} ∧ cappedSize x v = 1) ∧
      (v ≠ N.root → cappedSize x v ≤ ∑ u ∈ N.parents v, cappedSize x u)) ∧
    (∀ v, 1 ∈ classes s x v ↔ s ∈ x.states v) ∧
    (∑ v ∈ N.nodes, classCost N s x v) ≤ globalCost N x := by
  sorry

end LineageMarginalsChallenge
