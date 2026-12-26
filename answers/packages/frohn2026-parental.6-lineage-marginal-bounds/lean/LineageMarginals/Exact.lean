module

public import LineageMarginals.Force
public import LineageMarginals.Projection

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


theorem exact_regions (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (hp : validPins N S P) (J : Junction) (hj : J.valid N) (q : ℚ) :
    (∃ mu, feasible N J.region S label P mu ∧ objective N J.region S mu ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  constructor
  · rintro ⟨mu,hm,hq⟩
    let B := max q 0 + 1
    have hb : q < B := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    have hp₀ : 0 ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨m,_,hu,_⟩ := sweep_exists J N hj S (priced N J.region label P B)
    have hl : m J.root ∅ ≤ q := by
      refine (separator_potential_certificate J N hj S label P mu hm m ?_).trans hq
      intro i hi x hx hpos
      have h := sub_nonneg.mp ((hu i hi).1 x hx)
      rwa [rowValue,priced,ite_eq_left (has_permission hm hi hx hpos)] at h
    obtain ⟨t,ht,he⟩ := up_minimum hj.2.2 hu
    obtain ⟨z,hz,_,hv⟩ := legal_below hj hp ht hp₀ (he.le.trans_lt (hl.trans_lt hb))
    exact ⟨z,hz,(hv.trans he).le.trans hl⟩
  rintro ⟨x,hx,hq⟩
  obtain ⟨mu,hm,he⟩ := deterministic_lift _ _ hj.1 _ _ _ _ hx
  exact ⟨mu,hm,he.le.trans hq⟩

theorem exact_junction_bound (N : Network) (_hN : N.TreeChild) (S : Finset ℕ)
    (label : ℕ → ℕ) (_hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P) (J : Junction) (hj : J.valid N) (q : ℚ) :
    (∃ mu, feasible N J.region S label P mu ∧ objective N J.region S mu ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  exact exact_regions _ _ _ _ hp _ hj _


lemma state_pin (x : Configuration) {p : Pin} {A : Finset ℕ} (ha : p.1 ∈ A) :
    pinOK (x.project A) p ↔ pinOK x p := by
  rw [pinOK,pinOK,project_state _ ha]

lemma valid_insert {p : Pin} (hp : validPins N S P) (hv : p.1 ∈ N.internal) (hs : p.2.1 ∈ S) :
    validPins N S (insert p P) := by
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · exact ⟨hv,hs⟩
  exact hp q hq

lemma legal_insert {p : Pin} : legal N S label (insert p P) x ↔ legal N S label P x ∧ pinOK x p := by
  simp only [legal,forall_mem_insert]
  tauto

lemma cost_cap (N : Network) (S : Finset ℕ) (x : Configuration)
    (hx : x ∈ support S N.nodes) : globalCost N x ≤ N.nodes.card * S.card := by
  calc
    _ ≤ ∑ _ ∈ N.nodes, S.card := sum_le_sum fun v _ => by
      rw [charge_added];exact card_le_card ((added_sub _ _ _).trans (states_sub hx v))
    _ = _ := by simp

/-- `thm:relax` Disconnecting vertex occurrences gives lower bounds for every trial pin. -/
theorem relaxed_branch (J : Junction) (N : Network) (hj : J.linkTree)
    (hcov : J.region.coversScopes N) (S : Finset ℕ)
    (label : ℕ → ℕ) (P : Finset Pin) (B : ℚ) (hb : (N.nodes.card * S.card : ℚ) < B)
    (m loss : Table) (hu : UpPass J S (priced N J.region label P B) m)
    (hd : DownPass J S (priced N J.region label P B) m loss)
    (p : Pin) (i : ℕ) (hi : i ∈ J.region.ids) (ht : p.1 ∈ J.region.set i)
    (z : Configuration) (hz : legal N S label (insert p P) z) :
    ∃ x ∈ support S (J.region.set i), pinOK x p ∧
      m J.root ∅ + loss i x < B ∧ m J.root ∅ + loss i x ≤ (globalCost N z : ℚ) := by
  obtain ⟨hz,hpin⟩ := legal_insert.mp hz
  have he := branch_bound hj hu hd (restrict_rows J hz.1) hi
  rw [price_legal hcov hz] at he
  have hcost : (globalCost N z : ℚ) ≤ (N.nodes.card * S.card : ℚ) := by
    exact_mod_cast cost_cap N S z hz.1
  exact ⟨z.project (J.region.set i),project_support hz.1 _,(state_pin z ht).mpr hpin,
    he.trans_lt (hcost.trans_lt hb),he⟩

/-- A single pair of passes supplies an exact score test for every additional branch pin. -/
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
  rw [exact_regions _ _ _ _ (valid_insert hp hv hs) _ hj]
  constructor
  · rintro ⟨z,hz,hq⟩
    obtain ⟨x,hx,hpin,hc,he⟩ := relaxed_branch J N hj.2.2 hj.1 S label P B hb m loss hu hd
      p i hi ht z hz
    exact ⟨x,hx,hpin,hc,he.trans hq⟩
  rintro ⟨x,hx,hpin,hbelow,hq⟩
  obtain ⟨t,ht',he,hv⟩ := branch_attain hj.2.2 hu hd hi hx
  obtain ⟨z,hz,he',hv'⟩ := legal_below hj hp ht' (le_trans (by positivity) hb.le)
    (hv.le.trans_lt hbelow)
  exact ⟨z,legal_insert.mpr ⟨hz,(state_pin z ht).mp (by rw [he' _ hi,he];exact hpin)⟩,
    (hv'.trans hv).le.trans hq⟩

/-- `thm:relax` Every trial flagged by the inherited or row bound is safe to prune. -/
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
  intro z hz
  obtain ⟨x,hx,hpin,hpen,hle⟩ := relaxed_branch J N hj hcov S label P B hb m loss hu hd
    p i hi ht z hz
  exact (hskip x hx hpin hpen).trans (max_le (hlower z (legal_insert.mp hz).1) hle)

end LineageMarginals
