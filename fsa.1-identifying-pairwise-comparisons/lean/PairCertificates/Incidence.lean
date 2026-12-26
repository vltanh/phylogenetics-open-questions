import PairCertificates.Merge

namespace PairCertificates

universe v

inductive WithinPath {S : Type v} (Q : S → S → Prop) (U : Finset S) : S → S → Prop
  | refl {r} : r ∈ U → WithinPath Q U r r
  | tail {r s t} : WithinPath Q U r s → t ∈ U → Q s t → WithinPath Q U r t

def SupportConnected {S : Type v} (Q : S → S → Prop) (U : Finset S) : Prop :=
  ∀ r ∈ U, ∀ s ∈ U, WithinPath Q U r s

abbrev Incidence {S : Type v} (n : ℕ) (H : ℕ → Finset S) :=
  (i : Fin n) × {s // s ∈ H i.val}

def incidenceData {S : Type v} (n : ℕ) (H : ℕ → Finset S) : RowData (Incidence n H) S where
  row r := r.2.val
  position r := r.1.val
  coordinates_injective := by
    rintro ⟨i, r, hr⟩ ⟨j, s, hs⟩ hrow hpos
    have hij : i = j := Fin.ext hpos
    cases hij
    have hrs : (⟨r, hr⟩ : {v // v ∈ H i.val}) = ⟨s, hs⟩ := Subtype.ext hrow
    cases hrs
    rfl

def incidenceAlignment {S : Type v} (n : ℕ) (H : ℕ → Finset S)
    (r : Incidence n H) : ℕ := r.1.val

theorem incidence_valid {S : Type v} (n : ℕ) (H : ℕ → Finset S) :
    Valid (incidenceData n H) (incidenceAlignment n H) := by
  intro r s hrs
  exact hrs.2

theorem withinPath_left {S : Type v} {Q : S → S → Prop} {U : Finset S} {r s : S}
    (h : WithinPath Q U r s) : r ∈ U := by
  induction h with
  | refl hr => exact hr
  | tail _ _ _ ih => exact ih

theorem withinPath_right {S : Type v} {Q : S → S → Prop} {U : Finset S} {r s : S}
    (h : WithinPath Q U r s) : s ∈ U := by
  cases h with
  | refl hr => exact hr
  | tail _ hs _ => exact hs

theorem withinPath_trans {S : Type v} {Q : S → S → Prop} {U : Finset S} {r s t : S}
    (h : WithinPath Q U r s) (k : WithinPath Q U s t) : WithinPath Q U r t := by
  induction k with
  | refl => exact h
  | tail _ ht hq ih => exact .tail ih ht hq

theorem withinPath_symm {S : Type v} {Q : S → S → Prop} {U : Finset S}
    (hQ : Symmetric Q) {r s : S} (h : WithinPath Q U r s) : WithinPath Q U s r := by
  induction h with
  | refl hr => exact .refl hr
  | tail hp ht hq ih =>
      exact withinPath_trans (.tail (.refl ht) (withinPath_right hp) (hQ hq)) ih

theorem withinPath_mono {S : Type v} {Q : S → S → Prop} {U W : Finset S}
    (hUW : U ⊆ W) {r s : S} (h : WithinPath Q U r s) : WithinPath Q W r s := by
  induction h with
  | refl hr => exact .refl (hUW hr)
  | tail _ ht hq ih => exact .tail ih (hUW ht) hq

theorem withinPath_locked {S : Type v} {Q : S → S → Prop} {U : Finset S} {r s : S}
    (hlock : ∀ t ∈ U, Q r t → t = r) (h : WithinPath Q U r s) : s = r := by
  induction h with
  | refl => rfl
  | tail _ ht hq ih =>
      apply hlock _ ht
      simpa only [ih] using hq

theorem pair_connected_iff {S : Type v} [DecidableEq S] {Q : S → S → Prop}
    (hQ : Symmetric Q) {r s : S} (hrs : r ≠ s) :
    SupportConnected Q {r, s} ↔ Q r s := by
  constructor
  · intro hc
    by_contra hn
    have hl : ∀ t ∈ ({r, s} : Finset S), Q r t → t = r := by
      intro t ht hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rfl
      · exact False.elim (hn hq)
    have hsr := withinPath_locked hl (hc r (by simp) s (by simp))
    exact hrs hsr.symm
  · intro hq x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact .refl (by simp)
    · exact .tail (.refl (by simp)) (by simp) hq
    · exact .tail (.refl (by simp)) (by simp) (hQ hq)
    · exact .refl (by simp)

theorem triple_connected_iff {S : Type v} [DecidableEq S] {Q : S → S → Prop}
    (hQ : Symmetric Q) {r u v : S} (hru : r ≠ u) (hrv : r ≠ v)
    (huv : Q u v) : SupportConnected Q {r, u, v} ↔ Q r u ∨ Q r v := by
  constructor
  · intro hc
    by_contra hn
    have h₁ : ¬ Q r u := fun h => hn (Or.inl h)
    have h₂ : ¬ Q r v := fun h => hn (Or.inr h)
    have hl : ∀ t ∈ ({r, u, v} : Finset S), Q r t → t = r := by
      intro t ht hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · rfl
      · exact False.elim (h₁ hq)
      · exact False.elim (h₂ hq)
    exact hru (withinPath_locked hl (hc r (by simp) u (by simp))).symm
  · intro hs
    have hu : WithinPath Q ({r, u, v} : Finset S) r u := by
      rcases hs with h | h
      · exact .tail (.refl (by simp)) (by simp) h
      · exact .tail (.tail (.refl (by simp)) (by simp) h) (by simp) (hQ huv)
    have hv : WithinPath Q ({r, u, v} : Finset S) r v :=
      .tail hu (by simp) huv
    have hroot : ∀ t ∈ ({r, u, v} : Finset S), WithinPath Q {r, u, v} r t := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact .refl (by simp)
      · exact hu
      · exact hv
    intro x hx y hy
    exact withinPath_trans (withinPath_symm hQ (hroot x hx)) (hroot y hy)

theorem supportPath_lift {S : Type v} {Q : S → S → Prop}
    {n : ℕ} {H : ℕ → Finset S} {i : ℕ} (hi : i < n) {r s : S}
    (h : WithinPath Q (H i) r s) :
    ∀ (hr : r ∈ H i) (hs : s ∈ H i),
      MatchPath (incidenceData n H) Q (incidenceAlignment n H)
        ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := by
  induction h with
  | refl => intro hr hs; exact .refl _
  | tail hp ht hq ih =>
      intro hr hs
      exact .tail (ih hr (withinPath_right hp)) rfl hq

theorem matchPath_support {S : Type v} {Q : S → S → Prop}
    {n : ℕ} {H : ℕ → Finset S} {r s : Incidence n H}
    (h : MatchPath (incidenceData n H) Q (incidenceAlignment n H) r s) :
    WithinPath Q (H r.1.val) r.2.val s.2.val := by
  induction h with
  | refl r => exact .refl r.2.property
  | @tail r s t hp he hq ih =>
      have hc : t.1.val = r.1.val := ((matchPath_homology hp).trans he).symm
      have ht : t.2.val ∈ H r.1.val := by simpa only [hc] using t.2.property
      exact .tail ih ht hq

theorem incidence_connected_iff {S : Type v} {Q : S → S → Prop}
    {n : ℕ} {H : ℕ → Finset S} :
    ConnectedColumns (incidenceData n H) Q (incidenceAlignment n H) ↔
      ∀ i < n, SupportConnected Q (H i) := by
  constructor
  · intro hc i hi r hr s hs
    exact matchPath_support (hc ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ rfl)
  · intro hc r s he
    rcases r with ⟨i, r, hr⟩
    rcases s with ⟨j, s, hs⟩
    have hij : i = j := Fin.ext he
    cases hij
    exact supportPath_lift i.isLt (hc i.val i.isLt r hr s hs) hr hs

theorem intersection_step {S : Type v} {n : ℕ} {H : ℕ → Finset S}
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i < j)
    {z : S} (hzi : z ∈ H i) (hzj : z ∈ H j) :
    RowStep (incidenceData n H) (incidenceAlignment n H) i j := by
  exact ⟨⟨⟨i, hi⟩, ⟨z, hzi⟩⟩, ⟨⟨j, hj⟩, ⟨z, hzj⟩⟩, ⟨rfl, hij⟩, rfl, rfl⟩

theorem adjacent_supports_chain {S : Type v} {n : ℕ} {H : ℕ → Finset S}
    (ha : ∀ i, i + 1 < n → ∃ z, z ∈ H i ∧ z ∈ H (i + 1))
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    ColumnPath (incidenceData n H) (incidenceAlignment n H) i j := by
  have reach : ∀ d, 0 < d → i + d < n →
      ColumnPath (incidenceData n H) (incidenceAlignment n H) i (i + d) := by
    intro d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
        intro hd hdn
        rcases ha (i + d) (by omega) with ⟨z, hz, hz'⟩
        have hs := intersection_step (by omega : i + d < n)
          (by omega : i + d + 1 < n) (by omega : i + d < i + d + 1) hz hz'
        by_cases hzero : d = 0
        · subst d
          simpa only [Nat.add_zero, Nat.succ_eq_add_one] using ColumnPath.single hs
        · have hp := ih (by omega) (by omega)
          simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ColumnPath.tail hp hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hij)
  exact reach d (by omega) hj

theorem incidence_chain_identification_iff {S : Type v} [DecidableEq S]
    {Q : S → S → Prop} (hQ : Symmetric Q) {n : ℕ} {H : ℕ → Finset S}
    (ha : ∀ i, i + 1 < n → ∃ z, z ∈ H i ∧ z ∈ H (i + 1)) :
    Identifies (incidenceData n H) Q (incidenceAlignment n H) ↔
      ∀ i < n, SupportConnected Q (H i) := by
  rw [chain_identification_iff (incidence_valid n H) hQ]
  · exact incidence_connected_iff
  · intro r s hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (adjacent_supports_chain ha h s.1.isLt)
    · exact Or.inr (adjacent_supports_chain ha h r.1.isLt)

end PairCertificates
