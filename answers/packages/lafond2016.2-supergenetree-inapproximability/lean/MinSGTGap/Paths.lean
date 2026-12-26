import MinSGTGap.Trees

namespace MinSGTGap

theorem lcp_comm (p q : Path) : lcp p q = lcp q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      by_cases h : a = b
      · subst b; simp [lcp, ih]
      · simp [lcp, h, Ne.symm h]

theorem lcp_prefix_left (p q : Path) : lcp p q <+: p := by
  induction p generalizing q with
  | nil => exact ⟨[], rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨a :: p, rfl⟩
    | cons b q =>
      by_cases h : a = b
      · subst b
        rcases ih q with ⟨z,hz⟩
        exact ⟨z,by simp [lcp,hz]⟩
      · exact ⟨a :: p,by simp [lcp,h]⟩

theorem lcp_prefix_right (p q : Path) : lcp p q <+: q := by
  rw [lcp_comm]
  exact lcp_prefix_left q p

theorem prefix_length {p q : Path} (h : p <+: q) : p.length ≤ q.length := by
  rcases h with ⟨z,rfl⟩
  simp

theorem prefix_trans {p q r : Path} (hpq : p <+: q) (hqr : q <+: r) : p <+: r := by
  rcases hpq with ⟨a,rfl⟩
  rcases hqr with ⟨b,rfl⟩
  exact ⟨a ++ b, by simp [List.append_assoc]⟩

theorem prefix_eq_of_length {p q : Path} (h : p <+: q)
    (hlen : p.length = q.length) : p = q := by
  rcases h with ⟨z,rfl⟩
  have hzlen : z.length = 0 := by simpa using hlen.symm
  have hz : z = [] := List.length_eq_zero_iff.mp hzlen
  simp [hz]

theorem prefix_head {p q : Path} (h : p <+: q) (hp : p ≠ []) : p.head? = q.head? := by
  rcases h with ⟨z,rfl⟩
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons a p => rfl

theorem lcp_common (z p q : Path) : lcp (z ++ p) (z ++ q) = z ++ lcp p q := by
  induction z with
  | nil => rfl
  | cons b z ih => simp [lcp,ih]

theorem lcp_self (p : Path) : lcp p p = p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [lcp,ih]

theorem stretch_injective (K : ℕ) : Function.Injective (stretch K) := by
  intro p q hpq
  cases p with
  | nil => cases q <;> simpa [stretch] using hpq
  | cons a p =>
    cases q with
    | nil => simpa [stretch] using hpq
    | cons b q =>
      have h : a = b ∧ List.replicate K false ++ p = List.replicate K false ++ q := by
        simpa [stretch] using hpq
      have hp : p = q := List.append_cancel_left h.2
      simp [h.1,hp]

theorem lcp_stretch (K : ℕ) (p q : Path) :
    lcp (stretch K p) (stretch K q) = stretch K (lcp p q) := by
  cases p with
  | nil => simp [stretch,lcp]
  | cons a p =>
    cases q with
    | nil => simp [stretch,lcp]
    | cons b q =>
      by_cases h : a = b
      · subst b; simp [stretch,lcp,lcp_common]
      · simp [stretch,lcp,h]

theorem stretch_length (K : ℕ) (p : Path) :
    ((stretch K p).length : ℤ) = p.length + (K : ℤ) * rootIndicator p := by
  cases p <;> simp [stretch,rootIndicator] <;> ring

theorem stretch_eq_nil (K : ℕ) (p : Path) : stretch K p = [] ↔ p = [] := by
  cases p <;> simp [stretch]

variable {A : Type*} [DecidableEq A]

theorem lca_stretch (K : ℕ) (address : A → Path) (t : Tree A) :
    lca (stretch K ∘ address) t = stretch K (lca address t) := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp only [lca,ihl,ihr,lcp_stretch]

theorem lca_prefix_leaf (address : A → Path) {t : Tree A} {a : A}
    (ha : a ∈ leaves t) : lca address t <+: address a := by
  induction t with
  | leaf x =>
    have hax : a = x := by simpa [leaves] using ha
    subst a
    exact ⟨[], by simp [lca]⟩
  | fork l r ihl ihr =>
    rcases Finset.mem_union.mp ha with hl | hr
    · exact prefix_trans (lcp_prefix_left _ _) (ihl hl)
    · exact prefix_trans (lcp_prefix_right _ _) (ihr hr)

theorem lca_length_bound (address : A → Path) {t : Tree A} {H : ℕ}
    (h : ∀ a ∈ leaves t, (address a).length ≤ H) : (lca address t).length ≤ H := by
  rcases leaves_nonempty t with ⟨a,ha⟩
  exact le_trans (prefix_length (lca_prefix_leaf address ha)) (h a ha)

theorem lca_head_of_leaf (address : A → Path) {t : Tree A} {a : A}
    (ha : a ∈ leaves t) (hn : lca address t ≠ []) :
    (lca address t).head? = (address a).head? :=
  prefix_head (lca_prefix_leaf address ha) hn

theorem lca_map {B : Type*} (address : B → Path) (f : A → B) (t : Tree A) :
    lca address (mapLeaves f t) = lca (address ∘ f) t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp only [mapLeaves,lca,ihl,ihr]

theorem dlCost_map {B : Type*} (address : B → Path) (f : A → B) (t : Tree A) :
    dlCost address (mapLeaves f t) = dlCost (address ∘ f) t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp only [mapLeaves,dlCost,ihl,ihr,lca_map]

end MinSGTGap
