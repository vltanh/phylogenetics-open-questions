import TopologicalKelly.Suppression

namespace TopologicalKelly

/-- Weighted double counting for an arbitrary finite family of objects with
exactly `k` terminals.  The graph-specific transport is proved separately in
`Suppression`; this lemma is only the finite incidence calculation. -/
theorem weighted_double_count {A L M : Type*} [DecidableEq A] [DecidableEq L]
    [AddCommMonoid M] (objects : Finset A) (X : Finset L)
    (terminals : A → Finset L) (k : ℕ) (weight : A → M)
    (hsub : ∀ a ∈ objects, terminals a ⊆ X)
    (hsize : ∀ a ∈ objects, (terminals a).card = k) :
    (∑ x ∈ X, ∑ a ∈ objects, if x ∈ terminals a then 0 else weight a) =
      (X.card - k) • ∑ a ∈ objects, weight a := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ a ∈ objects, ∑ x ∈ X, if x ∈ terminals a then 0 else weight a) =
        ∑ a ∈ objects, (X.card - k) • weight a := by
      apply Finset.sum_congr rfl
      intro a ha
      have he : X.filter (fun x => x ∉ terminals a) = X \ terminals a := by
        ext x
        simp
      have hs : (∑ x ∈ X, if x ∈ terminals a then 0 else weight a) =
          ∑ x ∈ X.filter (fun x => x ∉ terminals a), weight a := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ terminals a <;> simp [hx]
      rw [hs, Finset.sum_const, he, Finset.card_sdiff_of_subset (hsub a ha), hsize a ha]
    _ = (X.card - k) • ∑ a ∈ objects, weight a := by
      rw [Finset.smul_sum]

theorem cardinal_double_count {A L : Type*} [DecidableEq A] [DecidableEq L]
    (objects : Finset A) (X : Finset L) (terminals : A → Finset L) (k : ℕ)
    (hsub : ∀ a ∈ objects, terminals a ⊆ X)
    (hsize : ∀ a ∈ objects, (terminals a).card = k) :
    (∑ x ∈ X, (objects.filter (fun a => x ∉ terminals a)).card) =
      (X.card - k) * objects.card := by
  classical
  have h := weighted_double_count objects X terminals k (fun _ => (1 : ℕ)) hsub hsize
  convert h using 1
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hx : x ∈ terminals a <;> simp [hx]
  · simp

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {X : Finset ℕ} {ends : E → ℕ × ℕ} {a b p x : ℕ}

def SeriesMatch (H : EdgeBag) (k : ℕ) (s : SeriesSupport E) : Prop :=
  seriesGood X ends a b p x s ∧
    (used X (seriesDegree ends a b p x s)).card = k ∧
    Topological X H (seriesBag ends a b p x s)

def CardMatch (H : EdgeBag) (k : ℕ) (s : CardSupport E) : Prop :=
  cardGood X ends a b x s ∧
    (used (X.erase x) (cardDegree ends a b s)).card = k ∧
    Topological X H (cardBag ends a b s)

theorem expand_match_iff (g : SeriesGeometry X ends a b p x)
    (H : EdgeBag) (k : ℕ) (s : CardSupport E) :
    CardMatch (X := X) (ends := ends) (a := a) (b := b) (x := x) H k s ↔
      SeriesMatch (X := X) (ends := ends) (a := a) (b := b) (p := p) (x := x)
        H k (expand s) := by
  constructor
  · rintro ⟨hs, hk, hH⟩
    refine ⟨expand_good g s hs, ?_, ?_⟩
    · rw [expand_used g s]
      exact hk
    · exact Topological.trans hH (expand_topological g s)
  · rintro ⟨hs, hk, hH⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [collapse_expand] using collapse_good g (expand s) hs
    · rw [expand_used g s] at hk
      exact hk
    · exact Topological.trans hH (Topological.symm (expand_topological g s))

/-- Matching copies are counted by indexed edge sets, not by their endpoint
bags.  In particular, this statement retains parallel-edge multiplicities. -/
noncomputable def matchingEquiv (g : SeriesGeometry X ends a b p x)
    (H : EdgeBag) (k : ℕ) :
    {s : SeriesSupport E //
      SeriesMatch (X := X) (ends := ends) (a := a) (b := b) (p := p) (x := x) H k s} ≃
    {s : CardSupport E //
      CardMatch (X := X) (ends := ends) (a := a) (b := b) (x := x) H k s} where
  toFun s := ⟨collapse s.1, (expand_match_iff g H k (collapse s.1)).mpr (by
    rw [expand_collapse s.1 (synchronized g s.1 s.2.1) s.2.1.2]
    exact s.2)⟩
  invFun s := ⟨expand s.1, (expand_match_iff g H k s.1).mp s.2⟩
  left_inv s := by
    apply Subtype.ext
    exact expand_collapse s.1 (synchronized g s.1 s.2.1) s.2.1.2
  right_inv s := by
    apply Subtype.ext
    rfl

theorem local_pattern_count (g : SeriesGeometry X ends a b p x)
    (H : EdgeBag) (k : ℕ) :
    Nat.card {s : SeriesSupport E //
      SeriesMatch (X := X) (ends := ends) (a := a) (b := b) (p := p) (x := x) H k s} =
    Nat.card {s : CardSupport E //
      CardMatch (X := X) (ends := ends) (a := a) (b := b) (x := x) H k s} :=
  Nat.card_congr (matchingEquiv g H k)

/-- A positive coefficient makes the incidence identity determine the unknown
host count uniquely. -/
theorem count_determined {n k c d total : ℕ} (hk : k < n)
    (hc : total = (n - k) * c) (hd : total = (n - k) * d) : c = d := by
  have hpos : 0 < n - k := Nat.sub_pos_of_lt hk
  exact Nat.eq_of_mul_eq_mul_left hpos (hc.symm.trans hd)

theorem reconstructed_count {n k c total : ℕ} (hk : k < n)
    (h : total = (n - k) * c) : total / (n - k) = c := by
  have hpos : 0 < n - k := Nat.sub_pos_of_lt hk
  rw [h]
  exact Nat.mul_div_right c hpos

end TopologicalKelly
