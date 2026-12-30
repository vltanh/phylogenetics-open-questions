import TopologicalKelly.Suppression

/-!
# Equality of counts in subdivided and reduced graph representatives

This is a bijection of indexed supports, not just equality of the topological
types of the whole graphs.  It permits the primitive graph theorem to use
raw leaf deletion while computing exactly the same pattern counts as the
usual card after degree-two suppression.
-/

namespace TopologicalKelly

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {X : Finset ℕ} {ends : E → ℕ × ℕ} {a b p : ℕ}

theorem path_synchronized (g : SubdivisionGeometry X ends a b p)
    (s : PathSupport E) (hs : Supported X (pathDegree ends a b p s)) :
    s.2.1 = s.2.2 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 p g.fresh_p
  have hp : pathDegree ends a b p s p ≠ 1 := fun h => g.internal_not_mem (hs p h)
  have hp' : bit s.2.1 + bit s.2.2 ≠ 1 := by
    simpa [pathDegree, hit, hz, g.a_ne_p, g.b_ne_p] using hp
  cases h₁ : s.2.1 <;> cases h₂ : s.2.2 <;> simp_all [bit]

theorem pathExpandCollapse (s : PathSupport E) (h : s.2.1 = s.2.2) :
    pathExpand (pathCollapse s) = s := by
  rcases s with ⟨s, l, r⟩
  simp only at h
  subst r
  rfl

theorem path_degree_away (s : CardSupport E) (v : ℕ) (hv : v ≠ p) :
    pathDegree ends a b p (pathExpand s) v = cardDegree ends a b s v := by
  simp [pathDegree, cardDegree, pathExpand, hit, Ne.symm hv,
    Nat.mul_add, Nat.add_assoc]

theorem path_degree_p (g : SubdivisionGeometry X ends a b p) (s : CardSupport E) :
    pathDegree ends a b p (pathExpand s) p = 2 * bit s.2 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 p g.fresh_p
  cases h : s.2 <;> simp [pathDegree, pathExpand, hit, bit, hz, g.a_ne_p, g.b_ne_p, h]

theorem bridge_degree_p (g : SubdivisionGeometry X ends a b p) (s : CardSupport E) :
    cardDegree ends a b s p = 0 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 p g.fresh_p
  simp [cardDegree, hit, hz, g.a_ne_p, g.b_ne_p]

theorem path_supported_iff (g : SubdivisionGeometry X ends a b p)
    (s : CardSupport E) :
    Supported X (pathDegree ends a b p (pathExpand s)) ↔
      Supported X (cardDegree ends a b s) := by
  constructor
  · intro hs v hv
    have hvp : v ≠ p := by
      intro h
      subst v
      rw [bridge_degree_p g s] at hv
      omega
    exact hs v (by rw [path_degree_away s v hvp]; exact hv)
  · intro hs v hv
    by_cases hvp : v = p
    · subst v
      rw [path_degree_p g s] at hv
      omega
    · exact hs v (by rwa [path_degree_away s v hvp] at hv)

theorem path_used (g : SubdivisionGeometry X ends a b p) (s : CardSupport E) :
    used X (pathDegree ends a b p (pathExpand s)) = used X (cardDegree ends a b s) := by
  ext v
  simp only [used, Finset.mem_filter]
  by_cases hv : v = p
  · subst v
    simp [g.internal_not_mem]
  · rw [path_degree_away s v hv]

theorem path_topological (g : SubdivisionGeometry X ends a b p) (s : CardSupport E) :
    Topological X (cardBag ends a b s) (pathBag ends a b p (pathExpand s)) := by
  rcases s with ⟨s, t⟩
  cases t with
  | false =>
      simpa [cardBag, pathBag, pathExpand] using Topological.refl (X := X) (edgeBag ends s)
  | true =>
      simpa [cardBag, pathBag, pathExpand] using
        Topological.series (X := X) (edgeBag ends s) a b p g.internal_not_mem
          (edgeBag_fresh s p g.fresh_p) g.a_ne_p g.b_ne_p

theorem path_match_iff (g : SubdivisionGeometry X ends a b p)
    (H : EdgeBag) (k : ℕ) (s : CardSupport E) :
    BridgeMatch X ends a b H k s ↔ PathMatch X ends a b p H k (pathExpand s) := by
  constructor
  · rintro ⟨hs, hk, hH⟩
    refine ⟨(path_supported_iff g s).mpr hs, ?_, ?_⟩
    · simpa only [path_used g s] using hk
    · exact Topological.trans hH (path_topological g s)
  · rintro ⟨hs, hk, hH⟩
    refine ⟨(path_supported_iff g s).mp hs, ?_, ?_⟩
    · simpa only [path_used g s] using hk
    · exact Topological.trans hH (Topological.symm (path_topological g s))

noncomputable def subdivisionMatchingEquiv (g : SubdivisionGeometry X ends a b p)
    (H : EdgeBag) (k : ℕ) :
    {s : PathSupport E // PathMatch X ends a b p H k s} ≃
      {s : CardSupport E // BridgeMatch X ends a b H k s} where
  toFun s := ⟨pathCollapse s.1, (path_match_iff g H k (pathCollapse s.1)).mpr (by
    rw [pathExpandCollapse s.1 (path_synchronized g s.1 s.2.1)]
    exact s.2)⟩
  invFun s := ⟨pathExpand s.1, (path_match_iff g H k s.1).mp s.2⟩
  left_inv s := by
    apply Subtype.ext
    exact pathExpandCollapse s.1 (path_synchronized g s.1 s.2.1)
  right_inv s := by
    apply Subtype.ext
    rfl

/-- Every leaf-supported pattern count is unchanged by suppressing a
degree-two nonterminal.  Parallel edges and closed cyclic components are
retained by the explicit edge-coordinate construction. -/
theorem subdivision_pattern_count (g : SubdivisionGeometry X ends a b p)
    (H : EdgeBag) (k : ℕ) :
    Nat.card {s : PathSupport E // PathMatch X ends a b p H k s} =
      Nat.card {s : CardSupport E // BridgeMatch X ends a b H k s} :=
  Nat.card_congr (subdivisionMatchingEquiv g H k)

end TopologicalKelly
