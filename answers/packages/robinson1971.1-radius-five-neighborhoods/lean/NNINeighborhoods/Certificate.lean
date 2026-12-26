import NNINeighborhoods.Defs
namespace NNINeighborhoods

variable {V : Type*} {R : V → V → Prop} {origin : V} {label : V → ℕ}

/-- Every certificate label is a lower bound on every actual walk length. -/
theorem certificate_lower_bound (h : DistanceCertificate R origin label)
    {k : ℕ} {v w : V} (path : WalkN R k v w) : label v ≤ k + label w := by
  induction path with
  | refl v => simp
  | @cons u v w k huv hvw ih =>
      have hstep := h.lipschitz u v huv
      omega

/-- Strict descent constructs an actual walk, without BFS or an assumed shortest-path oracle. -/
theorem certificate_constructs_walk (h : DistanceCertificate R origin label) (v : V) :
    WalkN R (label v) v origin := by
  have aux : ∀ k, ∀ v, label v = k → WalkN R k v origin := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      by_cases hk : k = 0
      · have hv0 : label v = 0 := hv.trans hk
        have heq := h.only_zero v hv0
        subst v
        subst k
        exact WalkN.refl origin
      · have hv0 : label v ≠ 0 := by omega
        obtain ⟨w, hvw, heq⟩ := h.descent v hv0
        have hlt : label w < k := by omega
        have hw := ih (label w) hlt w rfl
        have hk' : k = label w + 1 := by omega
        rw [hk']
        exact WalkN.cons hvw hw
  exact aux (label v) v rfl

theorem certificate_exact_distance (h : DistanceCertificate R origin label) (v : V) :
    WalkN R (label v) v origin ∧
      ∀ k, WalkN R k v origin → label v ≤ k := by
  refine ⟨certificate_constructs_walk h v, ?_⟩
  intro k path
  have hlow := certificate_lower_bound h path
  simpa [h.zero] using hlow

/-- Independent local moves concatenate additively. This is the finite Cartesian
product path rule used after fixing the common scaffold. -/
theorem walk_append {a b c : V} {p q : ℕ}
    (left : WalkN R p a b) (right : WalkN R q b c) : WalkN R (p + q) a c := by
  induction left with
  | refl v => simpa using right
  | @cons u v w k huv hvw ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using WalkN.cons huv (ih right)

/-- For a nonempty list of changed components, local bounds 2s-1 add to
at most 2m-1. This supplies the small-scaffold premise for m<=3. -/
theorem sum_component_bounds (sizes costs : List ℕ)
    (hlen : sizes.length = costs.length)
    (hpositive : ∀ s ∈ sizes, 1 ≤ s)
    (hbound : ∀ i : Fin sizes.length, costs[i.val]'(by omega) ≤ 2 * sizes[i] - 1) :
    costs.sum + sizes.length ≤ 2 * sizes.sum := by
  induction sizes generalizing costs with
  | nil =>
      have hc : costs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst costs
      simp
  | cons s ss ih =>
      cases costs with
      | nil => simp at hlen
      | cons c cs =>
          have hs : 1 ≤ s := hpositive s (by simp)
          have hc : c ≤ 2 * s - 1 := by
            simpa using hbound ⟨0, by simp⟩
          have hlen' : ss.length = cs.length := by simpa using hlen
          have hp' : ∀ t ∈ ss, 1 ≤ t := by
            intro t ht
            exact hpositive t (by simp [ht])
          have hb' : ∀ i : Fin ss.length, cs[i.val]'(by omega) ≤ 2 * ss[i] - 1 := by
            intro i
            simpa using hbound ⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩
          have hh := ih cs hlen' hp' hb'
          simp only [List.sum_cons, List.length_cons]
          omega

end NNINeighborhoods
