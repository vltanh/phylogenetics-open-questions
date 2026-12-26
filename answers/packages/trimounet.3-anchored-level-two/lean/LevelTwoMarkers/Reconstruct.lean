module

public import LevelTwoMarkers.Assemble
public import LevelTwoMarkers.Seed

@[expose] public section

namespace LevelTwoMarkers

/-- End-to-end assembly in the decoded marker model. The budget reserves two
classification requests per nonsink label, including the arm test for shape c. -/
theorem unseeded_assembly {L K : Type} [DecidableEq L]
    (a v : L) (xs : List L) (valid : K → Prop)
    (test : L → L → K ⊕ L) (scan : L → L → Option K) (hv : v ∈ a :: xs)
    (ht : ∀ i j, Sum.elim valid (fun x => (i = v ∨ j = v) → x = v) (test i j))
    (hs : ∀ x k, scan v x = some k → valid k)
    (hx : ∃ x ∈ a :: xs, scan v x ≠ none)
    (kind : K → Shape) (labels : K → List L) (R : K → Words L)
    (locate : K → L → ℕ × Bool) (cmp : K → Side → L → L → Bool)
    (hk : ∀ k, valid k → (labels k).length ≤ (a :: xs).length ∧
      DistinctSides (labels k) (R k) ∧ Reads (kind k) (R k) (locate k) (cmp k)) :
    let n := (a :: xs).length
    ∃ k, (discover test scan a xs).1 = some k ∧ valid k ∧
      (∀ i, (assemble (kind k) (labels k) (locate k) (cmp k) i).1 = R k i) ∧
      (discover test scan a xs).2 + 2 * (labels k).length +
        ∑ i, (assemble (kind k) (labels k) (locate k) (cmp k) i).2.length ≤
          n * (n.log2 + 5) := by
  let n := (a :: xs).length
  obtain ⟨⟨k,hd,hv⟩,hcost⟩ := seed_search a v xs valid test scan hv ht hs hx
  obtain ⟨hle,hm,hread⟩ := hk k hv
  obtain ⟨hR,hc⟩ := trinet_assembly _ _ _ _ _ hm hread
  refine ⟨k,hd,hv,hR,?_⟩
  change (labels k).length ≤ n at hle
  have he : (labels k).length.log2 ≤ n.log2 := by
    by_cases hz : (labels k).length = 0
    · simp [hz]
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).mpr (hle.trans_lt Nat.lt_log2_self))
  have h₀ := hc.trans (Nat.mul_le_mul hle (Nat.succ_le_succ he))
  have hn : n = xs.length + 1 := rfl
  change _ ≤ n * (n.log2 + 5)
  rw [Nat.mul_succ] at h₀
  rw [Nat.mul_add]
  omega

end LevelTwoMarkers
