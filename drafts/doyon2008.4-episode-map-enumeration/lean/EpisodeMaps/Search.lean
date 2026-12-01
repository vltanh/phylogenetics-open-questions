import EpisodeMaps.Defs

namespace EpisodeMaps
variable {A : Type*} [Fintype A] [DecidableEq A]

-- Theorem 6. Correctness is relative to an explicitly exact feasibility oracle.
theorem mem_search_iff (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (p w : List A) :
    w ∈ search oracle r p ↔
      ∃ s : List A, s.length = r ∧ w = p ++ s ∧ good w := by
  induction r generalizing p with
  | zero =>
      by_cases h : oracle p 0 = true
      · rw [search, if_pos h]
        have hg : good p := by
          rcases (hO p 0).mp h with ⟨s, hs, hg⟩
          have he : s = [] := List.length_eq_zero_iff.mp hs
          simpa only [he, List.append_nil] using hg
        constructor
        · intro hw
          have he : w = p := Finset.mem_singleton.mp hw
          subst w
          exact ⟨[], rfl, (List.append_nil p).symm, hg⟩
        · rintro ⟨s, hs, hw, _⟩
          have he : s = [] := List.length_eq_zero_iff.mp hs
          simp only [he, List.append_nil] at hw
          exact Finset.mem_singleton.mpr hw
      · rw [search, if_neg h]
        constructor
        · intro hw
          exact False.elim (Finset.notMem_empty w hw)
        · rintro ⟨s, hs, hw, hg⟩
          apply False.elim
          apply h
          apply (hO p 0).mpr
          exact ⟨s, hs, hw ▸ hg⟩
  | succ r ih =>
      by_cases h : oracle p (r + 1) = true
      · rw [search, if_pos h]
        constructor
        · intro hw
          rcases Finset.mem_biUnion.mp hw with ⟨a, _, ha⟩
          rcases (ih (p ++ [a])).mp ha with ⟨s, hs, hw, hg⟩
          refine ⟨a :: s, by simp only [List.length_cons, hs], ?_, hg⟩
          simpa only [List.append_assoc, List.singleton_append] using hw
        · rintro ⟨s, hs, hw, hg⟩
          cases s with
          | nil => simp only [List.length_nil] at hs; omega
          | cons a s =>
              have hlen : s.length = r := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hs
              apply Finset.mem_biUnion.mpr
              refine ⟨a, Finset.mem_univ a, (ih (p ++ [a])).mpr ?_⟩
              refine ⟨s, hlen, ?_, hg⟩
              simpa only [List.append_assoc, List.singleton_append] using hw
      · rw [search, if_neg h]
        constructor
        · intro hw
          exact False.elim (Finset.notMem_empty w hw)
        · rintro ⟨s, hs, hw, hg⟩
          apply False.elim
          apply h
          apply (hO p (r + 1)).mpr
          exact ⟨s, hs, hw ▸ hg⟩

-- Corollary 7. No good full assignment is omitted or added.
theorem mem_search_root_iff (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (w : List A) :
    w ∈ search oracle r [] ↔ w.length = r ∧ good w := by
  rw [mem_search_iff good oracle hO]
  simp only [List.nil_append]
  constructor
  · rintro ⟨s, hs, hw, hg⟩
    exact ⟨hw.symm ▸ hs, hg⟩
  · rintro ⟨hw, hg⟩
    exact ⟨w, hw, rfl, hg⟩

-- Theorem 8. Different next-location choices cannot produce the same output.
theorem search_branches_disjoint (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (p : List A) (a b : A) (hab : a ≠ b) :
    Disjoint (search oracle r (p ++ [a])) (search oracle r (p ++ [b])) := by
  apply Finset.disjoint_left.mpr
  intro w ha hb
  rcases (mem_search_iff good oracle hO r (p ++ [a]) w).mp ha with ⟨s, _, hwa, _⟩
  rcases (mem_search_iff good oracle hO r (p ++ [b]) w).mp hb with ⟨t, _, hwb, _⟩
  have he : p ++ (a :: s) = p ++ (b :: t) := by
    simpa only [List.append_assoc, List.singleton_append] using hwa.symm.trans hwb
  have hc : a :: s = b :: t := List.append_cancel_left he
  exact hab (List.cons.inj hc).1

end EpisodeMaps
