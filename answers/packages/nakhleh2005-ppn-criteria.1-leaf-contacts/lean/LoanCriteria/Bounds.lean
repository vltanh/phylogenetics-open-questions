module

public import LoanCriteria.ExampleDefs

@[expose] public section

namespace LoanCriteria

private lemma restrict_cherry (P : Side → Prop) (tree : SplitSystem P)
    (pc : P patC) (X : Side) (mix : 2 ∉ X ∧ 3 ∈ X)
    (n : ℕ) (cost : CutCost P X n) (low : n ≤ 1) :
    ∃ U, P U ∧ ∀ i, i ∉ patC → (i ∈ U ↔ i ∈ X) := by
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp low) with h | h
  · exact ⟨X,cost.1.mp h,fun _ _ => Iff.rfl⟩
  obtain ⟨U,V,pu,pv,s⟩ := cost.2 h
  have same (W : Side) (pw : P W) (out : ¬ W ⊆ patC) : 2 ∈ W ↔ 3 ∈ W := by
    rcases tree W patC pw pc with e | e | e
    · contradiction
    · exact iff_of_true (e (by decide)) (e (by decide))
    · exact iff_of_false (fun h => Finset.disjoint_left.mp e h (by decide))
        (fun h => Finset.disjoint_left.mp e h (by decide))
  by_cases hu : U ⊆ patC
  · refine ⟨V,pv,?_⟩
    intro i hi
    have hn : i ∉ U := fun h => hi (hu h)
    rw [s]
    simp [hn]
  by_cases hv : V ⊆ patC
  · refine ⟨U,pu,?_⟩
    intro i hi
    have hn : i ∉ V := fun h => hi (hv h)
    rw [s]
    simp [hn]
  have h2 := s 2
  rw [same U pu hu,same V pv hv,← s] at h2
  exact (mix.1 (h2.mpr mix.2)).elim

private lemma incompatible_sides {P : Side → Prop} (tree : SplitSystem P) (U V : Side)
    (h : ¬ (U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)) : ¬ (P U ∧ P V) :=
  fun e => h (tree U V e.1 e.2)

theorem cherry_obstruction (P : Side → Prop) (tree : SplitSystem P)
    (pc : P patC) (b d : ℕ) (hb : CutCost P patB b) (hd : CutCost P patD d) :
    (P patA → 2 ≤ b) ∧ (2 ≤ b ∨ 2 ≤ d) := by
  by_cases large : 2 ≤ b
  · exact ⟨fun _ => large, .inl large⟩
  obtain ⟨U,pu,hu⟩ := restrict_cherry P tree pc patB (by decide) b hb (by omega)
  have one : 1 ∈ U := (hu 1 (by decide)).mpr (by decide)
  have four : 4 ∈ U := (hu 4 (by decide)).mpr (by decide)
  have five : 5 ∉ U := fun e => (by decide : 5 ∉ patB) ((hu 5 (by decide)).mp e)
  have avoid (V : Side) (pv : P V) (i : 1 ∈ V) (j : 4 ∉ V) (k : 5 ∈ V) : False := by
    rcases tree U V pu pv with s | s | s
    · exact j (s four)
    · exact five (s k)
    · exact Finset.disjoint_left.mp s one i
  refine ⟨fun pa => (avoid patA pa (by decide) (by decide) (by decide)).elim,.inr ?_⟩
  by_contra! small
  obtain ⟨V,pv,hv⟩ := restrict_cherry P tree pc patD (by decide) d hd (by omega)
  exact avoid V pv ((hv 1 (by decide)).mpr (by decide))
    (fun e => (by decide : 4 ∉ patD) ((hv 4 (by decide)).mp e))
    ((hv 5 (by decide)).mpr (by decide))

theorem score_envelope (P : Side → Prop) (tree : SplitSystem P) (a b c d : ℕ)
    (ha : CutCost P patA a) (hb : CutCost P patB b)
    (hc : CutCost P patC c) (hd : CutCost P patD d) :
    7 ≤ weightedBad a b c d ∧
    10 ≤ 2*a + 5*b + 6*c + 2*d ∧
    (weightedBad a b c d < 10 → 11 ≤ 2*a + 5*b + 6*c + 2*d) ∧
    (weightedBad a b c d < 9 → 12 ≤ 2*a + 5*b + 6*c + 2*d) := by
  have ab := incompatible_sides tree patA patB (by decide)
  have bc := incompatible_sides tree patB patC (by decide)
  have bd := incompatible_sides tree patB patD (by decide)
  have cd := incompatible_sides tree patC patD (by decide)
  have joint : P patC → (P patA → 2 ≤ b) ∧ (2 ≤ b ∨ 2 ≤ d) :=
    fun pc => cherry_obstruction P tree pc b d hb hd
  rw [← ha.1,← hb.1] at ab
  rw [← hb.1,← hc.1] at bc
  rw [← hb.1,← hd.1] at bd
  rw [← hc.1,← hd.1] at cd
  rw [← hc.1,← ha.1] at joint
  unfold weightedBad positive
  split_ifs <;> omega

theorem unsupported_network (x y z : ℝ) (positiveLoan : 0 < z) :
    7*x + 2*y + 12*z < 9*x + 2*y + 11*z ∨
      10*x + 2*y + 10*z < 9*x + 2*y + 11*z := by
  by_contra! h
  linarith

theorem efficient_middle (P : Side → Prop) (tree : SplitSystem P) (a b c d : ℕ)
    (ha : CutCost P patA a) (hb : CutCost P patB b)
    (hc : CutCost P patC c) (hd : CutCost P patD d)
    (p l : ℕ) (floor : 2*a + 5*b + 6*c + 2*d ≤ l)
    (ceiling : l ≤ p * weightedBad a b c d)
    (ib : weightedBad a b c d ≤ 9) (ip : p ≤ 2) (il : l ≤ 11) :
    weightedBad a b c d = 9 ∧ p = 2 ∧ l = 11 := by
  obtain ⟨_,_,h9,h8⟩ := score_envelope P tree a b c d ha hb hc hd
  have lb := h9 (by omega)
  have e : weightedBad a b c d = 9 := by omega
  rw [e] at ceiling
  omega

end LoanCriteria
