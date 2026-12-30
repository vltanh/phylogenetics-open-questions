module

public import MasnHardness.Size

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M : Finset (Triple q)} {I J : Instance}

lemma compose_good (i : Good I) (j : Good J) : Good (compose I J) := by
  obtain ⟨⟨a,b,c,d⟩,e,f⟩ := i
  obtain ⟨⟨g,h,k,l⟩,m,n⟩ := j
  refine ⟨⟨number_tree (hg:=merge_inj) (graft_tree a g),
    number_reduced (hg:=merge_inj) (graft_reduced b h m),
    number_reduced (hg:=merge_inj) (graft_reduced c k n),?_⟩,
    forked_number (hg:=merge_inj) (graft_forked e J.1),
    forked_number (hg:=merge_inj) (graft_forked f J.2)⟩
  simp [compose,number_labels,graft_labels,d,l]

lemma compose_cost (I J : Instance) :
    cost (compose I J)+1 ≤ (cost I+1)*(cost J+1) := by
  simp only [cost,compose,number_size]
  have a := graft_size I.1 J.1
  have b := graft_size I.2 J.2
  nlinarith

lemma compose_score (i : Good I) (j : Good J) :
    points (compose I J) = points I * points J := by
  simp only [points,compose]
  rw [number_opt merge_inj Nat.unpair (fun x => Nat.unpair_pair x.1 x.2)]
  exact Proof.graft_opt _ _ _ _ i.1.2.2.2 j.1.2.2.2

/-- `lem:power` Iterated substitution preserves validity with explicit score and size bounds. -/
theorem Proof.power_score (I : Instance) (i : Good I) (n : ℕ) :
    Good (power I n) ∧ cost (power I n) + 1 ≤ (cost I + 1)^(n+1) ∧
      points (power I n) = points I ^ (n+1) := by
  induction n with
  | zero => simp [power,i]
  | succ n ih =>
    rw [power,pow_succ,pow_succ (points I)]
    exact ⟨compose_good ih.1 i,(compose_cost _ _).trans (Nat.mul_le_mul_right _ ih.2.1),
      (compose_score ih.1 i).trans (congrArg (· * points I) ih.2.2)⟩

lemma grow {δ : ℚ} (g : 0 < δ) (l : δ ≤ 1) :
    0 < 1-δ/23 ∧ 1-δ/23 < 1 := by constructor <;> linarith

lemma power_cost (hq : 0 < q) (h : DegreeThree M) (n : ℕ) :
    Good (power (compactBuild q M) n) ∧
    cost (power (compactBuild q M) n) ≤ 86^(n+1) * (q+1)^(2*(n+1)) ∧
    points (power (compactBuild q M) n) = (11*(q+1)+MatchingOpt M)^(n+1) := by
  obtain ⟨g,s,k⟩ := Proof.short_guard hq h
  obtain ⟨a,b,p⟩ := Proof.power_score _ g n
  rw [k] at p
  refine ⟨a,?_,p⟩
  have y : cost (compactBuild q M) + 1 ≤ 86*(q+1)^2 := by nlinarith
  rw [pow_mul,← mul_pow]
  exact (Nat.le_succ _).trans (b.trans (Nat.pow_le_pow_left y _))

lemma exponent {δ C : ℚ} (g : 0 < δ) (l : δ ≤ 1) (k : 1 ≤ C) :
    ∃ n : ℕ, (1-δ/23)^(n+1) < 1/C := by
  have hc : 0 < C := by linarith
  have ⟨a,b⟩ := grow g l
  obtain ⟨n,p⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) b
  exact ⟨n,by rw [pow_succ]; exact (mul_lt_of_lt_one_right (pow_pos a _) b).trans p⟩

lemma promise_no {δ : ℚ} (hq : 0 < q) (hδ : 0 < δ)
    (no : (MatchingOpt M : ℚ) ≤ (1 - δ) * (q : ℚ)) (n : ℕ) :
    (((11*(q+1)+MatchingOpt M)^(n+1) : ℕ) : ℚ) ≤ prediction δ q n := by
  unfold prediction
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  push_cast
  have b : (1 : ℚ) ≤ q := by exact_mod_cast hq
  nlinarith

lemma promise_yes {δ C : ℚ} {n : ℕ}
    (exp : (1-δ/23)^(n+1) < 1/C) (q : ℕ) :
    prediction δ q n < (((11*(q+1)+q)^(n+1) : ℕ) : ℚ) / C := by
  unfold prediction
  rw [Nat.cast_pow,mul_pow]
  have s : 0 < ((11*(q+1)+q : ℕ) : ℚ)^(n+1) := by positivity
  simpa only [mul_one_div] using mul_lt_mul_of_pos_left exp s

/-- `thm:gap` A fixed product of the shorter construction separates every fixed rational factor. -/
theorem Proof.fixed_factor_gap (δ C : ℚ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 1 ≤ C) :
    ∃ c d : ℕ, ∃ build : (q : ℕ) → Finset (Triple q) → Instance × ℚ,
      ∀ (q : ℕ) (M : Finset (Triple q)), 0 < q → DegreeThree M →
        let (I, threshold) := build q M
        let value := AgreementOpt I.1 I.2
        IsInstance I ∧ I.1.vertices.card + I.2.vertices.card ≤ c * (q + 1)^d ∧
          (MatchingOpt M = q → threshold < (value : ℚ) / C) ∧
          ((MatchingOpt M : ℚ) ≤ (1 - δ) * (q : ℚ) → (value : ℚ) ≤ threshold) := by
  obtain ⟨n,p⟩ := exponent hδ hδ₁ hC
  refine ⟨86^(n+1),2*(n+1),separatedBuild δ n,?_⟩
  intro q M hq h
  dsimp only [separatedBuild]
  obtain ⟨g,b,k⟩ := power_cost hq h n
  unfold points at k
  rw [k]
  exact ⟨g.1,b,(fun e => by rw [e];exact promise_yes p q),
    fun no => promise_no hq hδ no n⟩

end
end MasnHardnessChallenge
