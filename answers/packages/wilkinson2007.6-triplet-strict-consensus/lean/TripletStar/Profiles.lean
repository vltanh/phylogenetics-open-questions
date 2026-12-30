module

public import TripletStar.ProfileDefs
public import TripletStar.Criterion

public section
namespace TripletStar

set_option maxHeartbeats 800000

theorem triangle (a b c : Nat) :
    voterScore a b c < centerScore a b c ↔
      9*a < 5*b + 6*c ∧ 10*b < 6*a + 6*c ∧ 9*c < 6*a + 5*b := by
  unfold voterScore centerScore
  omega

/-- At fixed size the margin is largest when A and C each attain the smallest feasible maximum. -/
theorem balanced (N : Nat) (hN : 3 ≤ N) :
    let m := (N + 2) / 3
    m + (N - 2*m) + m = N ∧
    centerScore m (N - 2*m) m + 13*m = voterScore m (N - 2*m) m + 5*N ∧
    ∀ a b c, a + b + c = N → centerScore a b c + 13*m ≤ voterScore a b c + 5*N := by
  unfold centerScore voterScore
  refine ⟨by omega, by omega, ?_⟩
  intro a b c h
  omega

theorem panel_sizes (N : Nat) (hN : 3 ≤ N) :
    (∃ a b c, a + b + c = N ∧ allStar (copies a b c) (0, 2, 1)) ↔
      N = 3 ∨ N = 6 ∨ N = 8 ∨ N = 9 ∨ N = 11 ∨ N = 12 ∨ 14 ≤ N := by
  obtain ⟨he, hb, hu⟩ := balanced N hN
  constructor
  · rintro ⟨a,b,c,hn,hstar⟩
    have h := (weighted_star _ _ _).mp hstar
    have hh := hu _ _ _ hn
    omega
  · intro h
    let m := (N + 2) / 3
    refine ⟨m, N - 2*m, m, he, (weighted_star _ _ _).mpr ?_⟩
    unfold m
    omega

theorem block_forces (i : Fin 10) (hi : i ∈ blocks) :
    Forces (selection i) (budget i 63) (tolerance i + 1) := by
  obtain ⟨hp, hc, hv⟩ := block_facts.2.2 _ hi
  refine ⟨?_, ?_, Nat.zero_lt_succ _, ?_⟩
  · intro t ht
    obtain ⟨htv, htp, htf⟩ := hp.1 t ht
    exact ⟨htv, htp, htf, hc _ ht⟩
  · rw [binary_value _ center center_full.1 center_full.2, hv]
  · intro u hu hn
    have h : ¬ budget i 63 ≤ u.value (selection i) + tolerance i :=
      fun he => hn (panel_forced i hi u hu he)
    omega

theorem append_forces (P Q : List Tree) (s d r e : Nat) (hp : Forces P s d) (hq : Forces Q r e) :
    Forces (P ++ Q) (s + r) (d + e) := by
  obtain ⟨vp, sp, dp, bp⟩ := hp
  obtain ⟨vq, sq, dq, bq⟩ := hq
  refine ⟨?_, by rw [value_append,sp,sq], by omega, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (vp t) (vq t)
  · intro u hu hn
    have p := bp _ hu hn
    have q := bq _ hu hn
    rw [value_append]
    omega

theorem force_consequences (P : List Tree) (s d : Nat) (hp : Forces P s d) :
    (binary center).optimal P ∧
    (∀ u : Candidate, u.full → (u.optimal P ↔ sameClusters u (binary center))) ∧
    StarDisplays P (0, 2, 1) ∧ allStar P (0, 2, 1) := by
  obtain ⟨_, hs, hd, hgap⟩ := hp
  have ho : (binary center).optimal P := by
    refine ⟨center_full, ?_⟩
    intro u hu
    by_cases h : sameClusters u (binary center)
    · exact Nat.le_of_eq (cluster_value _ _ _ h)
    · have low := hgap _ hu h
      omega
  have ht : ∀ u : Candidate, u.full → (u.optimal P ↔ sameClusters u (binary center)) := by
    intro u hu
    constructor
    · intro hm
      apply Classical.byContradiction
      intro hn
      have low := hgap _ hu hn
      have high := hm.2 _ center_full
      omega
    · intro h
      refine ⟨hu, ?_⟩
      intro v hv
      rw [cluster_value _ _ _ h]
      exact ho.2 _ hv
  have hs' : allStar P (0, 2, 1) := by
    refine ⟨53, ?_, panel_facts.2.2.2.2.2.2.1⟩
    intro v hv
    exact ((ht v hv.1).mp hv 53 (by decide)).mpr ⟨by decide, rfl⟩
  exact ⟨ho, ht, allStar_binary _ _ hs', hs'⟩

theorem every_size (N : Nat) (hN : 3 ≤ N) :
    ∃ P : List Tree, P.length = N ∧
    (∀ t ∈ P, Valid t ∧ Proper t ∧ leaves t = 63 ∧ Contradicts t) ∧
    (binary center).optimal P ∧
    (∀ u : Candidate, u.full → (u.optimal P ↔ sameClusters u (binary center))) ∧
    StarDisplays P (0, 2, 1) ∧ allStar P (0, 2, 1) := by
  have more : ∀ k : Nat, ∀ i ∈ blocks,
      ∃ P, List.length P = (selection i).length + 3*k ∧
        Forces P (budget i 63 + 32*k) (tolerance i + 1 + 2*k) := by
    intro k
    induction k with
    | zero => exact fun i hi => ⟨selection i, by simp, by simpa using block_forces _ hi⟩
    | succ k ih =>
      intro i hi
      obtain ⟨P, hP, h⟩ := ih i hi
      refine ⟨P ++ panel, ?_, ?_⟩
      · rw [List.length_append, hP, show panel.length = 3 by decide]
        omega
      · have base : Forces panel 32 2 := block_forces 7 (by decide)
        have step := append_forces _ _ _ _ _ _ h base
        rw [show budget i 63 + 32*(k+1) = budget i 63 + 32*k + 32 by omega,
          show tolerance i + 1 + 2*(k+1) = tolerance i + 1 + 2*k + 2 by omega]
        exact step
  let k := (N - 3) / 3
  have start : ∃ i ∈ blocks, (selection i).length + 3*k = N := by
    have hm : 3 + 3*k = N ∨ 4 + 3*k = N ∨ 5 + 3*k = N := by unfold k; omega
    rcases hm with h | h | h
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
  obtain ⟨i, hi, hlen⟩ := start
  obtain ⟨P, hP, hp⟩ := more k i hi
  exact ⟨P, hP.trans hlen, hp.1, force_consequences _ _ _ hp⟩

end TripletStar
