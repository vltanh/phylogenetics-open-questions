module

public import LSTExtremum.Extremum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators

namespace LSTExtremum

open Cactus

/-- A cycle of length k+3 with a leaf at each of its child ports. -/
def star (k : ℕ) : Cactus := gall k (fun _ => leaf)

/-- Replace one leaf by a tree vertex carrying two pentagons. -/
def grow : Cactus → Cactus
  | leaf => fork (star 2) (star 2)
  | fork a b => fork (grow a) b
  | gall k c => gall k (Function.update c 0 (grow (c 0)))

theorem sum_update_add {k : ℕ} (c : Fin (k + 2) → Cactus)
    (f : Cactus → ℕ) (x : Cactus) (d : ℕ) (h : f x = f (c 0) + d) :
    (∑ i, f (Function.update c 0 x i)) = (∑ i, f (c i)) + d := by
  classical
  calc
    _ = ∑ i, (f (c i) + if i = 0 then d else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · subst i; simp [h]
      · simp [Function.update_of_ne hi, hi]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem grow_stats (C : Cactus) :
    leaves (grow C) = leaves C + 7 ∧
    trees (grow C) = trees C + 1 ∧
    cycles (grow C) = cycles C + 2 ∧
    triangles (grow C) = triangles C ∧
    squares (grow C) = squares C ∧
    excess (grow C) = excess C ∧
    rootGall (grow C) = rootGall C ∧
    links (grow C) = links C := by
  induction C with
  | leaf => norm_num [grow, star, leaves, trees, cycles, triangles, squares,
      excess, rootGall, links]
  | fork a b ha hb =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · change leaves (grow a) + leaves b = leaves a + leaves b + 7
      omega
    · change trees (grow a) + trees b + 1 = trees a + trees b + 1 + 1
      omega
    · change cycles (grow a) + cycles b = cycles a + cycles b + 2
      omega
    · change triangles (grow a) + triangles b = triangles a + triangles b
      omega
    · change squares (grow a) + squares b = squares a + squares b
      omega
    · change excess (grow a) + excess b = excess a + excess b
      omega
    · change links (grow a) + links b = links a + links b
      omega
  | gall k c ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih 0
    have s1 := sum_update_add c leaves (grow (c 0)) 7 h1
    have s2 := sum_update_add c trees (grow (c 0)) 1 h2
    have s3 := sum_update_add c cycles (grow (c 0)) 2 h3
    have s4 := sum_update_add c triangles (grow (c 0)) 0 (by simpa using h4)
    have s5 := sum_update_add c squares (grow (c 0)) 0 (by simpa using h5)
    have s6 := sum_update_add c excess (grow (c 0)) 0 (by simpa using h6)
    have s8 := sum_update_add c (fun D => links D + rootGall D)
      (grow (c 0)) 0 (by simp [h7, h8])
    refine ⟨s1, s2, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · change (∑ i, cycles (Function.update c 0 (grow (c 0)) i)) + 1 =
        (∑ i, cycles (c i)) + 1 + 2
      omega
    · change (∑ i, triangles (Function.update c 0 (grow (c 0)) i)) +
        (if k = 0 then 1 else 0) =
        (∑ i, triangles (c i)) + (if k = 0 then 1 else 0)
      omega
    · change (∑ i, squares (Function.update c 0 (grow (c 0)) i)) +
        (if k = 1 then 1 else 0) =
        (∑ i, squares (c i)) + (if k = 1 then 1 else 0)
      omega
    · change (∑ i, excess (Function.update c 0 (grow (c 0)) i)) + (k - 2) =
        (∑ i, excess (c i)) + (k - 2)
      omega
    · change (∑ i, (links (Function.update c 0 (grow (c 0)) i) +
        rootGall (Function.update c 0 (grow (c 0)) i))) =
        ∑ i, (links (c i) + rootGall (c i))
      simpa using s8

def growTimes : ℕ → Cactus → Cactus
  | 0, C => C
  | q + 1, C => grow (growTimes q C)

theorem growTimes_stats (q : ℕ) (C : Cactus) :
    leaves (growTimes q C) = leaves C + 7 * q ∧
    trees (growTimes q C) = trees C + q ∧
    triangles (growTimes q C) = triangles C ∧
    excess (growTimes q C) = excess C ∧
    links (growTimes q C) = links C := by
  induction q with
  | zero => simp [growTimes]
  | succ q ih =>
    have h := grow_stats (growTimes q C)
    simp only [growTimes]
    omega

/-- Seven seeds, with 4, ..., 10 total leaves after adding the root leaf. -/
def seed (r : Fin 7) : Cactus :=
  match r.val with
  | 0 => star 1
  | 1 => star 2
  | 2 => fork leaf (star 2)
  | 3 => fork (star 1) (star 1)
  | 4 => fork (star 1) (star 2)
  | 5 => fork (star 2) (star 2)
  | _ => gall 1 (fun i => if i = 0 then fork (star 1) (star 2) else leaf)

theorem seed_stats (r : Fin 7) :
    leaves (seed r) = r.val + 3 ∧
    trees (seed r) = (r.val + 5) / 7 ∧
    triangles (seed r) = 0 ∧ excess (seed r) = 0 ∧ links (seed r) = 0 := by
  fin_cases r <;>
    norm_num [seed, star, leaves, trees, triangles, excess, links, rootGall,
      Fin.sum_univ_succ]

def canonical (n : ℕ) : Cactus :=
  growTimes ((n - 4) / 7) (seed ⟨(n - 4) % 7, Nat.mod_lt _ (by omega)⟩)

/-- An actual encoded cactus attaining the bound for every number of leaves. -/
theorem canonical_stats (n : ℕ) (hn : 4 ≤ n) :
    taxa (canonical n) = n ∧
    ExtremalStructure (canonical n) := by
  have hseed := seed_stats (⟨(n - 4) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7)
  have hgrow := growTimes_stats ((n - 4) / 7)
    (seed ⟨(n - 4) % 7, Nat.mod_lt _ (by omega)⟩)
  have hdiv := Nat.mod_add_div (n - 4) 7
  have hmod := Nat.mod_lt (n - 4) (by omega : 0 < 7)
  simp only [canonical, taxa, ExtremalStructure, target]
  simp only [Fin.val_mk] at hseed
  omega

theorem maximum_attained (n : ℕ) (hn : 4 ≤ n) :
    ∃ C : Cactus, taxa C = n ∧ lstScore C = maximum n := by
  obtain ⟨hnC, he⟩ := canonical_stats n hn
  refine ⟨canonical n, hnC, ?_⟩
  have h := (score_eq_maximum_iff (canonical n)).mpr he
  simpa [hnC] using h

theorem largest_lst_score (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {s : ℤ | ∃ C : Cactus, taxa C = n ∧ lstScore C = s} (maximum n) := by
  constructor
  · obtain ⟨C, hC, hs⟩ := maximum_attained n hn
    exact ⟨C, hC, hs⟩
  · rintro s ⟨C, hC, rfl⟩
    simpa [hC] using score_le_maximum C

end LSTExtremum
