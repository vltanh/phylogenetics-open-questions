module
public import WernQuartets.Restrict
public import WernQuartets.Plans
public import WernQuartets.Scores
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ}

def SymmetricProfile (Q : Profile n) : Prop :=
  (∀ {a b c d}, Apart a b c d → resolve Q a b c d → resolve Q b a c d) ∧
  (∀ {a b c d}, Apart a b c d → resolve Q a b c d → resolve Q c d a b)

lemma cater_rule (r : Fin n → ℕ) {a b c d : Fin n} (h : Apart a b c d) :
    resolve (caterpillar r) a b c d ↔
    max (r a) (r b) < min (r c) (r d) ∨ max (r c) (r d) < min (r a) (r b) :=
  resolve_quad _ h

lemma cycle_rule {a b c d : Fin n} (h : Apart a b c d) :
    resolve (cycleSupport n) a b c d ↔
      resolve (caterpillar geneticRank) a b c d ∨ resolve (caterpillar leftRank) a b c d ∨
        resolve (caterpillar rightRank) a b c d := by
  simp only [cycleSupport,resolve_quad _ h,Set.mem_union,or_assoc]

lemma cycle_symmetry (n : ℕ) : SymmetricProfile (cycleSupport n) := by
  constructor
  · intro a b c d h
    have h' : Apart b a c d := by unfold Apart at *; grind
    rw [cycle_rule h,cycle_rule h']
    simp only [cater_rule _ h,cater_rule _ h',max_comm,min_comm]
    tauto
  · intro a b c d h
    have h' : Apart c d a b := by unfold Apart at *; grind
    rw [cycle_rule h,cycle_rule h']
    simp only [cater_rule _ h,cater_rule _ h']
    tauto

lemma support_symmetry (S : Scaffold n s) : SymmetricProfile (networkSupport S) := by
  unfold networkSupport
  constructor
  · intro a b c d h p
    rw [read_splice S _ h] at p
    rw [read_splice S _ (by unfold Apart at *; grind)]
    rcases p with p|⟨i,q⟩
    · exact .inl p.flip
    · exact .inr ⟨i,(cycle_symmetry _).1 (resolve_apart q) q⟩
  · intro a b c d h p
    rw [read_splice S _ h] at p
    rw [read_splice S _ (by unfold Apart at *; grind)]
    rcases p with p|⟨i,q⟩
    · exact .inl p.swap
    · exact .inr ⟨i,(cycle_symmetry _).2 (resolve_apart q) q⟩

lemma attained (Q : Profile n) (symm : SymmetricProfile Q) (has : (fits n Q).Nonempty) :
    maximizers n Q = fits n Q ∧
      ∀ T ∈ maximizers n Q, quartetSupport Q T = Nat.choose n 4 := by
  obtain ⟨U,hU,eU⟩ := has
  have score {V : Profile n} (hv : V ∈ binaryProfiles n) :=
    support_bound Q V (coherent_binary hv) symm.1 symm.2
  have upper : quartetSupport Q U = Nat.choose n 4 := (score hU).2.mpr eU
  have best (T) (h : T ∈ maximizers n Q) : quartetSupport Q T = Nat.choose n 4 :=
    le_antisymm (score h.1).1 (upper ▸ h.2 U hU)
  refine ⟨Set.Subset.antisymm (fun T h => ⟨h.1,(score h.1).2.mp (best _ h)⟩) ?_,best⟩
  rintro T ⟨h,b⟩
  exact ⟨h,fun V hV => (score hV).1.trans ((score h).2.mpr b).ge⟩

lemma from_rule (hn : 4 ≤ n) {Q : Profile n} (h : Coherent (resolve Q)) :
    Q ∈ binaryProfiles n := by
  have eq : asProfile (resolve Q) = Q := Set.ext (resolve_mem Q)
  exact eq ▸ realize hn _ h

lemma placement_fits (h : 6 ≤ n) (p : Placement n) :
    placementProfile p ∈ fits n (cycleSupport n) := by
  obtain ⟨co,sub⟩ := placement_good h p
  exact ⟨from_rule (by omega) co,sub⟩

lemma plan_fits (hn : 4 ≤ n) (S : Scaffold n s) (p : (c : Fin S.count) → Placement (S.size c)) :
    planProfile S p ∈ fits n (networkSupport S) :=
  ⟨spliced_binary hn S _ (fun i => (placement_good (S.large i) (p i)).1),
    splice_sub S (fun i => (placement_good (S.large i) (p i)).2)⟩

end WernQuartets
