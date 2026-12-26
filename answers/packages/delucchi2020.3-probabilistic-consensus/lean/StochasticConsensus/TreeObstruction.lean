import StochasticConsensus.Coupled

namespace StochasticConsensus
namespace FourTaxon
noncomputable section
open scoped BigOperators

abbrev Taxon := Fin 4
abbrev Cluster := Finset Taxon
abbrev TreeState := Finset Cluster

/-- A rooted hierarchy, with an empty-set sentinel that makes restriction literal. -/
def HierarchyOn (U : Cluster) (H : TreeState) : Prop :=
  (∀ C ∈ H, C ⊆ U) ∧ ∅ ∈ H ∧ U ∈ H ∧
    (∀ x ∈ U, {x} ∈ H) ∧
      ∀ C ∈ H, ∀ D ∈ H, Disjoint C D ∨ C ⊆ D ∨ D ⊆ C

/-- Every nonsingleton cluster splits into two nonempty child clusters. -/
def BinaryOn (U : Cluster) (H : TreeState) : Prop :=
  HierarchyOn U H ∧ ∀ C ∈ H, 1 < C.card →
    ∃ A ∈ H, ∃ B ∈ H, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = C

set_option maxSynthPendingDepth 16 in
instance (U : Cluster) (H : TreeState) : Decidable (HierarchyOn U H) := by
  unfold HierarchyOn
  infer_instance

set_option maxSynthPendingDepth 16 in
instance (U : Cluster) (H : TreeState) : Decidable (BinaryOn U H) := by
  unfold BinaryOn
  infer_instance

def Displays (H : TreeState) (a b c : Taxon) : Prop :=
  ∃ C ∈ H, a ∈ C ∧ b ∈ C ∧ c ∉ C

instance (H : TreeState) (a b c : Taxon) : Decidable (Displays H a b c) := by
  unfold Displays
  infer_instance

def restrictTree (V : Cluster) (H : TreeState) : TreeState :=
  H.image (fun C => C ∩ V)

def relabelTree (e : Equiv.Perm Taxon) (H : TreeState) : TreeState :=
  H.image (fun C => C.image e)

theorem displays_symm (H : TreeState) (a b c : Taxon) :
    Displays H a b c ↔ Displays H b a c := by
  constructor <;> rintro ⟨C, hC, ha, hb, hc⟩ <;> exact ⟨C, hC, hb, ha, hc⟩

theorem displays_exclusive {U : Cluster} {H : TreeState}
    (hH : HierarchyOn U H) (a b c : Taxon) :
    ¬ (Displays H a b c ∧ Displays H a c b) := by
  rintro ⟨⟨C, hC, haC, hbC, hcC⟩, ⟨D, hD, haD, hcD, hbD⟩⟩
  rcases hH.2.2.2.2 C hC D hD with hd | hCD | hDC
  · exact Finset.disjoint_left.mp hd haC haD
  · exact hbD (hCD hbC)
  · exact hcC (hDC hcD)

/-- The cover underlying the obstruction needs no laminarity assumption. -/
theorem displays_cover (H : TreeState) (a b c d : Taxon) :
    Displays H b c d → Displays H b c a ∨ Displays H a b d := by
  rintro ⟨C, hC, hb, hc, hd⟩
  by_cases ha : a ∈ C
  · exact Or.inr ⟨C, hC, ha, hb, hd⟩
  · exact Or.inl ⟨C, hC, hb, hc, ha⟩

theorem displays_restrict (V : Cluster) (H : TreeState) (a b c : Taxon)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) :
    Displays (restrictTree V H) a b c ↔ Displays H a b c := by
  constructor
  · rintro ⟨D, hD, haD, hbD, hcD⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨C, hC, (Finset.mem_inter.mp haD).1, (Finset.mem_inter.mp hbD).1,
      fun h => hcD (Finset.mem_inter.mpr ⟨h, hc⟩)⟩
  · rintro ⟨C, hC, haC, hbC, hcC⟩
    exact ⟨C ∩ V, Finset.mem_image.mpr ⟨C, hC, rfl⟩,
      Finset.mem_inter.mpr ⟨haC, ha⟩, Finset.mem_inter.mpr ⟨hbC, hb⟩,
      fun h => hcC (Finset.mem_inter.mp h).1⟩

theorem mem_image_perm (e : Equiv.Perm Taxon) (C : Cluster) (x : Taxon) :
    e x ∈ C.image e ↔ x ∈ C := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    have hyx : y = x := e.injective he
    simpa only [hyx] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem displays_relabel (e : Equiv.Perm Taxon) (H : TreeState) (a b c : Taxon) :
    Displays (relabelTree e H) (e a) (e b) (e c) ↔ Displays H a b c := by
  constructor
  · rintro ⟨D, hD, haD, hbD, hcD⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨C, hC, (mem_image_perm e C a).mp haD,
      (mem_image_perm e C b).mp hbD,
      fun h => hcD ((mem_image_perm e C c).mpr h)⟩
  · rintro ⟨C, hC, haC, hbC, hcC⟩
    exact ⟨C.image e, Finset.mem_image.mpr ⟨C, hC, rfl⟩,
      (mem_image_perm e C a).mpr haC, (mem_image_perm e C b).mpr hbC,
      fun h => hcC ((mem_image_perm e C c).mp h)⟩

def tripleProbability (p : Law TreeState) (a b c : Taxon) : ℝ :=
  p.event (fun H => Displays H a b c)

theorem tripleProbability_symm (p : Law TreeState) (a b c : Taxon) :
    tripleProbability p a b c = tripleProbability p b a c :=
  p.event_congr (fun H => displays_symm H a b c)

theorem tripleProbability_restrict (p : Law TreeState) (V : Cluster)
    (a b c : Taxon) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) :
    tripleProbability (p.map (restrictTree V)) a b c = tripleProbability p a b c := by
  unfold tripleProbability
  rw [Law.event_map]
  exact p.event_congr (fun H => displays_restrict V H a b c ha hb hc)

theorem tripleProbability_invariant (p : Law TreeState) (e : Equiv.Perm Taxon)
    (he : p.map (relabelTree e) = p) (a b c : Taxon) :
    tripleProbability p (e a) (e b) (e c) = tripleProbability p a b c := by
  unfold tripleProbability
  calc
    p.event (fun H => Displays H (e a) (e b) (e c)) =
        (p.map (relabelTree e)).event (fun H => Displays H (e a) (e b) (e c)) :=
      congrArg (fun q : Law TreeState => q.event
        (fun H => Displays H (e a) (e b) (e c))) he.symm
    _ = p.event (fun H => Displays (relabelTree e H) (e a) (e b) (e c)) :=
      Law.event_map _ _ _
    _ = p.event (fun H => Displays H a b c) :=
      p.event_congr (fun H => displays_relabel e H a b c)

theorem tripleProbability_sum_le_one (p : Law TreeState) (U : Cluster)
    (hs : ∀ H, 0 < p.mass H → HierarchyOn U H) (a b c : Taxon) :
    tripleProbability p a b c + tripleProbability p a c b +
      tripleProbability p b c a ≤ 1 := by
  apply p.event_three_le_one
  · intro H hp
    exact displays_exclusive (hs H hp) a b c
  · intro H hp h
    exact displays_exclusive (hs H hp) b a c
      ⟨(displays_symm H a b c).mp h.1, h.2⟩
  · intro H hp h
    exact displays_exclusive (hs H hp) c a b
      ⟨(displays_symm H a c b).mp h.1, (displays_symm H b c a).mp h.2⟩

def BinaryProfile (U : Cluster) (P : List TreeState) : Prop :=
  P ≠ [] ∧ ∀ H ∈ P, BinaryOn U H

/-- The axioms are imposed on literal tree laws; repetition invariance is explicit. -/
structure Method where
  law : Cluster → List TreeState → Law TreeState
  supported : ∀ U P, BinaryProfile U P →
    ∀ H, 0 < (law U P).mass H → HierarchyOn U H
  anonymous : ∀ U P Q, BinaryProfile U P → P.Perm Q → law U P = law U Q
  neutral : ∀ (e : Equiv.Perm Taxon) U P, BinaryProfile U P →
    (law U P).map (relabelTree e) = law (U.image e) (P.map (relabelTree e))
  repeat_eq : ∀ U A B, BinaryOn U A → BinaryOn U B →
    law U [A, A, B] = law U [A, B]

def ExactRestrictions (M : Method) : Prop :=
  ∀ U V P, BinaryProfile U P → V ⊆ U → V.Nonempty →
    (M.law U P).map (restrictTree V) = M.law V (P.map (restrictTree V))

def ParetoTriples (M : Method) : Prop :=
  ∀ U P, BinaryProfile U P → ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    (∀ H ∈ P, Displays H a b c) → tripleProbability (M.law U P) a b c = 1

theorem law_invariant (M : Method) (U : Cluster) (P : List TreeState)
    (hP : BinaryProfile U P) (e : Equiv.Perm Taxon)
    (hU : U.image e = U) (hperm : (P.map (relabelTree e)).Perm P) :
    (M.law U P).map (relabelTree e) = M.law U P := by
  rw [M.neutral e U P hP, hU]
  exact (M.anonymous U P _ hP hperm.symm).symm

abbrev a : Taxon := 0
abbrev b : Taxon := 1
abbrev c : Taxon := 2
abbrev d : Taxon := 3

def allTaxa : Cluster := Finset.univ
def abcTaxa : Cluster := {a, b, c}
def abdTaxa : Cluster := {a, b, d}

def firstTree : TreeState :=
  {∅, {a}, {b}, {c}, {d}, {a, b}, {a, b, c}, allTaxa}
def secondTree : TreeState :=
  {∅, {a}, {b}, {c}, {d}, {a, c}, {a, b, c}, allTaxa}
def thirdTree : TreeState :=
  {∅, {a}, {b}, {c}, {d}, {b, c}, {b, c, d}, allTaxa}
def fullProfile : List TreeState := [firstTree, secondTree, thirdTree]
def abcProfile : List TreeState := fullProfile.map (restrictTree abcTaxa)
def abdProfile : List TreeState := fullProfile.map (restrictTree abdTaxa)
def abdPair : List TreeState := [restrictTree abdTaxa firstTree, restrictTree abdTaxa thirdTree]

theorem full_valid : BinaryProfile allTaxa fullProfile := by
  constructor
  · simp [fullProfile]
  · intro H hH
    simp only [fullProfile, List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl <;> decide

theorem abc_valid : BinaryProfile abcTaxa abcProfile := by
  constructor
  · simp [abcProfile, fullProfile]
  · intro H hH
    simp only [abcProfile, fullProfile, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl <;> decide

theorem abdPair_valid : BinaryProfile abdTaxa abdPair := by
  constructor
  · simp [abdPair]
  · intro H hH
    simp only [abdPair, List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl <;> decide

theorem full_common_triple : ∀ H ∈ fullProfile, Displays H b c d := by
  intro H hH
  simp only [fullProfile, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl <;> decide

def swapAB : Equiv.Perm Taxon := Equiv.swap a b
def swapAC : Equiv.Perm Taxon := Equiv.swap a c
def swapAD : Equiv.Perm Taxon := Equiv.swap a d

/-- All three resolutions occur, so symmetry bounds each by one third. -/
theorem abc_bound (M : Method) :
    tripleProbability (M.law abcTaxa abcProfile) b c a ≤ (1 : ℝ) / 3 := by
  let p := M.law abcTaxa abcProfile
  have hinvAB : p.map (relabelTree swapAB) = p :=
    law_invariant M abcTaxa abcProfile abc_valid swapAB (by decide) (by decide)
  have hinvAC : p.map (relabelTree swapAC) = p :=
    law_invariant M abcTaxa abcProfile abc_valid swapAC (by decide) (by decide)
  have h₁ : tripleProbability p a c b = tripleProbability p b c a := by
    simpa only [show swapAB b = a by decide, show swapAB c = c by decide,
      show swapAB a = b by decide] using tripleProbability_invariant p swapAB hinvAB b c a
  have h₂ : tripleProbability p a b c = tripleProbability p b c a := by
    have h := tripleProbability_invariant p swapAC hinvAC b c a
    simp only [show swapAC b = b by decide, show swapAC c = a by decide,
      show swapAC a = c by decide] at h
    rw [tripleProbability_symm p b a c] at h
    exact h
  have hsum := tripleProbability_sum_le_one p abcTaxa
    (M.supported abcTaxa abcProfile abc_valid) a b c
  change tripleProbability p b c a ≤ (1 : ℝ) / 3
  linarith

/-- Collapsing the duplicate leaves a symmetric pair. -/
theorem abd_bound (M : Method) :
    tripleProbability (M.law abdTaxa abdProfile) a b d ≤ (1 : ℝ) / 2 := by
  have hcollapse : M.law abdTaxa abdProfile = M.law abdTaxa abdPair := by
    have he : abdProfile = [restrictTree abdTaxa firstTree,
        restrictTree abdTaxa firstTree, restrictTree abdTaxa thirdTree] := by decide
    rw [he]
    exact M.repeat_eq abdTaxa _ _ (by decide) (by decide)
  rw [hcollapse]
  let p := M.law abdTaxa abdPair
  have hinv : p.map (relabelTree swapAD) = p :=
    law_invariant M abdTaxa abdPair abdPair_valid swapAD (by decide) (by decide)
  have heq : tripleProbability p b d a = tripleProbability p a b d := by
    have h := tripleProbability_invariant p swapAD hinv a b d
    simp only [show swapAD a = d by decide, show swapAD b = b by decide,
      show swapAD d = a by decide] at h
    rw [tripleProbability_symm p d b a] at h
    exact h
  have hsum : tripleProbability p a b d + tripleProbability p b d a ≤ 1 := by
    apply p.event_two_le_one
    intro H hp h
    exact displays_exclusive (M.supported abdTaxa abdPair abdPair_valid H hp) b a d
      ⟨(displays_symm H a b d).mp h.1, h.2⟩
  change tripleProbability p a b d ≤ (1 : ℝ) / 2
  linarith

/-- Eventwise definition of a total-variation upper bound on finite laws. -/
def Within (p q : Law TreeState) (ε : ℝ) : Prop :=
  ∀ A : TreeState → Prop, |p.event A - q.event A| ≤ ε

theorem event_le_of_within {p q : Law TreeState} {ε : ℝ} (h : Within p q ε)
    (A : TreeState → Prop) : p.event A ≤ q.event A + ε := by
  have h₁ := le_trans (le_abs_self (p.event A - q.event A)) (h A)
  linarith

def WitnessRestrictionBounds (M : Method) (ε₁ ε₂ : ℝ) : Prop :=
  Within ((M.law allTaxa fullProfile).map (restrictTree abcTaxa))
    (M.law abcTaxa abcProfile) ε₁ ∧
  Within ((M.law allTaxa fullProfile).map (restrictTree abdTaxa))
    (M.law abdTaxa abdProfile) ε₂

/-- A quantitative four-taxon bound, with no Pareto assumption. -/
theorem four_taxon_robust (M : Method) (ε₁ ε₂ : ℝ)
    (herr : WitnessRestrictionBounds M ε₁ ε₂) :
    tripleProbability (M.law allTaxa fullProfile) b c d ≤ (5 : ℝ) / 6 + ε₁ + ε₂ := by
  let p := M.law allTaxa fullProfile
  have hA : tripleProbability p b c a ≤ (1 : ℝ) / 3 + ε₁ := by
    have h := event_le_of_within herr.1 (fun H => Displays H b c a)
    change tripleProbability (p.map (restrictTree abcTaxa)) b c a ≤
      tripleProbability (M.law abcTaxa abcProfile) b c a + ε₁ at h
    rw [tripleProbability_restrict p abcTaxa b c a (by decide) (by decide) (by decide)] at h
    linarith [abc_bound M]
  have hB : tripleProbability p a b d ≤ (1 : ℝ) / 2 + ε₂ := by
    have h := event_le_of_within herr.2 (fun H => Displays H a b d)
    change tripleProbability (p.map (restrictTree abdTaxa)) a b d ≤
      tripleProbability (M.law abdTaxa abdProfile) a b d + ε₂ at h
    rw [tripleProbability_restrict p abdTaxa a b d (by decide) (by decide) (by decide)] at h
    linarith [abd_bound M]
  exact event_five_sixths_robust p (fun H => Displays H b c a)
    (fun H => Displays H a b d) (fun H => Displays H b c d)
    (fun H => displays_cover H a b c d) ε₁ ε₂ hA hB

theorem exact_witness_bounds (M : Method) (hR : ExactRestrictions M) :
    WitnessRestrictionBounds M 0 0 := by
  have h₁ := hR allTaxa abcTaxa fullProfile full_valid
    (by intro x hx; exact Finset.mem_univ x) (by decide)
  have h₂ := hR allTaxa abdTaxa fullProfile full_valid
    (by intro x hx; exact Finset.mem_univ x) (by decide)
  constructor
  · intro A
    rw [h₁]
    change |(M.law abcTaxa abcProfile).event A - (M.law abcTaxa abcProfile).event A| ≤ 0
    simp
  · intro A
    rw [h₂]
    change |(M.law abdTaxa abdProfile).event A - (M.law abdTaxa abdProfile).event A| ≤ 0
    simp

theorem four_taxon_five_sixths (M : Method) (hR : ExactRestrictions M) :
    tripleProbability (M.law allTaxa fullProfile) b c d ≤ (5 : ℝ) / 6 := by
  simpa using four_taxon_robust M 0 0 (exact_witness_bounds M hR)

theorem four_taxon_obstruction (M : Method) (hR : ExactRestrictions M)
    (hP : ParetoTriples M) : False := by
  have h := four_taxon_five_sixths M hR
  have hp := hP allTaxa fullProfile full_valid b c d (by decide) (by decide)
    (by decide) full_common_triple
  linarith

theorem four_taxon_one_twelfth (M : Method) (hP : ParetoTriples M) (ε₁ ε₂ : ℝ)
    (herr : WitnessRestrictionBounds M ε₁ ε₂) : (1 : ℝ) / 12 ≤ max ε₁ ε₂ := by
  have h := four_taxon_robust M ε₁ ε₂ herr
  have hp := hP allTaxa fullProfile full_valid b c d (by decide) (by decide)
    (by decide) full_common_triple
  apply one_twelfth_error
  linarith

end
end FourTaxon
end StochasticConsensus
