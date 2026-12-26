import TimeConsistentEnumeration.Main
namespace TimeConsistentEnumerationChallenge
open TimeConsistentEnumeration

section Target0
variable {V L S P : Type*} [DecidableEq L]
open TimeConsistentEnumeration.EventGraph

theorem actual_conditioning [SemilatticeInf S] (g : Gene V L)
    (s : SpeciesLCA L S) {a b c : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    timeConsistent (attach g a b c) s ↔
      timeConsistent g s ∧ displays s ({a,b},c) := by
  exact TimeConsistentEnumeration.EventGraph.actual_conditioning g s hab hac hbc

end Target0

section Target1
variable {V L S P : Type*} [DecidableEq L]
open TimeConsistentEnumeration.EventGraph

theorem many_conditioning [SemilatticeInf S] (g : PackedGene L)
    (s : SpeciesLCA L S) (qs : List (Query L)) :
    timeConsistent (attachMany g qs).data s ↔
      timeConsistent g.data s ∧ ∀ q ∈ qs, displays s q.triple := by
  exact TimeConsistentEnumeration.EventGraph.many_conditioning g s qs

end Target1

section Target2
variable {V L S P : Type*} [DecidableEq L]
open TimeConsistentEnumeration.EventGraph

theorem extension_iff {I : Type*} {Nodes : I → Type*}
    [∀ i, SemilatticeInf (Nodes i)] (g : PackedGene L)
    (species : (i : I) → SpeciesLCA L (Nodes i))
    (binary : I → Prop) (qs : List (Query L)) :
    (∃ i, binary i ∧ timeConsistent (attachMany g qs).data (species i)) ↔
      ∃ i, binary i ∧ timeConsistent g.data (species i) ∧
        ∀ q ∈ qs, displays (species i) q.triple := by
  exact TimeConsistentEnumeration.EventGraph.extension_iff g species binary qs

end Target2

section Target3
variable {A T : Type*} [DecidableEq A] [DecidableEq T]

theorem species_code_enumeration (alphabet : Finset A) (trees : Finset T)
    (code : T → List A) (feasible : T → Prop) (depth : ℕ)
    (hcodes : ∀ t ∈ trees, (code t).length = depth ∧
      ∀ a ∈ code t, a ∈ alphabet)
    (hinj : Set.InjOn code (↑trees : Set T))
    (constraints : List A → T → Prop)
    (hrepresentation : ∀ p t, t ∈ trees →
      (constraints p t ↔ p <+: code t))
    (decidePrefix : List A → Bool)
    (hdecision : ∀ p, decidePrefix p = true ↔
      ∃ t ∈ trees, feasible t ∧ constraints p t)
    (w : List A) :
    w ∈ pruned alphabet (codePossible depth decidePrefix) depth [] ↔
      ∃! t, t ∈ trees ∧ feasible t ∧ code t = w := by
  exact TimeConsistentEnumeration.species_code_enumeration alphabet trees code feasible depth hcodes hinj constraints hrepresentation decidePrefix hdecision w

end Target3

section Target4
variable {A T : Type*} [DecidableEq A] [DecidableEq T]

theorem codePossible_oracle_of_constraints
    (alphabet : Finset A) (trees : Finset T) (code : T → List A)
    (feasible : T → Prop) (depth : ℕ)
    (hcodes : ∀ t ∈ trees, (code t).length = depth ∧
      ∀ a ∈ code t, a ∈ alphabet)
    (constraints : List A → T → Prop)
    (hrepresentation : ∀ p t, t ∈ trees →
      (constraints p t ↔ p <+: code t))
    (decidePrefix : List A → Bool)
    (hdecision : ∀ p, decidePrefix p = true ↔
      ∃ t ∈ trees, feasible t ∧ constraints p t) (p : List A) (n : ℕ) :
    codePossible depth decidePrefix p n = true ↔
      HasCompletion alphabet
        (fun w => ∃ t ∈ trees, feasible t ∧ code t = w) p n := by
  exact TimeConsistentEnumeration.codePossible_oracle_of_constraints alphabet trees code feasible depth hcodes constraints hrepresentation decidePrefix hdecision p n

end Target4

section Target5
variable {A : Type*} [DecidableEq A]
variable (B : Finset (Finset A)) (code : Finset A → ℕ)

theorem owner_interval {b h k : Finset A} (hb : Owns B code b h)
    (hhk : h ⊆ k) (hkb : k ⊆ b) : Owns B code b k := by
  exact TimeConsistentEnumeration.owner_interval B code hb hhk hkb

end Target5

section Target6
variable {A : Type*} [DecidableEq A]
variable (B : Finset (Finset A)) (code : Finset A → ℕ)

theorem goodDeletion_downward (feasible : Finset A → Prop) {b d e : Finset A}
    (hup : ∀ h k : Finset A, h ⊆ k → k ⊆ b → feasible h → feasible k)
    (hd : GoodDeletion B code feasible b d) (hed : e ⊆ d) :
    GoodDeletion B code feasible b e := by
  exact TimeConsistentEnumeration.goodDeletion_downward B code feasible hup hd hed

end Target6

section Target7

theorem hierarchy_enumeration {C : Type*} [DecidableEq C]
    (B : Finset (Finset C)) (code : Finset C → ℕ)
    (hinj : Set.InjOn code (↑B : Set (Finset C)))
    (feasible : Finset C → Prop) (h : Finset C)
    (hext : ∃ b ∈ B, h ⊆ b)
    (hup : ∀ b ∈ B, ∀ x y : Finset C,
      x ⊆ y → y ⊆ b → feasible x → feasible y) :
    feasible h ↔ ∃! bd : Finset C × Finset C,
      feasible bd.1 ∧ GoodDeletion B code feasible bd.1 bd.2 ∧ bd.1 \ bd.2 = h := by
  exact TimeConsistentEnumeration.hierarchy_enumeration B code hinj feasible h hext hup

end Target7

end TimeConsistentEnumerationChallenge
