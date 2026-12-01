import TimeConsistentEnumeration.EventGraph
import TimeConsistentEnumeration.Enumeration
import TimeConsistentEnumeration.CodeBridge
import TimeConsistentEnumeration.Ownership

namespace TimeConsistentEnumeration

variable {A T : Type*} [DecidableEq A] [DecidableEq T]

/-- Instantiate with the three rooted-triplet resolutions, the finite family
of rooted binary species trees, and their complete triplet codes. Injectivity
and the common code length are the standard tree/triplet correspondence.
The oracle contract is supplied by `EventGraph.extension_iff` and the cited
GTC decision algorithm. Every new pruning and duplicate-freedom step is
proved here, rather than assumed of an enumeration routine. -/
theorem tree_code_enumeration (alphabet : Finset A) (trees : Finset T)
    (code : T → List A) (feasible : T → Prop) (depth : ℕ)
    (hcodes : ∀ t ∈ trees, (code t).length = depth ∧
      ∀ a ∈ code t, a ∈ alphabet)
    (hinj : Set.InjOn code (↑trees : Set T))
    (possible : List A → ℕ → Bool)
    (horacle : ∀ p n, possible p n = true ↔
      HasCompletion alphabet
        (fun w => ∃ t ∈ trees, feasible t ∧ code t = w) p n)
    (w : List A) :
    w ∈ pruned alphabet possible depth [] ↔
      ∃! t, t ∈ trees ∧ feasible t ∧ code t = w := by
  rw [pruned_correct alphabet
    (fun w => ∃ t ∈ trees, feasible t ∧ code t = w) possible horacle]
  simp only [List.nil_append]
  constructor
  · rintro ⟨_,_,t,ht,hf,hcode⟩
    refine ⟨t,⟨ht,hf,hcode⟩,?_⟩
    rintro u ⟨hu,_,hucode⟩
    exact hinj hu ht (hucode.trans hcode.symm)
  · rintro ⟨t,⟨ht,hf,hcode⟩,_⟩
    rcases hcodes t ht with ⟨hlen,halphabet⟩
    subst w
    exact ⟨hlen,halphabet,t,ht,hf,rfl⟩

/-- The main code-enumeration statement with the ordinary decision contract
on displayed species-triple constraints. It assumes neither an enumeration
oracle nor the correctness of the prefix traversal. -/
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
  exact tree_code_enumeration alphabet trees code feasible depth hcodes hinj
    (codePossible depth decidePrefix)
    (codePossible_oracle_of_constraints alphabet trees code feasible depth hcodes
      constraints hrepresentation decidePrefix hdecision) w

/-- Exact and unique ownership of every feasible hierarchy. Feasibility
upward-closure is needed only for pruning, handled separately by
`goodDeletion_downward`, and is the source paper's refinement lemma. -/
theorem hierarchy_enumeration {C : Type*} [DecidableEq C]
    (B : Finset (Finset C)) (code : Finset C → ℕ)
    (hinj : Set.InjOn code (↑B : Set (Finset C)))
    (feasible : Finset C → Prop) (h : Finset C)
    (hext : ∃ b ∈ B, h ⊆ b)
    (hup : ∀ b ∈ B, ∀ x y : Finset C,
      x ⊆ y → y ⊆ b → feasible x → feasible y) :
    feasible h ↔ ∃! bd : Finset C × Finset C,
      feasible bd.1 ∧ GoodDeletion B code feasible bd.1 bd.2 ∧ bd.1 \ bd.2 = h := by
  constructor
  · intro hf
    rcases (complete_owned_cover B code feasible h hext).mp hf with ⟨b,d,hgood,heq⟩
    have hfb := goodDeletion_owner_feasible B code feasible (hup b hgood.2.2.1) hgood
    refine ⟨(b,d),⟨hfb,hgood,heq⟩,?_⟩
    rintro ⟨c,e⟩ ⟨_,hce,hceq⟩
    have huniq := owned_outputs_unique B code hinj feasible hce hgood (hceq.trans heq.symm)
    exact Prod.ext huniq.1 huniq.2
  · rintro ⟨⟨b,d⟩,⟨_,hgood,heq⟩,_⟩
    exact (complete_owned_cover B code feasible h hext).mpr ⟨b,d,hgood,heq⟩

end TimeConsistentEnumeration
