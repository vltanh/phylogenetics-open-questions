import TimeConsistentEnumeration.Enumeration

namespace TimeConsistentEnumeration

variable {A T : Type*} [DecidableEq A] [DecidableEq T]

/-- Fixed-length tree codes turn the suffix semantics of `HasCompletion`
into the usual extension question: does a feasible tree have this prefix?
No enumerator or pruning-oracle correctness is assumed. -/
theorem hasCompletion_iff_code_prefix (alphabet : Finset A) (trees : Finset T)
    (code : T → List A) (feasible : T → Prop) (depth : ℕ)
    (hcodes : ∀ t ∈ trees, (code t).length = depth ∧
      ∀ a ∈ code t, a ∈ alphabet)
    (p : List A) (n : ℕ) (hdepth : p.length + n = depth) :
    HasCompletion alphabet
      (fun w => ∃ t ∈ trees, feasible t ∧ code t = w) p n ↔
      ∃ t ∈ trees, feasible t ∧ p <+: code t := by
  constructor
  · rintro ⟨s, _, _, t, ht, hf, hcode⟩
    exact ⟨t, ht, hf, s, hcode.symm⟩
  · rintro ⟨t, ht, hf, s, hcode⟩
    have hlen := congrArg List.length hcode
    simp only [List.length_append] at hlen
    have htlen := (hcodes t ht).1
    refine ⟨s, by omega, ?_, t, ht, hf, hcode.symm⟩
    intro a ha
    apply (hcodes t ht).2 a
    rw [← hcode]
    exact List.mem_append.mpr (Or.inr ha)

/-- An extension decision contract supplies the entire pruning-oracle
contract, including off-depth inputs. For rooted-triple codes, the decision
contract follows from `EventGraph.extension_iff` and the correspondence
between displaying the prefix queries and extending the complete code. -/
theorem codePossible_oracle (alphabet : Finset A) (trees : Finset T)
    (code : T → List A) (feasible : T → Prop) (depth : ℕ)
    (hcodes : ∀ t ∈ trees, (code t).length = depth ∧
      ∀ a ∈ code t, a ∈ alphabet)
    (decidePrefix : List A → Bool)
    (hdecision : ∀ p, decidePrefix p = true ↔
      ∃ t ∈ trees, feasible t ∧ p <+: code t) (p : List A) (n : ℕ) :
    codePossible depth decidePrefix p n = true ↔
      HasCompletion alphabet
        (fun w => ∃ t ∈ trees, feasible t ∧ code t = w) p n := by
  by_cases hdepth : p.length + n = depth
  · simpa only [codePossible, hdepth, ↓reduceIte] using
      (hdecision p).trans
        (hasCompletion_iff_code_prefix alphabet trees code feasible depth
          hcodes p n hdepth).symm
  · simp only [codePossible, hdepth, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨s, hs, _, t, ht, _, hcode⟩
    have hlen := congrArg List.length hcode
    simp only [List.length_append] at hlen
    have htlen := (hcodes t ht).1
    omega

/-- A decision algorithm stated using displayed prefix constraints can be
used directly once the code representation has identified those constraints
with the prefix relation. The representation fact is about individual trees;
it does not assume that the pruned traversal is correct. -/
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
  apply codePossible_oracle alphabet trees code feasible depth hcodes decidePrefix
  intro q
  rw [hdecision q]
  constructor
  · rintro ⟨t, ht, hf, hc⟩
    exact ⟨t, ht, hf, (hrepresentation q t ht).mp hc⟩
  · rintro ⟨t, ht, hf, hc⟩
    exact ⟨t, ht, hf, (hrepresentation q t ht).mpr hc⟩

end TimeConsistentEnumeration
