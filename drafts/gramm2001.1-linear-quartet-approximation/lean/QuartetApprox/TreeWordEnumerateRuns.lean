module
public import QuartetApprox.TreeWordEnumerateTuples
public import QuartetApprox.TreeWordEnumerateLayout
@[expose] public section
namespace QuartetApprox.TreeWordEnumerate
open WordProgram
variable {K : Nat}

/-- Exact Cartesian fold by an actual recursively nested finite controller.
The only step premise is execution of the supplied concrete word program;
applications discharge it using the actual predictor/installer/scorer. -/
theorem nested_runs {Q α : Type} (P : WordProgram K Q) (layers : List (Layer K))
    (writes : Finset (Fin (K+1))) (valid : WellFormed layers writes)
    (ns : List Nat) (S T : Nat) (next : List Nat → α → α) (initial : α)
    (Code : α → RegisterFile K → Prop)
    (stable : ∀ state r i word,i∈workRegisters layers → Code state r → Code state (Function.update r i word))
    (reference : RegisterFile K) (bounds : Bounds layers ns reference) (small : WordBound S reference)
    (code : Code initial reference)
    (body : ∀ tuple,Bounded tuple ns → ∀ state r,Bounds layers ns r → Indices layers tuple r →
      WordBound S r → Code state r →
      P.Runs T r (fun final => StreamFrame writes final r ∧ WordBound S final ∧ Code (next tuple state) final)) :
    (nested P layers).2.Runs (clock layers.length S T) reference (fun final =>
      StreamFrame (mutable layers writes) final reference ∧ WordBound S final ∧ Code (fold next ns initial) final) := by
  induction layers generalizing ns next initial Code reference with
  | nil =>
    cases ns with
    | cons n ns => cases bounds
    | nil =>
      simpa only [nested,List.length_nil,clock,mutable,workRegisters,List.toFinset_nil,Finset.empty_union,fold_nil] using
        body [] List.Forall₂.nil initial reference bounds List.Forall₂.nil small code
  | cons l ls ih =>
    cases ns with
    | nil => cases bounds
    | cons n ns =>
      obtain ⟨boundHead,boundTail⟩ := List.forall₂_cons.mp bounds
      have nS : n≤S := by simpa only [boundHead,List.length_replicate] using small l.bound
      let Outer : α → RegisterFile K → Prop := fun state r => Code state r ∧ Bounds (l::ls) (n::ns) r
      let stepNext : Nat → α → α := fun current state => fold (fun tuple state => next (current::tuple) state) ns state
      have outerStable : ∀ state r i word,(i=l.index ∨ i=headSlots l 1 ∨ i=headSlots l 2) →
          Outer state r → Outer state (Function.update r i word) := by
        intro state r i word selected h
        have member : i∈workRegisters (l::ls) := by
          have sel : i=l.index ∨ i=l.counter ∨ i=l.temp := by simpa [headSlots] using selected
          rcases sel with rfl | rfl | rfl <;> simp [workRegisters]
        exact ⟨stable state r i word member h.1,h.2.update i word (fun a ha => (valid.boundWork a ha i member).symm)⟩
      have loopBody : ∀ current : Nat,current<n → ∀ state r,
          StreamFrame (streamMutable (mutable ls writes) (headSlots l) l.index) r reference →
          WordBound S r → Outer state r → r (headSlots l 0)=List.replicate n true →
          r l.index=List.replicate current true → r (headSlots l 2)=[] →
          (nested P ls).2.Runs (clock ls.length S T) r
            (fun final => StreamFrame (mutable ls writes) final r ∧ WordBound S final ∧ Outer (stepNext current state) final) := by
        intro current hc state r _frame rsmall rcode _bound index _temp
        let Inner : α → RegisterFile K → Prop := fun state r => Outer state r ∧ r l.index=List.replicate current true
        have innerStable : ∀ state r i word,i∈workRegisters ls → Inner state r → Inner state (Function.update r i word) := by
          intro state r i word hi h
          have member := mem_work_tail l ls hi
          have sep : l.index≠i := by intro he; subst i; exact head_work_tail valid l.index (Or.inl rfl) hi
          exact ⟨⟨stable state r i word member h.1.1,h.1.2.update i word (fun a ha => (valid.boundWork a ha i member).symm)⟩,
            (Function.update_of_ne sep word r).trans h.2⟩
        have innerBody : ∀ tuple,Bounded tuple ns → ∀ state r,Bounds ls ns r → Indices ls tuple r →
            WordBound S r → Inner state r →
            P.Runs T r (fun final => StreamFrame writes final r ∧ WordBound S final ∧ Inner (next (current::tuple) state) final) := by
          intro tuple htuple state r _bounds indices rsmall h
          have exactIndices : Indices (l::ls) (current::tuple) r := List.Forall₂.cons h.2 indices
          obtain ⟨final,he,hpost⟩ := body (current::tuple) (List.Forall₂.cons hc htuple) state r h.1.2 exactIndices rsmall h.1.1
          refine ⟨final,he,hpost.1,hpost.2.1,⟨?_,?_⟩,?_⟩
          · exact hpost.2.2
          · exact h.1.2.frame writes hpost.1 valid.boundWrites
          · exact (hpost.1 l.index (valid.workWrites l.index (by simp [workRegisters]))).trans h.2
        have tailBounds : Bounds ls ns r := (List.forall₂_cons.mp rcode.2).2
        have execution := ih valid.tail ns (fun tuple state => next (current::tuple) state) state Inner innerStable r tailBounds rsmall ⟨rcode,index⟩ innerBody
        exact execution.post (fun final hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩)
      have indexBound : l.index≠headSlots l 0 := (valid.boundWork l (by simp) l.index (by simp [workRegisters])).symm
      have indexCounter : l.index≠headSlots l 1 := head_index_counter valid
      have indexTemp : l.index≠headSlots l 2 := head_index_temp valid
      have run := rangeFold_runs (nested P ls).2 (headSlots l) (headSlots_injective valid) l.index
        indexBound indexCounter indexTemp (mutable ls writes) (head_bound_not_mutable valid)
        (head_work_not_mutable valid l.index (Or.inl rfl))
        (head_work_not_mutable valid l.counter (Or.inr (Or.inl rfl)))
        (head_work_not_mutable valid l.temp (Or.inr (Or.inr rfl)))
        n S (clock ls.length S T) nS stepNext initial Outer outerStable reference boundHead small ⟨code,bounds⟩ loopBody
      apply run.post
      intro final hp
      refine ⟨mutable_head_frame hp.1,hp.2.1,?_⟩
      have result := hp.2.2.1.1
      simpa only [fold_cons,stepNext] using result

end QuartetApprox.TreeWordEnumerate
