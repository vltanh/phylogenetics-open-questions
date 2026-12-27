import YoungMixtures.JohnsonDefs

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

section SumPairs
variable {α β : Type} [Fintype α] [Fintype β]

def stateInl (s : State α) : State (α ⊕ β) :=
  ⟨s.val.map Function.Embedding.inl,by simpa using s.property⟩

def stateInr (s : State β) : State (α ⊕ β) :=
  ⟨s.val.map Function.Embedding.inr,by simpa using s.property⟩

def cross (a : α) (b : β) : State (α ⊕ β) :=
  ⟨{Sum.inl a,Sum.inr b},Finset.card_pair (by simp)⟩

def leftCount (s : State (α ⊕ β)) : ℕ :=
  (s.val.filter (fun u => u.isLeft)).card

@[simp] theorem leftCount_inl (s : State α) : leftCount (stateInl (β := β) s) = 2 := by
  simp [leftCount,stateInl,Finset.filter_map,s.property]

@[simp] theorem leftCount_inr (s : State β) : leftCount (stateInr (α := α) s) = 0 := by
  simp [leftCount,stateInr,Finset.filter_map]

@[simp] theorem leftCount_cross (a : α) (b : β) : leftCount (cross a b) = 1 := by
  unfold leftCount
  apply Finset.card_eq_one.mpr
  refine ⟨Sum.inl a, ?_⟩
  ext u
  cases u <;> simp [cross]

def splitMap : State α ⊕ (α × β) ⊕ State β → State (α ⊕ β)
  | .inl s => stateInl s
  | .inr (.inl ab) => cross ab.1 ab.2
  | .inr (.inr s) => stateInr s

theorem splitMap_injective : Function.Injective (splitMap (α := α) (β := β)) := by
  intro x y h
  have hc := congrArg leftCount h
  rcases x with a | ⟨a,b⟩ | b <;> rcases y with a' | ⟨a',b'⟩ | b'
  · apply congrArg Sum.inl
    apply Subtype.ext
    exact Finset.map_injective Function.Embedding.inl (congrArg Subtype.val h)
  · simp [splitMap] at hc
  · simp [splitMap] at hc
  · simp [splitMap] at hc
  · change cross a b = cross a' b' at h
    have ha : a = a' := by
      have hm : Sum.inl a ∈ (cross a' b').val := by rw [← h]; simp [splitMap,cross]
      simpa [cross] using hm
    have hb : b = b' := by
      have hm : Sum.inr b ∈ (cross a' b').val := by rw [← h]; simp [splitMap,cross]
      simpa [cross] using hm
    subst a'; subst b'; rfl
  · simp [splitMap] at hc
  · simp [splitMap] at hc
  · simp [splitMap] at hc
  · apply congrArg (Sum.inr ∘ Sum.inr)
    apply Subtype.ext
    exact Finset.map_injective Function.Embedding.inr (congrArg Subtype.val h)

theorem splitMap_surjective : Function.Surjective (splitMap (α := α) (β := β)) := by
  intro s
  obtain ⟨u,v,huv,hs⟩ := Finset.card_eq_two.mp s.property
  cases u with
  | inl a =>
      cases v with
      | inl b =>
          have hab : a ≠ b := by simpa using huv
          refine ⟨Sum.inl ⟨{a,b},Finset.card_pair hab⟩,?_⟩
          apply Subtype.ext
          simpa [splitMap,stateInl] using hs.symm
      | inr b =>
          refine ⟨Sum.inr (Sum.inl (a,b)),?_⟩
          exact Subtype.ext hs.symm
  | inr b =>
      cases v with
      | inl a =>
          refine ⟨Sum.inr (Sum.inl (a,b)),?_⟩
          apply Subtype.ext
          simpa [splitMap,cross,Finset.pair_comm] using hs.symm
      | inr c =>
          have hbc : b ≠ c := by simpa using huv
          refine ⟨Sum.inr (Sum.inr ⟨{b,c},Finset.card_pair hbc⟩),?_⟩
          apply Subtype.ext
          simpa [splitMap,stateInr] using hs.symm

/-- The literal hidden-state set decomposes into pairs inside the distinguished
six symbols, mixed pairs, and pairs entirely outside those symbols. -/
def splitEquiv : (State α ⊕ (α × β) ⊕ State β) ≃ State (α ⊕ β) :=
  Equiv.ofBijective splitMap ⟨splitMap_injective,splitMap_surjective⟩

@[simp] theorem overlap_inl (a b : State α) :
    overlap (stateInl (β := β) a) (stateInl b) = overlap a b := by
  apply Fin.ext
  simp [overlap,stateInl,← Finset.map_inter]

@[simp] theorem overlap_inr_inl (a : State β) (b : State α) :
    overlap (stateInr a) (stateInl b) = 0 := by
  apply Fin.ext
  simp only [overlap, Fin.val_zero]
  apply Finset.card_eq_zero.mpr
  ext u
  cases u <;> simp [stateInr, stateInl]

@[simp] theorem overlap_cross_inl (a : α) (b : β) (s : State α) :
    overlap (cross a b) (stateInl s) = if a ∈ s.val then 1 else 0 := by
  by_cases ha : a ∈ s.val
  · simp only [ite_eq_left ha]
    apply Fin.ext
    simp only [overlap, Fin.val_one]
    apply Finset.card_eq_one.mpr
    refine ⟨Sum.inl a, ?_⟩
    ext u
    cases u <;> simp [cross, stateInl]
    intro h
    simpa only [h] using ha
  · simp only [ite_eq_right ha]
    apply Fin.ext
    simp only [overlap, Fin.val_zero]
    apply Finset.card_eq_zero.mpr
    ext u
    cases u <;> simp [cross, stateInl]
    intro h
    simpa only [h] using ha

end SumPairs

theorem card_state (α : Type) [Fintype α] :
    Fintype.card (State α) = (Fintype.card α).choose 2 := by
  let e : State α ≃ (Finset.univ.powersetCard 2 : Finset (Finset α)) := {
    toFun := fun s => ⟨s.val,by simp [Finset.mem_powersetCard,s.property]⟩
    invFun := fun s => ⟨s.val,(Finset.mem_powersetCard.mp s.property).2⟩
    left_inv := by intro s; rfl
    right_inv := by intro s; rfl }
  rw [Fintype.card_congr e]
  simp [Finset.card_powersetCard]

theorem cast_choose_two {K : Type} [Field K] [CharZero K] (q : ℕ) :
    (q.choose 2 : K) = (q : K) * ((q : K) - 1) / 2 := by
  cases q with
  | zero => norm_num
  | succ q =>
      have h := Nat.add_one_mul_choose_eq q 1
      simp only [Nat.choose_one_right,Nat.reduceAdd] at h
      have hc : ((q : K) + 1) * (q : K) = ((q + 1).choose 2 : K) * 2 := by
        exact_mod_cast h
      apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
      push_cast
      linear_combination -hc

end YoungMixtures.Johnson
