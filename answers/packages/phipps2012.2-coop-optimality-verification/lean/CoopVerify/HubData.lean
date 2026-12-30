module

public import CoopVerify.HubDefs
public import CoopVerify.Certificate

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

def witnessChord (i : Fin 12) : Chord :=
  ⟨(splitGaps i).1,(splitGaps i).2,
    (by decide +kernel : ∀ j, (splitGaps j).1 < (splitGaps j).2) i⟩

lemma witness_mem (i : Fin 12) : witnessChord i ∈ NineSupport splitGaps := ⟨i,rfl⟩

def redEvent : Event (NineSupport splitGaps) :=
  ⟨(_, _),witness_mem 0,witness_mem 7,Or.inl (by decide +kernel)⟩

def greenEvent : Event (NineSupport splitGaps) :=
  ⟨(_, _),witness_mem 1,witness_mem 11,Or.inl (by decide +kernel)⟩

def blueEvent : Event (NineSupport splitGaps) :=
  ⟨(_, _),witness_mem 2,witness_mem 5,Or.inl (by decide +kernel)⟩

lemma triangle : ¬ Paint (NineSupport splitGaps) 2 := by
  rintro ⟨c,h⟩
  have rg : Conflict redEvent greenEvent := by
    refine ⟨_,_,.inr rfl,.inl rfl,?_⟩
    unfold Meet
    decide +kernel
  have rb : Conflict redEvent blueEvent := by
    refine ⟨_,_,.inl rfl,.inl rfl,?_⟩
    unfold Meet
    decide +kernel
  have gb : Conflict greenEvent blueEvent := by
    refine ⟨_,_,.inl rfl,.inl rfl,?_⟩
    unfold Meet
    decide +kernel
  have := h _ _ rg
  have := h _ _ rb
  have := h _ _ gb
  omega

end
end CoopVerify
