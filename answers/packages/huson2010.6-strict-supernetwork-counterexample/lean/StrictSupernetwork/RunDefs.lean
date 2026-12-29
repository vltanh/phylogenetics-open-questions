module

public import StrictSupernetwork.Defs

@[expose] public section

namespace StrictSupernetwork

variable {α : Type*}

def Contains (s : List (Split α)) (p : Split α) : Prop :=
  ∃ q ∈ s, SameSplit p q

def UniqueSlots (s : List (Split α)) : Prop :=
  s.Pairwise (fun p q => ¬ SameSplit p q)

def Internal (p : Split α) : Prop :=
  1 < p.1.card ∧ 1 < p.2.card

instance internalDecidable (p : Split α) : Decidable (Internal p) := by
  unfold Internal
  infer_instance

def Extension (p q : Split α) : Prop :=
  p.1 ⊆ q.1 ∧ p.2 ⊆ q.2

variable [DecidableEq α]

def Within (U : Finset α) (s : List (Split α)) : Prop :=
  ∀ p ∈ s, ValidSplit p ∧ support p ⊆ U

def AtRest (s : List (Split α)) : Prop :=
  ∀ m, ¬ LegalMove s m

def deficit (U : Finset α) (s : List (Split α)) : ℕ :=
  (s.map (fun p => U.card - (support p).card)).sum

def Displays (T : InputTree α) (p : Split α) : Prop :=
  ∃ q, Occurs T q ∧ Extension p q

def ValidProfile (U : Finset α) (P : List (InputTree α)) : Prop :=
  ∀ T ∈ P, TreeEncoding T ∧ T.taxa ⊆ U

def FilterGuarantee (U : Finset α) (P : List (InputTree α)) : Prop :=
  ∀ Q : List (InputTree α), Q.map InputTree.taxa = P.map InputTree.taxa →
    (∀ T ∈ Q, TreeEncoding T) →
    ∀ p q, ValidSplit p → FullOn U p → ValidSplit q → FullOn U q →
      Unanimous Q p → Unanimous Q q → Compatible p q

def localEdges (V : Finset α) (p : Split α) : Finset (Split α) :=
  if ValidSplit (restrict p V) then {restrict p V} else ∅

def localTree (p q : Split α) (T : InputTree α) : InputTree α :=
  ⟨T.taxa, localEdges T.taxa p ∪ localEdges T.taxa q ∪ pendantSplits T.taxa⟩


def liftMove {β : Type*} [DecidableEq β] [Fintype α] (f : α → β) (m : Move β) : Move α :=
  ⟨m.i,m.j,liftSplit f m.p,liftSplit f m.q,liftSplit f m.out1,liftSplit f m.out2⟩

end StrictSupernetwork
