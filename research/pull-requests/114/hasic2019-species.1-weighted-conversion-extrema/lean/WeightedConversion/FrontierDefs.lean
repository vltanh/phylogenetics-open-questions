import WeightedConversion.GeneralDefs

namespace WeightedConversion
namespace Frontier

variable {α : Type*} [DecidableEq α]

abbrev Forest (S : Tree α) := List (History S)

def dups {S : Tree α} : Forest S → Multiset (Tree α)
  | [] => 0
  | R::Rs => R.dups + dups Rs

def losses {S : Tree α} : Forest S → Multiset (Tree α)
  | [] => 0
  | R::Rs => R.losses + losses Rs

def liveRoots {S : Tree α} : Forest S → List (Tree α)
  | [] => []
  | R::Rs => match R.project with
    | none => liveRoots Rs
    | some G => G::liveRoots Rs

def deadRoots {S : Tree α} : Forest S → ℕ
  | [] => 0
  | R::Rs => (if R.project.isSome then 0 else 1) + deadRoots Rs

def Dead {S : Tree α} (Rs : Forest S) : Prop := ∀ R ∈ Rs, R.project = none

def Matches {S : Tree α} (Rs : Forest S) (F : List (Tree α)) : Prop :=
  List.Forall₂ (fun R G => Cone.OptionIso R.project (some G)) Rs F

def Realizes {S : Tree α} (Rs : Forest S) (F : List (Tree α)) (k : ℕ) : Prop :=
  List.Forall₂ Cone.Iso (liveRoots Rs) F ∧ deadRoots Rs = k

def taskLive : List (Option (Tree α)) → List (Tree α)
  | [] => []
  | none::Ps => taskLive Ps
  | some G::Ps => G::taskLive Ps

def taskDead : List (Option (Tree α)) → ℕ
  | [] => 0
  | none::Ps => taskDead Ps+1
  | some _::Ps => taskDead Ps

def TaskMatches {S : Tree α} (Rs : Forest S) (Ps : List (Option (Tree α))) : Prop :=
  List.Forall₂ (fun R P => Cone.OptionIso R.project P) Rs Ps

def ForestCapped {S : Tree α} (Rs : Forest S) (B : ℕ) : Prop :=
  ∀ U : Tree α, (Rs.map (General.lostEntries U)).sum ≤ B

/-- One speciation exit for each live frontier clade. The four possibilities
are a lineage in one daughter only, or a native split into both daughters;
OptionIso permits the unordered orientation of the observed gene tree. -/
inductive Routes (A B : Tree α) :
    List (Tree α) → List (Option (Tree α)) → List (Option (Tree α)) → Prop
  | nil : Routes A B [] [] []
  | cons {G : Tree α} {J : List (Tree α)} {p q : Option (Tree α)}
      {Ps Qs : List (Option (Tree α))} :
      Cone.OptionIso (merge p q) (some G) →
      optionLabels p ⊆ A.labels → optionLabels q ⊆ B.labels →
      Routes A B J Ps Qs → Routes A B (G::J) (p::Ps) (q::Qs)

structure Pairing {S : Tree α} (Rs : Forest S) where
  converted : Multiset (Tree α)
  le_dups : converted ≤ dups Rs
  le_losses : converted ≤ losses Rs

def Pairing.cost {S : Tree α} {Rs : Forest S} (P : Pairing Rs) (d l c : ℝ) : ℝ :=
  d*((dups Rs).card-P.converted.card : ℕ)+
  l*((losses Rs).card-P.converted.card : ℕ)+c*P.converted.card

def price {S : Tree α} (Rs : Forest S) (d l c : ℝ) : ℝ :=
  d*(dups Rs).card+l*(losses Rs).card-
    max 0 (d+l-c)*(dups Rs ∩ losses Rs).card

/-- A frontier is a cut through the observed tree. Child order may be
reversed because observed gene trees are unordered in the source model. -/
inductive Cut : Tree α → List (Tree α) → ℕ → Prop
  | stop (G : Tree α) : Cut G [G] 0
  | fork {A B : Tree α} {F J : List (Tree α)} {q r : ℕ} :
      Cut A F q → Cut B J r → Cut (.fork A B) (F++J) (q+r+1)
  | crossed {A B : Tree α} {F J : List (Tree α)} {q r : ℕ} :
      Cut A F q → Cut B J r → Cut (.fork A B) (J++F) (q+r+1)

inductive Cuts : List (Tree α) → List (Tree α) → ℕ → Prop
  | nil : Cuts [] [] 0
  | cons {G : Tree α} {F J K : List (Tree α)} {q r : ℕ} :
      Cut G J q → Cuts F K r → Cuts (G::F) (J++K) (q+r)

/-- Remove only the duplication vertices in the current species cell.
The remaining list consists of literal loss, tip or speciation histories. -/
def exits : {S : Tree α} → History S → Forest S
  | _, .dup R Q => exits R ++ exits Q
  | _, R => [R]

def flatten {S : Tree α} (Rs : Forest S) : Forest S := Rs.flatMap exits

def cellD : {S : Tree α} → History S → ℕ
  | _, .dup R Q => cellD R+cellD Q+1
  | _, _ => 0

def cellN : {S : Tree α} → History S → ℕ
  | _, .dup R Q => cellN R+cellN Q+(if R.project.isSome && Q.project.isSome then 1 else 0)
  | _, _ => 0

def cellH : {S : Tree α} → History S → ℕ
  | _, .dup R Q => cellH R+cellH Q+(if R.project.isSome && Q.project.isSome then 0 else 1)
  | _, _ => 0

def cellL : {S : Tree α} → History S → ℕ
  | _, .loss _ => 1
  | _, .dup R Q => cellL R+cellL Q
  | _, _ => 0

def leftChildren {A B : Tree α} : History (.fork A B) → Forest A
  | .loss _ => []
  | .dup R Q => leftChildren R ++ leftChildren Q
  | .split R _ => [R]

def rightChildren {A B : Tree α} : History (.fork A B) → Forest B
  | .loss _ => []
  | .dup R Q => rightChildren R ++ rightChildren Q
  | .split _ Q => [Q]

def speciationPairs {A B : Tree α} : History (.fork A B) → List (History A × History B)
  | .loss _ => []
  | .dup R Q => speciationPairs R ++ speciationPairs Q
  | .split R Q => [(R,Q)]

def pairLive {A B : Tree α} (p : History A × History B) : Bool :=
  (merge p.1.project p.2.project).isSome

def livePairs {A B : Tree α} (R : History (.fork A B)) :=
  (speciationPairs R).filter pairLive

def deadPairs {A B : Tree α} (R : History (.fork A B)) :=
  (speciationPairs R).filter (fun p => !pairLive p)

def pairParents {A B : Tree α} (Ps : List (History A × History B)) : Forest (.fork A B) :=
  Ps.map (fun p => History.split p.1 p.2)

def passingDead : {S : Tree α} → History S → ℕ
  | _, .loss _ => 0
  | _, .tip _ => 0
  | _, .dup R Q => passingDead R+passingDead Q
  | _, .split R Q => if R.project.isSome || Q.project.isSome then 0 else 1

def extraLeft : {S : Tree α} → History S → ℕ
  | _, .loss _ => 0
  | _, .tip _ => 0
  | _, .dup R Q => extraLeft R+extraLeft Q
  | _, .split R Q => if R.project.isSome then 0 else if Q.project.isSome then 1 else 0

def extraRight : {S : Tree α} → History S → ℕ
  | _, .loss _ => 0
  | _, .tip _ => 0
  | _, .dup R Q => extraRight R+extraRight Q
  | _, .split R Q => if Q.project.isSome then 0 else if R.project.isSome then 1 else 0

/-- Attach anonymous extinct histories to an existing lineage. The projected
gene tree is unchanged, and every attachment is one literal hidden duplication. -/
def attachDead {S : Tree α} (R : History S) : Forest S → History S
  | [] => R
  | E::Es => .dup (attachDead R Es) E

/-- Make k anonymous incoming roots from r anonymous passing histories.
For k>0, surplus passing histories attach to an existing anonymous root;
missing passing histories are completed by local losses. -/
def anonymous (S : Tree α) : ℕ → Forest S → Forest S
  | 0, _ => []
  | 1, [] => [.loss S]
  | 1, E::Es => [attachDead E Es]
  | k+2, [] => List.replicate (k+2) (.loss S)
  | k+2, E::Es => E::anonymous S (k+1) Es

end Frontier
end WeightedConversion
