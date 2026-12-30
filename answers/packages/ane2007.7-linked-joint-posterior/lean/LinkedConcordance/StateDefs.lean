module

public import LinkedConcordance.ModelDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p : ℕ}

def start (label : Samples n → Fin p) (m : ℕ) : State n m p :=
  ⟨Finset.univ.image (fun i => ⟨label i, fun _ => {i}⟩), fun _ => ∅⟩

def Chromosome.relabel (b : Chromosome n m p) (φ : Fin p → Fin p) : Chromosome n m p :=
  ⟨φ b.population, b.descendants⟩

def State.relabel (s : State n m p) (φ : Fin p → Fin p) : State n m p :=
  ⟨s.chromosomes.image (fun b => b.relabel φ), s.recorded⟩

def Chromosome.join (b c : Chromosome n m p) : Chromosome n m p :=
  ⟨b.population, fun l => b.descendants l ∪ c.descendants l⟩

def State.merge (s : State n m p) (b c : Chromosome n m p) : State n m p :=
  ⟨insert (b.join c) ((s.chromosomes.erase b).erase c), fun l =>
    if (b.descendants l).Nonempty ∧ (c.descendants l).Nonempty ∧
        2 ≤ ((b.join c).descendants l).card ∧ ((b.join c).descendants l).card < n
    then insert ((b.join c).descendants l) (s.recorded l)
    else s.recorded l⟩

def Chromosome.left (b : Chromosome n m p) (cut : Loci m) : Chromosome n m p :=
  ⟨b.population, fun l => if l < cut then b.descendants l else ∅⟩

def Chromosome.right (b : Chromosome n m p) (cut : Loci m) : Chromosome n m p :=
  ⟨b.population, fun l => if cut ≤ l then b.descendants l else ∅⟩

def Chromosome.carries (b : Chromosome n m p) : Prop :=
  ∃ l, (b.descendants l).Nonempty

instance (b : Chromosome n m p) : Decidable b.carries :=
  inferInstanceAs (Decidable (∃ l, (b.descendants l).Nonempty))

def State.split (s : State n m p) (b : Chromosome n m p) (cut : Loci m) : State n m p :=
  ⟨insert (b.left cut) (insert (b.right cut) (s.chromosomes.erase b)), s.recorded⟩

instance (s : State n m p) : Decidable s.Valid := by
  classical
  exact inferInstance

abbrev World (n m p : ℕ) := {s : State n m p // s.Valid}

def terminal (s : World n m p) : Bool := decide (s.val.chromosomes.card ≤ 1)

def splitSide (i : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ A then Aᶜ else A

def unrooted (i : Fin n) (h : Clades n m) : Clades n m :=
  fun l => ((h l).image (splitSide i)).filter fun A => 2 ≤ A.card ∧ 2 ≤ n - A.card

end LinkedConcordance
