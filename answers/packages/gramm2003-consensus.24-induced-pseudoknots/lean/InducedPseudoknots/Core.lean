module

public import Mathlib

@[expose] public section

namespace InducedPseudoknots

noncomputable section

abbrev Interval := Nat × Nat
abbrev Arc := Nat × Nat
abbrev Match := Nat × Nat
abbrev Fragment := List Interval

structure Input where
  letters : List Nat
  arcs : Finset Arc

def length (s : Input) : Nat := s.letters.length

def touches (a b : Arc) : Prop := a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2

def isMatching (s : Input) : Prop :=
  (∀ e ∈ s.arcs, e.1 < e.2 ∧ e.2 < length s) ∧
    (∀ e ∈ s.arcs, ∀ f ∈ s.arcs, touches e f → e = f)

def positions (fragment : Fragment) : Finset Nat :=
  fragment.toFinset.biUnion fun interval =>
    (Finset.range interval.2).filter fun i => interval.1 ≤ i

def cut (s : Input) (fragment : Fragment) : Finset Arc := by
  classical
  exact s.arcs.filter fun e =>
    (e.1 ∈ positions fragment ∧ e.2 ∉ positions fragment) ∨
      (e.2 ∈ positions fragment ∧ e.1 ∉ positions fragment)

def complete (s : Input) (fragment : Fragment) : Prop := cut s fragment = ∅

def canonical (limit : Nat) (fragment : Fragment) : Prop :=
  (∀ r ∈ fragment, r.1 < r.2 ∧ r.2 ≤ limit) ∧
    fragment.Pairwise (fun a b => a.2 < b.1)

inductive Parse where
  | atom (fragment : Fragment)
  | split (fragment : Fragment) (first second : Parse)

def fragmentOf : Parse → Fragment
  | .atom fragment => fragment
  | .split fragment _ _ => fragment

def atomic (s : Input) (fragment : Fragment) : Prop :=
  (∃ i, positions fragment = {i} ∧
    ∀ e ∈ s.arcs, e.1 ≠ i ∧ e.2 ≠ i) ∨
  (∃ e ∈ s.arcs, positions fragment = {e.1, e.2})

def boundedFragment (s : Input) (fragment : Fragment) : Prop :=
  canonical (length s) fragment ∧ fragment.length ≤ 2 ∧
    0 < (positions fragment).card ∧ complete s fragment

def valid (s : Input) : Parse → Prop
  | .atom fragment => boundedFragment s fragment ∧ atomic s fragment
  | .split fragment first second =>
      boundedFragment s fragment ∧ valid s first ∧ valid s second ∧
      Disjoint (positions (fragmentOf first)) (positions (fragmentOf second)) ∧
      positions fragment = positions (fragmentOf first) ∪ positions (fragmentOf second)

def rootParse (s : Input) (tree : Parse) : Prop :=
  valid s tree ∧ fragmentOf tree = [(0, length s)]

def induced (s t : Input) (witness : Finset Match) : Prop :=
  (∀ p ∈ witness, p.1 < length s ∧ p.2 < length t ∧
    s.letters[p.1]? = t.letters[p.2]?) ∧
  (∀ p ∈ witness, ∀ q ∈ witness, p ≠ q →
    ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2))) ∧
  (∀ p ∈ witness, ∀ q ∈ witness, p.1 < q.1 →
    ((p.1, q.1) ∈ s.arcs ↔ (p.2, q.2) ∈ t.arcs))

def followedBy (a b : Interval) : Prop := a.2 ≤ b.1

def atCut (k₁ k₂ : Nat) (band : Bool) (i j : Nat) : Prop :=
  band = true → i - k₁ ≤ j ∧ j ≤ i + k₂

def placement (m k₁ k₂ : Nat) (band : Bool) (text image : Fragment) : Prop :=
  image.length = text.length ∧
  image.Pairwise followedBy ∧
  ∀ ij ∈ text.zip image, ij.2.1 ≤ ij.2.2 ∧ ij.2.2 ≤ m ∧
    atCut k₁ k₂ band ij.1.1 ij.2.1 ∧ atCut k₁ k₂ band ij.1.2 ij.2.2

def extendsPlacement (text image : Fragment) (witness : Finset Match) : Prop :=
  ∀ p ∈ witness, ∃ ij ∈ text.zip image,
    ij.1.1 ≤ p.1 ∧ p.1 < ij.1.2 ∧ ij.2.1 ≤ p.2 ∧ p.2 < ij.2.2

def insideEnd (image : Fragment) (e : Arc) : Nat :=
  if e.1 ∈ positions image then e.1 else e.2

def keeps (witness : Finset Match) (j : Nat) : Prop := ∃ p ∈ witness, p.2 = j

def correctMask (s : Input) (image : Fragment) (mask : Finset Arc)
    (witness : Finset Match) : Prop :=
  mask ⊆ cut s image ∧
    ∀ e ∈ cut s image, e ∈ mask ↔ keeps witness (insideEnd image e)

def respectsCuts (text image : Fragment) (f : Nat → Nat) : Prop :=
  image = text.map (fun interval => (f interval.1, f interval.2))

def subdivisions (text image childA imageA childB imageB : Fragment) : Prop :=
  (∃ f : Nat → Nat, Monotone f ∧
    respectsCuts text image f ∧ respectsCuts childA imageA f ∧ respectsCuts childB imageB f) ∧
  Disjoint (positions imageA) (positions imageB) ∧
  positions image = positions imageA ∪ positions imageB

def inherited (parentCuts parent childA childB : Finset Arc) : Prop :=
  ∀ e ∈ parentCuts, e ∈ parent ↔ e ∈ childA ∨ e ∈ childB

/-- Feasible derivations of the paper's recurrence, before maximizing
compatible witness sizes at each state. -/
inductive Derivation (s t : Input) (k₁ k₂ : Nat) (band : Bool) :
    Parse → Fragment → Finset Arc → Finset Match → Prop where
  | atom (text image : Fragment) (mask : Finset Arc) (witness : Finset Match)
      (intervals : placement (length t) k₁ k₂ band text image)
      (cap : (cut t image).card ≤ k₂)
      (matching : induced s t witness)
      (uses : extendsPlacement text image witness)
      (bits : correctMask t image mask witness) :
      Derivation s t k₁ k₂ band (.atom text) image mask witness
  | split (text image : Fragment) (left right : Parse) (leftImage rightImage : Fragment)
      (mask keepA keepB : Finset Arc) (matchesA matchesB : Finset Match)
      (intervals : placement (length t) k₁ k₂ band text image)
      (division : subdivisions text image (fragmentOf left) leftImage
        (fragmentOf right) rightImage)
      (cap : (cut t leftImage ∪ cut t rightImage).card ≤ k₂)
      (validBits : mask ⊆ cut t image)
      (passBits : inherited (cut t image) mask keepA keepB)
      (compatible : Disjoint keepA keepB)
      (subA : Derivation s t k₁ k₂ band left leftImage keepA matchesA)
      (subB : Derivation s t k₁ k₂ band right rightImage keepB matchesB) :
      Derivation s t k₁ k₂ band (.split text left right) image mask (matchesA ∪ matchesB)

def budget (s t : Input) (k₁ k₂ : Nat) (witness : Finset Match) : Prop :=
  length s - witness.card ≤ k₁ ∧ length t - witness.card ≤ k₂

def accepts (s t : Input) (k₁ k₂ : Nat) (band : Bool) (tree : Parse) : Prop :=
  ∃ witness, Derivation s t k₁ k₂ band tree [(0, length t)] ∅ witness ∧
    budget s t k₁ k₂ witness

end

end InducedPseudoknots
