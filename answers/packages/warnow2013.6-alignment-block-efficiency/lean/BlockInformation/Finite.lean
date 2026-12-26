module
public import BlockInformation.Moments

@[expose] public section
namespace BlockInformationProof
open scoped BigOperators
open BlockInformation Filter

def left (i : Nucleotide) (x : Pattern) : ℚ :=
  (if x 0 = i then 1 else 0) - (if x 3 = i then 1 else 0)
def right (i : Nucleotide) (x : Pattern) : ℚ :=
  (if x 1 = i then 1 else 0) - (if x 2 = i then 1 else 0)
def raw (x : Pattern) : ℚ := ∑ i, left i x * right i x

def paired (p : Pattern → ℚ) : ℚ :=
  ∑ i, ∑ j, (second p (left i) (right i) * second p (left j) (right j) +
        second p (left i) (left j) * second p (right i) (right j) +
        second p (left i) (right j) * second p (right i) (left j))

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

lemma star_moments :
    av (plusPattern 1) (fun x => raw x ^ 2) = 33/64 ∧
    paired (plusPattern 1) = 27/64 := by
  decide +kernel

def facts (p : Pattern → ℚ) (m : ℚ) : Prop :=
  (∑ x, p x) = 1 ∧ (∀ i, av p (left i) = 0) ∧ (∀ i, av p (right i) = 0) ∧ av p raw = m

lemma plus_endpoints : facts (plusPattern 0) (3/8) ∧ facts (plusPattern 1) 0 := by
  unfold facts
  decide +kernel

lemma minus_endpoints : facts (minusPattern 0) (-(3/8)) ∧ facts (minusPattern 1) 0 := by
  unfold facts
  decide +kernel

end BlockInformationProof
