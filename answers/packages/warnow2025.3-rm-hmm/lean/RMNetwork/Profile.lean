module
public import RMNetwork.Anchor
public import RMNetwork.Trim
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

/-- All labelled leaf distances from any single switching must match simultaneously. -/
def Covers (A : Arbor X V) (B : Arbor X W) (c d : ℝ) : Prop :=
  ∀ P, A.Pick P → ∃ Q, B.Pick Q ∧
    ∀ x y, A.Pair x y → c * A.length P x y = d * B.length Q x y

structure Same (A : Arbor X V) (B : Arbor X W) (c d : ℝ) : Prop where
  labels : ∀ x, A.used x ↔ B.used x
  forward : A.Covers B c d
  back : B.Covers A d c

variable {c d : ℝ}

lemma Same.symm (s : A.Same B c d) : B.Same A d c :=
  ⟨fun x => (s.labels x).symm, s.back, s.forward⟩

lemma Same.pair (s : A.Same B c d) (m : A.Pair x y) : B.Pair x y :=
  ⟨(s.labels _).mp m.1,(s.labels _).mp m.2.1,m.2.2⟩

lemma Same.find (s : A.Same B 1 1) {P : V → V} (p : A.Pick P) :
    ∃ Q, B.Pick Q ∧ ∀ x y, A.Pair x y → A.length P x y = B.length Q x y := by
  obtain ⟨Q,q,e⟩ := s.forward _ p
  refine ⟨Q,q,fun a b m => ?_⟩
  simpa using e a b m

def Varies (A : Arbor X V) (x y : X) : Prop :=
  A.Pair x y ∧ (∃ P, A.Pick P ∧ A.length P x y = 3) ∧
    (∃ Q, A.Pick Q ∧ A.length Q x y ≠ 3)

end Arbor
end RMNetwork
