module

public import NetworkNodalBounds.RailCommon
public import NetworkNodalBounds.Envelope

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} {p q : Fin n ≃ Fin n} {i j : Fin n}


def core (n a b : ℕ) := if b = 0 then 0 else 2*(a-b) - (if a = n-1 then 1 else 0)
def mark (n a : ℕ) := if a = 1 ∨ a = n-1 then 1 else 0
def small (n a b : ℕ) := if a = 1 ∧ 1 < b ∧ b < n-1 then 1 else 0
def large (n a b : ℕ) := if a = n-1 ∧ 1 < b ∧ b < n-1 then 1 else 0

def weights (p : Fin n ≃ Fin n) (i j : Fin n) := core n (p i).val (p j).val
def marks (p : Fin n ≃ Fin n) (i : Fin n) := mark n (p i).val
def lows (p q : Fin n ≃ Fin n) (i : Fin n) := small n (p i).val (q i).val
def highs (p q : Fin n ≃ Fin n) (i : Fin n) := large n (p i).val (q i).val
def shift (p q : Fin n ≃ Fin n) (i : Fin n) := gap (p i).val (q i).val
def motion (p q : Fin n ≃ Fin n) := ∑ i, shift p q i
def column (p q : Fin n ≃ Fin n) := ∑ i, gap (marks p i) (marks q i)
def inside (p q : Fin n ≃ Fin n) :=
  ∑ i, ∑ j, gap (weights p i j) (weights q i j)

theorem zero_iff (hp : FixesFirst p) (i : Fin n) : (p i).val = 0 ↔ i.val = 0 := by
  refine ⟨fun e => ?_,hp i⟩
  let z : Fin n := ⟨0,by omega⟩
  have h : i = z := p.injective (Fin.ext (e.trans (hp z rfl).symm))
  rw [h]

theorem inj (p : Fin n ≃ Fin n) (i j : Fin n) :
    (p i).val = (p j).val ↔ i = j :=
  ⟨fun e => p.injective (Fin.ext e),fun e => congrArg _ (congrArg _ e)⟩

theorem core_eq (n a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    familySplit n a b = core n a b + 1 := by
  simp [familySplit,core,ha,hb,hne]
  split_ifs <;> omega

theorem entry_gap (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) (i j : Fin n) :
    gap (familySplit n (p i).val (p j).val) (familySplit n (q i).val (q j).val) =
      gap (weights p i j) (weights q i j) +
        (if i.val = 0 then shift p q j else 0) +
        (if j.val = 0 then gap (marks p i) (marks q i) else 0) := by
  unfold weights shift marks
  have hi := zero_iff hp i
  have hi' := zero_iff hq i
  have hj := zero_iff hp j
  have hj' := zero_iff hq j
  by_cases he : i = j
  · subst j
    simp [familySplit,core,mark,gap]
    split_ifs <;> omega
  have h₁ := (inj p i j).not.mpr he
  have h₂ := (inj q i j).not.mpr he
  by_cases ha : i.val = 0
  · simp [familySplit,core,ha,hi.mpr ha,hi'.mpr ha,gap]
    split_ifs <;> omega
  by_cases hb : j.val = 0
  · simp [familySplit,core,mark,hb,hj.mpr hb,hj'.mpr hb,hi,hi',ha]
    unfold gap
    split_ifs <;> omega
  rw [core_eq _ _ _ (hi.not.mpr ha) (hj.not.mpr hb) h₁,
      core_eq _ _ _ (hi'.not.mpr ha) (hj'.not.mpr hb) h₂]
  simp [ha,hb,gap]


theorem single (p : Fin n ≃ Fin n) {a : ℕ} (h : a < n) (b : ℕ) :
    (∑ i, if (p i).val = a then b else 0) = b := by
  let z : Fin n := ⟨a,h⟩
  have eq (i : Fin n) : (p i).val = a ↔ i = p.symm z :=
    Iff.trans (Fin.ext_iff (a:=p i) (b:=z)).symm p.eq_symm_apply.symm
  simp [eq]

theorem at_zero (hn : 3 ≤ n) (a : ℕ) : (∑ i : Fin n, if i.val = 0 then a else 0) = a :=
  single (Equiv.refl _) (a:=0) (by omega) a

theorem distance (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) :
    nodal (familyNetwork p) (familyNetwork q) =
      inside p q + motion p q + column p q := by
  have h : nodal (familyNetwork p) (familyNetwork q) = ∑ i, ∑ j,
      gap (familySplit n (p i).val (p j).val) (familySplit n (q i).val (q j).val) := by
    unfold nodal
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    by_cases he : i = j
    · subst j; simp [gap,familySplit]
    rw [ite_eq_left he,family_split_formula hn p _ _ he,family_split_formula hn q _ _ he]
    rfl
  rw [h]
  simp only [entry_gap hn hp hq,sum_add_distrib,at_zero hn]
  unfold inside motion column
  congr 2
  rw [sum_comm]
  simp only [at_zero hn]

end Family

end NetworkNodalBoundsChallenge
