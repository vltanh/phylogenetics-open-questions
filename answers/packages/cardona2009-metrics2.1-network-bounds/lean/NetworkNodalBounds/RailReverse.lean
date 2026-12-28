module

public import NetworkNodalBounds.RailCharges

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} {p q : Fin n ≃ Fin n} {i j : Fin n}


def turn (i : Fin n) : Fin n :=
  if h : i.val = 0 then i else ⟨n-i.val,by omega⟩

theorem turn_symm : Function.Involutive (@turn n) := by
  intro i
  by_cases e : i.val = 0
  · simp [turn,e]
  apply Fin.ext
  unfold turn
  split_ifs <;> simp_all <;> omega

def reverse (n : ℕ) : Fin n ≃ Fin n := ⟨turn,turn,turn_symm,turn_symm⟩

theorem reverse_spec (n : ℕ) : ReverseOthers (Equiv.refl _) (reverse n) := by
  refine ⟨fun _ h => h,fun i h => ?_,fun i h => ?_⟩
  · change (turn i).val = 0
    simp [turn,h]
  change i.val + (turn i).val = n
  simp [turn,h.ne']

theorem no_charge (h : ReverseOthers p q) :
    column p q = 0 := by
  refine sum_eq_zero (fun i _ => ?_)
  have he : marks p i = marks q i := by
    unfold marks mark
    by_cases e : i.val = 0
    · rw [h.1 i e,h.2.1 i e]
    have := h.2.2 i (by omega)
    split_ifs <;> omega
  simp [gap,he]

theorem no_overlap (hn : 3 ≤ n) (h : ReverseOthers p q) :
    inside p q = 2*mass n := by
  have he (i j : Fin n) : gap (weights p i j) (weights q i j) =
      weights p i j + weights q i j := by
    by_cases a : i.val = 0
    · simp [weights,core,gap,h.1 i a,h.2.1 i a]
    by_cases b : j.val = 0
    · simp [weights,core,gap,h.1 j b,h.2.1 j b]
    have := h.2.2 i (by omega)
    have := h.2.2 j (by omega)
    unfold gap weights core
    split_ifs <;> omega
  simp only [inside,he,sum_add_distrib,mass_eq n hn,two_mul]

theorem family_arithmetic (n : ℕ) :
    familyValue n = 2 * mass n + (n-1)^2/2 := by
  have he := square_sum (n-1)
  unfold familyValue mass
  dsimp only
  have h : n-1-1 = n-2 := by omega
  omega

theorem upper (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) :
    nodal (familyNetwork p) (familyNetwork q) ≤ familyValue n := by
  rw [distance hn hp hq,family_arithmetic n]
  have := inside_bound hn hp hq
  have := motion_le hn hp hq
  omega


end Family

theorem reverse_attains {n : ℕ} (hn : 3 ≤ n) (p q : Fin n ≃ Fin n) (h : ReverseOthers p q) :
    nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  rw [Family.distance hn h.1 h.2.1, Family.family_arithmetic n, Family.motion_eq hn h,
    Family.no_overlap hn h, Family.no_charge h, Nat.add_zero]

theorem fixed_leaf_family_diameter (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest {d : ℕ | ∃ p q : Fin n ≃ Fin n,
      FixesFirst p ∧ FixesFirst q ∧ nodal (familyNetwork p) (familyNetwork q) = d}
      (familyValue n) ∧
    ∃ p q : Fin n ≃ Fin n, ReverseOthers p q ∧
      nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  have h := Family.reverse_spec n
  have he := reverse_attains hn _ _ h
  refine ⟨⟨⟨_,_,h.1,h.2.1,he⟩,?_⟩,⟨_,_,h,he⟩⟩
  rintro _ ⟨p,q,hp,hq,rfl⟩
  exact Family.upper hn hp hq

theorem binary_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ N.IsBinary ∧ M.IsBinary ∧
      nodal N M = familyValue n := by
  obtain ⟨_, p, q, _, heq⟩ := fixed_leaf_family_diameter n hn
  obtain ⟨hp, hp'⟩ := family_network_valid hn p
  obtain ⟨hq, hq'⟩ := family_network_valid hn q
  exact ⟨familyNetwork p, familyNetwork q, hp, hq, hp', hq', heq⟩

end NetworkNodalBoundsChallenge
