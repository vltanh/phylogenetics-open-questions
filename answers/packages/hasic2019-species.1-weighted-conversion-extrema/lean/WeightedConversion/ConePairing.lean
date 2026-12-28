import WeightedConversion.ConeBasic
import WeightedConversion.Conservation

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

theorem dominates_refl {S : Tree α} {R : History S} (P : Pairing R) : Dominates P P :=
  ⟨le_rfl,le_rfl,le_rfl⟩

theorem dominates_trans {S : Tree α} {R Q T : History S}
    {P : Pairing R} {J : Pairing Q} {K : Pairing T}
    (h : Dominates P J) (k : Dominates J K) : Dominates P K :=
  ⟨le_trans k.1 h.1,le_trans k.2.1 h.2.1,le_trans k.2.2 h.2.2⟩

theorem cost_coordinates {S : Tree α} {R : History S} (P : Pairing R) (d l c : ℝ) :
    P.cost d l c = d * R.D + l * (R.L - P.C : ℕ) + (c-d) * P.C := by
  have hb := (pairing_card_bounds P).1
  simp only [Pairing.cost, Nat.cast_sub hb]
  ring

theorem dominated_cost {S : Tree α} {R Q : History S}
    (P : Pairing R) (J : Pairing Q) (h : Dominates P J)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hcd : d ≤ c) :
    J.cost d l c ≤ P.cost d l c := by
  rw [cost_coordinates, cost_coordinates]
  have hD : (Q.D : ℝ) ≤ R.D := by exact_mod_cast h.1
  have hV : ((Q.L-J.C : ℕ) : ℝ) ≤ (R.L-P.C : ℕ) := by exact_mod_cast h.2.1
  have hC : (J.C : ℝ) ≤ P.C := by exact_mod_cast h.2.2
  have h1 := mul_le_mul_of_nonneg_left hD hd
  have h2 := mul_le_mul_of_nonneg_left hV hl
  have h3 := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hcd)
  linarith

/-- If no conversion uses cell s, removing a duplication there and optionally
adding other duplications leaves all existing conversion capacities valid. -/
theorem unpaired_bound {S : Tree α} {R Q : History S} (P : Pairing R)
    (s : Tree α) (A : Multiset (Tree α)) (hs : s ∉ P.converted)
    (hd : Q.dups + {s} = R.dups + A) : P.converted ≤ Q.dups := by
  apply Multiset.le_iff_count.mpr
  intro t
  by_cases ht : t = s
  · subst t
    simp only [Multiset.count_eq_zero_of_notMem hs]
    exact Nat.zero_le _
  · have hp := Multiset.count_le_of_le t P.le_dups
    have he := congrArg (Multiset.count t) hd
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg ht,add_zero] at he
    omega

def prunePairing {S : Tree α} {R Q : History S} (P : Pairing R)
    (W : Multiset (Tree α)) (hd : P.converted ≤ Q.dups)
    (hl : R.losses = Q.losses + W) : Pairing Q where
  converted := P.converted - W
  le_dups := le_trans (Multiset.sub_le_self _ _) hd
  le_losses := by
    apply Multiset.sub_le_iff_le_add.mpr
    simpa only [← hl] using P.le_losses

theorem prune_dominates {S : Tree α} {R Q : History S} (P : Pairing R)
    (W : Multiset (Tree α)) (hd : P.converted ≤ Q.dups)
    (hl : R.losses = Q.losses + W) (hD : Q.D ≤ R.D) :
    Dominates P (prunePairing P W hd hl) := by
  have hC := Multiset.card_le_card (Multiset.sub_le_self P.converted W)
  have hcW := Multiset.card_le_card
    (show P.converted ≤ P.converted - W + W from Multiset.le_sub_add)
  have hL := congrArg Multiset.card hl
  simp only [Multiset.card_add] at hcW hL
  refine ⟨hD,?_,hC⟩
  change Q.losses.card - (P.converted-W).card ≤ R.losses.card - P.converted.card
  omega

def dropPairing {S : Tree α} {R Q : History S} (P : Pairing R)
    (s : Tree α) (hd : Q.dups + {s} = R.dups)
    (hl : Q.losses + {s} = R.losses) : Pairing Q where
  converted := P.converted - {s}
  le_dups := by
    apply Multiset.sub_le_iff_le_add.mpr
    simpa only [hd] using P.le_dups
  le_losses := by
    apply Multiset.sub_le_iff_le_add.mpr
    simpa only [hl] using P.le_losses

theorem drop_dominates {S : Tree α} {R Q : History S} (P : Pairing R)
    (s : Tree α) (hs : s ∈ P.converted)
    (hd : Q.dups + {s} = R.dups) (hl : Q.losses + {s} = R.losses) :
    Dominates P (dropPairing P s hd hl) := by
  have hD := congrArg Multiset.card hd
  have hL := congrArg Multiset.card hl
  have hC := congrArg Multiset.card
    (Multiset.sub_add_cancel (Multiset.singleton_le.mpr hs))
  simp only [Multiset.card_add,Multiset.card_singleton] at hD hL hC
  change Q.dups.card ≤ R.dups.card ∧
    Q.losses.card - (P.converted-{s}).card ≤ R.losses.card-P.converted.card ∧
    (P.converted-{s}).card ≤ P.converted.card
  omega

def shiftPairing {S : Tree α} {R Q : History S} (P : Pairing R)
    (s t : Tree α) (hs : s ∈ P.converted)
    (hd : Q.dups + {s} = R.dups + {t})
    (hl : Q.losses + {s} = R.losses + {t}) : Pairing Q where
  converted := P.converted - {s} + {t}
  le_dups := by
    apply Multiset.le_iff_count.mpr
    intro x
    have hp := Multiset.count_le_of_le x P.le_dups
    have hc := Multiset.count_le_of_le x (Multiset.singleton_le.mpr hs)
    have he := congrArg (Multiset.count x) hd
    simp only [Multiset.count_add,Multiset.count_sub] at *
    omega
  le_losses := by
    apply Multiset.le_iff_count.mpr
    intro x
    have hp := Multiset.count_le_of_le x P.le_losses
    have hc := Multiset.count_le_of_le x (Multiset.singleton_le.mpr hs)
    have he := congrArg (Multiset.count x) hl
    simp only [Multiset.count_add,Multiset.count_sub] at *
    omega

theorem shift_dominates {S : Tree α} {R Q : History S} (P : Pairing R)
    (s t : Tree α) (hs : s ∈ P.converted)
    (hd : Q.dups + {s} = R.dups + {t})
    (hl : Q.losses + {s} = R.losses + {t}) :
    Dominates P (shiftPairing P s t hs hd hl) := by
  have hD := congrArg Multiset.card hd
  have hL := congrArg Multiset.card hl
  have hC := congrArg Multiset.card
    (Multiset.sub_add_cancel (Multiset.singleton_le.mpr hs))
  simp only [Multiset.card_add,Multiset.card_singleton] at hD hL hC
  change Q.dups.card ≤ R.dups.card ∧
    Q.losses.card - (P.converted-{s}+{t}).card ≤ R.losses.card-P.converted.card ∧
    (P.converted-{s}+{t}).card ≤ P.converted.card
  simp only [Multiset.card_add,Multiset.card_singleton]
  omega

theorem mass_drop {S : Tree α} {R Q : History S} (s : Tree α)
    (hd : Q.dups + {s} = R.dups) : mass Q < mass R := by
  have he := congrArg (fun M : Multiset (Tree α) => (M.map Tree.size).sum) hd
  have hs := size_pos s
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton] at he
  change mass Q + s.size = mass R at he
  omega

theorem mass_shift {S : Tree α} {R Q : History S} (s t : Tree α)
    (hd : Q.dups + {s} = R.dups + {t}) (hst : t.size < s.size) :
    mass Q < mass R := by
  have he := congrArg (fun M : Multiset (Tree α) => (M.map Tree.size).sum) hd
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton] at he
  change mass Q + s.size = mass R + t.size at he
  omega

theorem count_drop {S : Tree α} {R Q : History S} (s : Tree α)
    (hd : Q.dups + {s} = R.dups) : Q.D ≤ R.D := by
  have he := congrArg Multiset.card hd
  simp only [Multiset.card_add,Multiset.card_singleton] at he
  change Q.dups.card ≤ R.dups.card
  omega

theorem count_shift {S : Tree α} {R Q : History S} (s t : Tree α)
    (hd : Q.dups + {s} = R.dups + {t}) : Q.D ≤ R.D := by
  have he := congrArg Multiset.card hd
  simp only [Multiset.card_add,Multiset.card_singleton] at he
  change Q.dups.card ≤ R.dups.card
  omega

end Cone
end WeightedConversion
