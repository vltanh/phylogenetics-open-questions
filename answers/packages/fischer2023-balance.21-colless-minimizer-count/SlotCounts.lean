import DigitSum
import Mathlib.Data.Sym.Card

namespace CollessCounts

open Finset

/-- Mark-indexed placements on an unordered complete binary skeleton. At the
root, unequal marks put the less populated child first. Equal marks give a
genuine unordered pair, including repeated child shapes. -/
def Placement : ℕ → ℕ → Type
  | 0,s => PLift (s ≤ 1)
  | h+1,s =>
    (Σ a : Fin ((s+1)/2), Placement h a × Placement h (s-a)) ⊕
      (PLift (s%2=0) × Sym2 (Placement h (s/2)))

private instance finiteSym {X : Type*} [Finite X] : Finite (Sym2 X) := by
  classical
  letI := Fintype.ofFinite X
  infer_instance

instance finitePlacement (h s : ℕ) : Finite (Placement h s) := by
  induction h generalizing s with
  | zero => unfold Placement; infer_instance
  | succ h ih =>
    letI (t : ℕ) : Finite (Placement h t) := ih t
    unfold Placement
    infer_instance

def unorderedSum {X : Type*} (g : X → ℕ) : Sym2 X → ℕ :=
  Sym2.lift ⟨fun a b => g a+g b,fun _ _ => Nat.add_comm _ _⟩

@[simp] theorem unorderedSum_pair {X : Type*} (g : X → ℕ) (a b : X) :
    unorderedSum g s(a,b) = g a+g b := rfl

def gain : (h s : ℕ) → Placement h s → ℕ
  | 0,_,_ => 0
  | h+1,s,.inl ⟨a,l,r⟩ => gain h a l + gain h (s-a) r + a
  | h+1,s,.inr (_,q) => unorderedSum (gain h (s/2)) q + s/2

theorem gain_bound (h s : ℕ) (p : Placement h s) : gain h s p ≤ digitTotal s := by
  induction h generalizing s with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rcases p with ⟨a,l,r⟩ | ⟨ev,q⟩
    · have ha := a.isLt
      have hb := merge_bound a (s-a)
      rw [min_eq_left (by omega),Nat.add_sub_of_le (by omega)] at hb
      change gain h a l + gain h (s-a) r + a ≤ digitTotal s
      have hl := ih _ l
      have hr := ih _ r
      omega
    · have even := ev.down
      induction q using Sym2.ind with | _ x y =>
        change gain h (s/2) x + gain h (s/2) y + s/2 ≤ digitTotal s
        have eq := half_exact s
        rw [show (s+1)/2=s/2 by omega] at eq
        have hx := ih _ x
        have hy := ih _ y
        omega

abbrev BestPlacement (h s : ℕ) := {p : Placement h s // gain h s p = digitTotal s}
noncomputable def slotCount (h s : ℕ) := Nat.card (BestPlacement h s)

abbrev acceptedSplit (s a : ℕ) := digitTotal a + digitTotal (s-a) + a = digitTotal s

/-- Contributions of a strict smaller-child split and of the central split are disjoint. -/
def BestChildren (h s : ℕ) :=
  (Σ a : Fin ((s+1)/2), PLift (acceptedSplit s a) × BestPlacement h a × BestPlacement h (s-a)) ⊕
  (PLift (s%2=0) × Sym2 (BestPlacement h (s/2)))

private theorem strict_optimal (h s : ℕ) (a : Fin ((s+1)/2))
    (l : Placement h a) (r : Placement h (s-a)) :
    gain h a l + gain h (s-a) r + a = digitTotal s ↔
    acceptedSplit s a ∧ gain h a l = digitTotal a ∧ gain h (s-a) r = digitTotal (s-a) := by
  have ha := a.isLt
  have ub := merge_bound a (s-a)
  rw [min_eq_left (by omega),Nat.add_sub_of_le (by omega)] at ub
  have hl := gain_bound h _ l
  have hr := gain_bound h _ r
  unfold acceptedSplit
  omega

private theorem equal_optimal (h s : ℕ) (even : s%2=0) (q : Sym2 (Placement h (s/2))) :
    unorderedSum (gain h (s/2)) q + s/2 = digitTotal s ↔
    ∀ x ∈ q, gain h (s/2) x = digitTotal (s/2) := by
  induction q using Sym2.ind with | _ x y =>
    rw [unorderedSum_pair,Sym2.forall_mem_pair]
    have eq := half_exact s
    rw [show (s+1)/2=s/2 by omega] at eq
    have hx := gain_bound h _ x
    have hy := gain_bound h _ y
    omega

private def toBestChildren (h s : ℕ) (p : BestPlacement (h+1) s) : BestChildren h s := by
  rcases p with ⟨(⟨a,l,r⟩|⟨ev,q⟩),hp⟩
  · let data := (strict_optimal h s a l r).mp hp
    exact .inl ⟨a,⟨data.1⟩,⟨l,data.2.1⟩,⟨r,data.2.2⟩⟩
  · exact .inr ⟨ev,q.attachWith ((equal_optimal h s ev.down q).mp hp)⟩

private theorem equal_children_good (h s : ℕ) (q : Sym2 (BestPlacement h s)) :
    ∀ x ∈ q.map Subtype.val, gain h s x = digitTotal s := by
  induction q using Sym2.ind with | _ a b =>
    rw [Sym2.map_pair_eq,Sym2.forall_mem_pair]
    exact ⟨a.property,b.property⟩

private def fromBestChildren (h s : ℕ) (c : BestChildren h s) : BestPlacement (h+1) s := by
  rcases c with ⟨a,ev,l,r⟩ | ⟨ev,q⟩
  · exact ⟨.inl ⟨a,l.val,r.val⟩,(strict_optimal h s a _ _).mpr ⟨ev.down,l.property,r.property⟩⟩
  · exact ⟨.inr ⟨ev,q.map Subtype.val⟩,
      (equal_optimal h s ev.down _).mpr (equal_children_good h _ q)⟩

/-- The optimizer decomposition is a bijection, also for two identical children. -/
def bestEquivChildren (h s : ℕ) : BestPlacement (h+1) s ≃ BestChildren h s where
  toFun := toBestChildren h s
  invFun := fromBestChildren h s
  left_inv := by
    rintro ⟨(⟨a,l,r⟩|⟨ev,q⟩),hp⟩
    · rfl
    · apply Subtype.ext
      change Sum.inr (ev,Sym2.map Subtype.val (q.attachWith _)) = Sum.inr (ev,q)
      rw [Sym2.attachWith_map_subtypeVal]
  right_inv := by
    rintro (⟨a,ev,l,r⟩|⟨ev,q⟩)
    · rfl
    · change Sum.inr (ev,(q.map Subtype.val).attachWith _) = Sum.inr (ev,q)
      congr 2
      apply Sym2.map.injective Subtype.val_injective
      rw [Sym2.attachWith_map_subtypeVal]

private theorem cardTruth (p : Prop) [Decidable p] : Nat.card (PLift p) = if p then 1 else 0 := by
  by_cases h : p
  · letI : Nonempty (PLift p) := ⟨⟨h⟩⟩
    simp [h,Nat.card_unique]
  · letI : IsEmpty (PLift p) := ⟨fun x => h x.down⟩
    simp [h]

private theorem cardSym {X : Type*} [Finite X] : Nat.card (Sym2 X) = (Nat.card X+1).choose 2 := by
  classical
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Sym2.card]

/-- Integer recurrence for the number of unlabeled optimal placements on the
actual finite type. The summand with a=0 is the one-sided extension. -/
theorem slotCount_step (h s : ℕ) :
    slotCount (h+1) s = (∑ a ∈ range ((s+1)/2),
      if acceptedSplit s a then slotCount h a * slotCount h (s-a) else 0) +
      if s%2=0 then (slotCount h (s/2)+1).choose 2 else 0 := by
  classical
  rw [slotCount,Nat.card_congr (bestEquivChildren h s)]
  unfold BestChildren
  rw [Nat.card_sum,Nat.card_sigma,Nat.card_prod,cardSym,cardTruth]
  simp only [Nat.card_prod,cardTruth,slotCount,ite_mul,one_mul,zero_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun a => if acceptedSplit s a then
    Nat.card (BestPlacement h a) * Nat.card (BestPlacement h (s-a)) else 0) _

theorem placement_capacity (h s : ℕ) (p : Placement h s) : s ≤ 2^h := by
  induction h generalizing s with
  | zero => exact p.down
  | succ h ih =>
    rw [pow_succ]
    rcases p with ⟨a,l,r⟩ | ⟨ev,q⟩
    · have ha := a.isLt
      have hl := ih _ l
      have hr := ih _ r
      omega
    · have even := ev.down
      induction q using Sym2.ind with | _ x y =>
        have hx := ih _ x
        omega

def emptySlot : (h : ℕ) → Placement h 0
  | 0 => ⟨by decide⟩
  | h+1 => .inr (⟨rfl⟩,Sym2.mk (emptySlot h,emptySlot h))

theorem placement_empty_unique (h : ℕ) (p : Placement h 0) : p=emptySlot h := by
  induction h with
  | zero => exact @Subsingleton.elim (PLift (0≤1)) _ p ⟨by decide⟩
  | succ h ih =>
    rcases p with ⟨a,_,_⟩ | ⟨ev,q⟩
    · exact Fin.elim0 a
    · induction q using Sym2.ind with | _ x y =>
        change Sum.inr (ev,Sym2.mk (x,y)) =
          Sum.inr ((⟨rfl⟩ : PLift (0%2=0)),Sym2.mk (emptySlot h,emptySlot h))
        rw [ih x,ih y]

theorem slotCount_base (s : ℕ) : slotCount 0 s = if s ≤ 1 then 1 else 0 := by
  classical
  by_cases hs : s≤1
  · have sum : digitTotal s = 0 := by
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · simp
      · rw [show 1=0+1 by rfl,digitTotal_succ]; simp
    letI : Nonempty (BestPlacement 0 s) := ⟨⟨⟨hs⟩,by simpa only [gain] using sum.symm⟩⟩
    letI : Subsingleton (BestPlacement 0 s) := inferInstanceAs (Subsingleton {p : PLift (s≤1) // _})
    simp [slotCount,Nat.card_unique,hs]
  · letI : IsEmpty (BestPlacement 0 s) := ⟨fun x => hs x.val.down⟩
    simp [slotCount,hs]

@[simp] theorem slotCount_zero (h : ℕ) : slotCount h 0 = 1 := by
  induction h with
  | zero => simp [slotCount_base]
  | succ h ih => rw [slotCount_step]; simp [ih]

theorem slotCount_beyond (h s : ℕ) (outside : 2^h<s) : slotCount h s = 0 := by
  letI : IsEmpty (BestPlacement h s) := ⟨fun p => (Nat.not_le_of_gt outside) (placement_capacity h s p.val)⟩
  simp [slotCount]

end CollessCounts
