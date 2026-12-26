module
public import CladeTriplets.Profile
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem scan_exists {n : ℕ} (T : Tree n) (f : Bool) :
    ∃ C : Fin n → Clade n, scan T f C := by
  have ex (c d : Fin n) (adj : d.val = c.val+1) :
      ∃ l : Fin n, IsLeast (↑(leftEnd T f c d) : Set (Fin n)) l := by
    have t := (leftEnd_spec T f (show c < d by omega)).2.1
    have h : (leftEnd T f c d).Nonempty := ⟨c,t⟩
    exact ⟨_,min'_mem _ h,fun x u => min'_le _ x u⟩
  let step (k : ℕ) (B : Clade n) : Clade n :=
    if h : k+1 < n then
      advance B ⟨k,by omega⟩ (ex ⟨k,by omega⟩ ⟨k+1,h⟩ rfl).choose
    else ∅
  let C (k : ℕ) := Nat.rec (motive := fun _ => Clade n) ∅ step k
  refine ⟨fun z => C z.val,fun z e => by simp [e,C],?_⟩
  rintro ⟨c,u⟩ ⟨d,v⟩ a
  change d = c+1 at a
  subst d
  refine ⟨_,(ex ⟨c,u⟩ ⟨c+1,v⟩ rfl).choose_spec,?_⟩
  change step c (C c) = _
  simp only [step,dite_eq_left v]

theorem scan_work {n : ℕ} (T : Tree n) (f : Bool) (C : Fin n → Clade n)
    (s : scan T f C) (z : Fin n) :
    (∑ k ∈ range z.val, removals C k) + (C z).card ≤ z.val := by
  induction z using WellFounded.induction (wellFounded_lt (α := Fin n)) with
  | h z ih =>
    by_cases e : z.val = 0
    · simp [e,s.1 z e]
    let c : Fin n := ⟨z.val-1,by omega⟩
    have k : z.val = c.val+1 := by unfold c;dsimp;omega
    obtain ⟨l,_,a⟩ := s.2 c z k
    have q := ih c (show c < z by omega)
    have sub : C z ⊆ insert c (C c) := by
      rw [a]
      exact filter_subset _ _
    have eq : removals C c.val = (insert c (C c) \ C z).card := by
      have h : c.val + 1 < n := by omega
      simp only [removals,dite_eq_left h,show (⟨c.val+1,h⟩ : Fin n) = z from Fin.ext k.symm]
    rw [k,sum_range_succ,eq,card_sdiff_of_subset sub]
    have := card_le_card sub
    have := card_insert_le c (C c)
    omega

end CladeTriplets
