module
public import RankedDistance.Seam
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {p q r : ℕ} {d : Tally n} {x : Fin n}

def window (n p q : ℕ) : Ranks n := univ.filter (fun i => p ≤ i.val ∧ i.val ≤ q)
def endpoint (p q : ℕ) (x : Fin n) := x.val = p ∨ x.val = q
def slot (p : ℕ) (h : q < n) (i : Fin (q+1-p)) : Fin n := ⟨p+i.val,by omega⟩

@[simp] theorem in_window : x ∈ window n p q ↔ p ≤ x.val ∧ x.val ≤ q := by
  simp [window]

theorem window_join (l : p ≤ q) (u : q ≤ r) (n : ℕ) :
    window n p q ∪ window n q r = window n p r := by
  ext x
  simp only [mem_union,in_window]
  omega

theorem window_seam (l : p ≤ q) (u : q ≤ r) (h : q < n) :
    seam (window n p q) (window n q r) ⟨q,h⟩ := by
  refine ⟨in_window.mpr ⟨l,le_rfl⟩,in_window.mpr ⟨le_rfl,u⟩,?_,?_⟩
  · intro i a b
    rw [in_window] at a b
    exact Fin.ext (le_antisymm a.2 b.1)
  intro i a j b e
  simp only [mem_union,in_window] at *
  omega

theorem slot_in (h : q < n) (i : Fin (q+1-p)) : slot p h i ∈ window n p q := by
  simp only [in_window,slot]
  omega

theorem slot_surj (h : q < n) (m : x ∈ window n p q) :
    ∃ i, slot p h i = x := by
  rw [in_window] at m
  exact ⟨⟨x.val-p,by omega⟩,Fin.ext (Nat.add_sub_of_le m.1)⟩

theorem slot_inj (h : q < n) : Function.Injective (slot p h) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem slot_end (h : q < n) (i : Fin (q+1-p)) :
    endpoint p q (slot p h i) ↔ (i.val = 0 ∨ i.val = q-p) := by
  simp only [endpoint,slot]
  omega

theorem tile_slot (X : Chain n) (h : q < n) (i : Fin (q+1-p)) :
    tileOf X p q i = X (slot p h i) := by
  rw [tileOf,dite_eq_left (by omega)]
  rfl

theorem tile_valid (X : Chain n) (p : ℕ) (h : q < n) :
    tileValid (tileOf X p q) ↔ localPath (window n p q) X := by
  constructor
  · intro t i a j b e
    obtain ⟨k,rfl⟩ := slot_surj h a
    obtain ⟨l,rfl⟩ := slot_surj h b
    simp only [slot] at e
    have := t k l (by omega)
    rwa [tile_slot _ h,tile_slot _ h] at this
  intro t i j e
  rw [tile_slot _ h,tile_slot _ h]
  exact t _ (slot_in h i) _ (slot_in h j) (by simp [slot,e,Nat.add_assoc])

theorem match_tile (X Y : Chain n) (p : ℕ) (h : q < n) :
    tileOf X p q = tileOf Y p q ↔ matchesOn (window n p q) X Y := by
  constructor
  · intro e a t
    obtain ⟨i,rfl⟩ := slot_surj h t
    rw [← tile_slot X h i,← tile_slot Y h i,e]
  intro e
  funext i
  rw [tile_slot _ h,tile_slot _ h]
  exact e _ (slot_in h _)

theorem realize_tile (A : tileChain n p q) (h : q < n) : ∃ X : Chain n, tileOf X p q = A := by
  refine ⟨fun x => if t : x.val-p < q+1-p then A ⟨x.val-p,t⟩ else ∅,?_⟩
  funext i
  rw [tile_slot _ h]
  simp only [slot,Nat.add_sub_cancel_left,dite_eq_left i.isLt]

theorem tile_sum (X Y : Chain n) (p : ℕ) (h : q < n) :
    changes (tileOf X p q) (tileOf Y p q) = ∑ i ∈ window n p q, mismatch X Y i := by
  have t (i : Fin (q+1-p)) : mismatch X Y (slot p h i) =
      if tileOf X p q i ≠ tileOf Y p q i then 1 else 0 := by
    rw [tile_slot _ h,tile_slot _ h]
    by_cases x : X (slot p h i) = Y (slot p h i) <;> simp [x,mismatch]
  have e : (∑ i, mismatch X Y (slot p h i)) = ∑ i ∈ window n p q, mismatch X Y i := by
    refine sum_bij (fun i _ => slot p h i) (fun i _ => slot_in h i)
      (fun _ _ _ _ a => slot_inj h a) ?_ (fun _ _ => rfl)
    intro x m
    obtain ⟨i,y⟩ := slot_surj h m
    exact ⟨i,mem_univ _,y⟩
  rw [← e]
  unfold changes
  have e' := Finset.sum_boole (R := ℕ) (fun i => tileOf X p q i ≠ tileOf Y p q i) univ
  rw [Nat.cast_id] at e'
  refine Eq.trans ?_ (e'.symm.trans (sum_congr rfl ?_))
  · apply congrArg Finset.card
    ext i
    simp only [mem_filter]
  intro i _
  rw [t]
  split <;> rfl

theorem tile_one (X Y : Chain n) (p : ℕ) (h : q < n) :
    changes (tileOf X p q) (tileOf Y p q) = 1 ↔ ∃ a, changed (window n p q) X Y a := by
  rw [tile_sum X Y p h]
  have f (i) : mismatch X Y i = if X i ≠ Y i then 1 else 0 := by
    by_cases g : X i = Y i <;> simp [g,mismatch]
  simp only [f,sum_boole,Nat.cast_id,card_eq_one]
  constructor
  · rintro ⟨a,e⟩
    have r := mem_filter.mp (show a ∈ (window n p q).filter (fun x => X x ≠ Y x) by
      rw [e];simp)
    refine ⟨a,r.1,r.2,?_⟩
    intro i j k
    by_contra z
    exact k (mem_singleton.mp (e ▸ mem_filter.mpr ⟨j,z⟩))
  rintro ⟨a,m,i,z⟩
  refine ⟨a,?_⟩
  ext x
  by_cases u : x = a
  · simp [u,m,i]
  rw [mem_filter,mem_singleton]
  exact ⟨fun y => (y.2 (z x y.1 u)).elim,fun y => (u y).elim⟩

end RankedDistance
