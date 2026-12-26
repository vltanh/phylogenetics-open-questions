module
public import RankedDistance.Window
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {p q k : ℕ} {d : Tally n} {U V T : tileChain n p q}

theorem tileWalk.snoc (w : tileWalk U V k) (v : tileValid T)
    (m : changes V T = 1)
    (g : ∀ l : Fin (q+1-p), (l.val = 0 ∨ l.val = q-p) → V l ≠ T l → V l = U l) :
    tileWalk U T (k+1) := by
  obtain ⟨W,a,b,c,f⟩ := w
  refine ⟨fun i => if h : i.val < k+1 then W ⟨i.val,h⟩ else T,?_,?_,?_,?_⟩
  · intro i h
    dsimp only
    rw [dite_eq_left (by omega)]
    exact a _ h
  · intro i h
    dsimp only
    rw [dite_eq_right (by omega)]
  · intro i
    dsimp only
    split
    · exact c _
    exact v
  intro i j h
  dsimp only
  rw [dite_eq_left (by omega)]
  split
  next t =>
    obtain ⟨s,r⟩ := f ⟨i.val,by omega⟩ ⟨j.val,t⟩ h
    refine ⟨s,?_⟩
    intro l e z
    obtain ⟨x,y⟩ := r _ e z
    refine ⟨x,y.trans ?_⟩
    by_contra u
    exact z ((x.trans (g _ e u).symm).trans y.symm)
  next t =>
    rw [b _ (show i.val = k by omega)]
    exact ⟨m,fun l e z => ⟨g _ e z,rfl⟩⟩

def regular (p q : ℕ) (d : Tally n) : Prop := ∀ i, endpoint p q i → d i ≤ 1

theorem Route.tile (r : Route (window n p q) X d Y) (h : q < n) (t : regular p q d) :
    tileWalk (tileOf X p q) (tileOf Y p q) (∑ i ∈ window n p q, d i) := by
  induction r with
  | @nil Y v e =>
    rw [← (match_tile _ _ p h).mpr e]
    simp only [Pi.zero_apply,sum_const_zero]
    exact ⟨fun _ => _,fun _ _ => rfl,fun _ _ => rfl,
      fun _ => (tile_valid _ p h).mpr v,by intro i j g;omega⟩
  | @snoc d Y Z a u m v ih =>
    have y (i) (e : endpoint p q i) : d i + unitAt a i ≤ 1 := t i e
    rw [tally_succ d m.1]
    apply (ih (fun i e => le_trans (Nat.le_add_right _ _) (y i e))).snoc
      ((tile_valid _ p h).mpr v) ((tile_one Y Z p h).mpr ⟨_,m⟩)
    intro l e z
    rw [tile_slot _ h,tile_slot _ h] at z ⊢
    have j : slot p h l = a := by
      by_contra b
      exact z (m.2.2 _ (slot_in h l) b)
    have e' := y _ ((slot_end h l).mpr e)
    rw [j] at e' ⊢
    simp [unitAt] at e'
    exact (u.zero m.1 e').symm

end RankedDistance
