module
public import RankedDistance.Refine
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

@[simp] theorem levelAt_fin (X : Chain n) (i : Fin n) : levelAt X i.val = X i :=
  dite_eq_left i.isLt

variable {i j : ℕ}

theorem valid.base (v : valid X) (h : 0 < n) : levelAt X 0 = start n := by
  rw [levelAt,dite_eq_left h]; exact v.1 _ rfl

theorem valid.top (v : valid X) (h : i+1 = n) : levelAt X i = {univ} := by
  rw [levelAt,dite_eq_left (show i < n by omega)]
  exact v.2.1 _ h

theorem valid.move (v : valid X) (h : i+1 < n) : Step (levelAt X i) (levelAt X (i+1)) := by
  simp only [levelAt,dite_eq_left h,dite_eq_left (show i < n by omega)]
  exact v.2.2 _ _ rfl

theorem valid.info (v : valid X) (h : i < n) :
    markers (levelAt X i) ∧ full (levelAt X i) ∧ (levelAt X i).card + i = n := by
  rw [levelAt,dite_eq_left h]
  exact v.layer ⟨i,h⟩

theorem tree.proper (v : tree X) (h : i < n) : RankedDistance.proper (levelAt X i) := by
  rw [levelAt,dite_eq_left h]
  exact v.layer _

theorem tree.adds (v : tree X) (h : i+1 < n) :
    ∃ a b, RankedDistance.adds (levelAt X i) (levelAt X (i+1)) a b :=
  (v.1.move h).add (v.proper (by omega)) (v.proper h).1.1

theorem tree.finer (v : tree X) (h : i ≤ j) (l : j < n) :
    RankedDistance.finer (levelAt X i) (levelAt X j) := by
  induction j, h using Nat.le_induction with
  | base => exact RankedDistance.finer.refl _
  | succ j _ ih =>
    obtain ⟨_,_,k⟩ := v.adds l
    exact (ih (by omega)).trans k.finer

theorem tree.compare (v : tree X) (h : i+1 < n) (w : tree Y)
    (e : levelAt X i = levelAt Y i) (d : levelAt X (i+1) ≠ levelAt Y (i+1))
    (p : RankedDistance.adds (levelAt X i) (levelAt X (i+1)) a b) :
    separates (levelAt Y (i+1)) a b := by
  by_contra ne
  have r := w.finer (Nat.le_succ _) h
  rw [← e] at r
  have k : RankedDistance.finer (levelAt X (i+1)) (levelAt Y (i+1)) := by
    intro U u
    exact (p.2 U).mpr ⟨r _ u,by by_contra t;exact ne ⟨U,u,t⟩⟩
  have := (v.1.info h).2.2
  have := (w.1.info h).2.2
  exact d (k.eq (v.proper h) (w.proper h) (by omega))

theorem tree.top_fixed (v : tree X) (h : i+1 = n) (a b : Fin n) :
    ¬separates (levelAt X i) a b := by
  rw [v.1.top h]
  rintro ⟨U,t,p⟩
  exact p (members_iff t (mem_singleton_self _) (mem_univ _) (mem_univ _))

theorem adds.lock (p : RankedDistance.adds C D a b) : ¬separates D a b := by
  rintro ⟨U,r,k⟩
  exact k ((p.2 U).mp r).2

theorem tree.eq_layers (h : ∀ i < n, levelAt X i = levelAt Y i) : X = Y := by
  funext i
  simpa only [levelAt_fin] using h _ i.isLt

end RankedDistance
