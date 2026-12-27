module
public import RankedDistance.Layers
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

def splits (P Q : Cover n) (a b : Fin n) :=
  ∃ U, uniform P U ∧ uniform Q U ∧ ¬(a ∈ U ↔ b ∈ U)

theorem combines.unique (v : combines P Q C) (w : combines P Q D) : C = D :=
  v.1.eq w.1 (fun U u => (v.2 U).mpr ((w.2 U).mp u))
    (fun U u => (w.2 U).mpr ((v.2 U).mp u))

theorem combines.joint_eq (v : combines P Q C) : joint P Q = C := by
  have e : ∃ D, combines P Q D := ⟨_,v⟩
  rw [joint,dite_eq_left e]
  exact combines.unique e.choose_spec v

theorem combines.value (v : combines P Q C) : cost P Q = n - C.card := by
  rw [cost,v.joint_eq]

theorem combines.detect (v : combines P Q C) :
    splits P Q a b ↔ separates C a b := by
  simp only [splits,separates,v.2,and_assoc]

theorem combines.fixed (v : combines P Q C) (e : adds Q D a b)
    (p : ¬splits P Q a b) : combines P D C := by
  refine ⟨v.1,fun U => ?_⟩
  rw [v.2,e.2]
  exact ⟨fun ⟨x,y⟩ => ⟨x,y,by by_contra h;exact p ⟨U,x,y,h⟩⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem combines.grow (v : combines P Q C) (e : adds Q D a b)
    (p : splits P Q a b) : ∃ R, combines P D R ∧ R.card+1 = C.card := by
  obtain ⟨R,r,_,t,l⟩ := v.1.join (v.detect.mp p)
  refine ⟨R,⟨r,fun U => ?_⟩,l⟩
  rw [t.2,v.2,e.2,and_assoc]

theorem combines.step (v : combines P Q C) (e : adds Q D a b) :
    cost P D = cost P Q + if splits P Q a b then 1 else 0 := by
  rw [v.value]
  split
  next h =>
    obtain ⟨R,t,l⟩ := v.grow e h
    rw [t.value]
    have := v.1.1.le
    omega
  next h => rw [(v.fixed e h).value,add_zero]

theorem finer.combine (r : finer P Q) (q : proper Q) : combines P Q Q :=
  ⟨q,fun _ => ⟨fun h => ⟨r _ h,h⟩,And.right⟩⟩

theorem finer.combine_left (r : finer Q P) (p : proper P) : combines P Q P :=
  ⟨p,fun _ => ⟨fun h => ⟨h,r _ h⟩,And.left⟩⟩

variable {i j : ℕ}

theorem combine_exists (u : proper P) (w : tree Y) (l : j < n) :
    ∃ C, combines P (levelAt Y j) C := by
  induction j with
  | zero =>
    rw [w.1.base l]
    exact ⟨_,finer.combine_left (fun _ _ => start_uniform _) u⟩
  | succ j ih =>
    obtain ⟨C,v⟩ := ih (by omega)
    obtain ⟨a,b,e⟩ := w.adds l
    by_cases p : splits P (levelAt Y j) a b
    · obtain ⟨R,t,_⟩ := v.grow e p
      exact ⟨R,t⟩
    exact ⟨C,v.fixed e p⟩

theorem table_step (v : tree X) (w : tree Y) (h : i < n) (l : j+1 < n)
    (e : adds (levelAt Y j) (levelAt Y (j+1)) a b) :
    table X Y i (j+1) = table X Y i j + if splits (levelAt X i) (levelAt Y j) a b then 1 else 0 := by
  obtain ⟨_,z⟩ := combine_exists (v.proper h) w (show j < n by omega)
  exact z.step e

theorem table_diag (v : tree X) (h : i < n) (l : j < n) : table X X i j = max i j := by
  unfold table
  rcases le_total i j with r|r
  · rw [((v.finer r l).combine (v.proper l)).value]
    have := (v.1.info l).2.2
    omega
  rw [((v.finer r h).combine_left (v.proper h)).value]
  have := (v.1.info h).2.2
  omega

end RankedDistance
