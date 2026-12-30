module
public import RankedDistance.Patch
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {Z : Chain n} {p r i j : ℕ}

theorem target_row (w : tree Y) (e : levelAt X p = levelAt Y p)
    (s : adds (levelAt X p) (levelAt X (p+1)) a b)
    (l : p ≤ j) (h : j < n) :
    table X Y (p+1) j = j + if separates (levelAt Y j) a b then 1 else 0 := by
  have t : finer (levelAt X p) (levelAt Y j) := e.symm ▸ w.finer l h
  have c := (w.1.info h).2.2
  unfold table
  split
  next k =>
    obtain ⟨U,u,_,g,z⟩ := (w.proper h).join k
    have m : combines (levelAt X (p+1)) (levelAt Y j) U := by
      refine ⟨u,fun V => ?_⟩
      rw [s.2,g.2]
      exact ⟨fun q => ⟨⟨t _ q.1,q.2⟩,q.1⟩,fun q => ⟨q.2,q.1.2⟩⟩
    rw [m.value]
    omega
  next k =>
    have g : finer (levelAt X (p+1)) (levelAt Y j) := by
      intro V u
      exact (s.2 V).mpr ⟨t _ u,by by_contra f;exact k ⟨V,u,f⟩⟩
    rw [(g.combine (w.proper h)).value]
    omega

theorem table_patch (v : tree X) (w : tree Y) (z : tree Z)
    (l : p ≤ r) (h : r+2 < n) (e : levelAt X p = levelAt Y p)
    (s : adds (levelAt X p) (levelAt X (p+1)) a b)
    (t : ∀ j < n, j ≠ r+1 → levelAt Z j = levelAt Y j)
    (g : adds (levelAt Y r) (levelAt Z (r+1)) a b)
    (i : ℕ) (u : i < n) (j : ℕ) (m : j < n) :
    table X Z i j = tighten (table X Y) r i j := by
  unfold tighten
  split
  next d =>
    subst j
    have zr : levelAt Z r = levelAt Y r := t r (by omega) (by omega)
    have same : table X Z i r = table X Y i r := by rw [table,table,zr]
    have last : table X Z i (r+2) = table X Y i (r+2) := by rw [table,table,t _ h (by omega)]
    rcases le_or_gt i p with a1|a1
    · have f : finer (levelAt X i) (levelAt Y r) :=
        (v.finer a1 (by omega)).trans (by rw [e]; exact w.finer l (by omega))
      have f' := f.trans g.finer
      have f'' := f.trans (w.finer (by omega) h)
      unfold table
      rw [(f.combine (w.proper (by omega))).value,(f'.combine (z.proper m)).value,
        (f''.combine (w.proper h)).value]
      have := (w.1.info (show r < n by omega)).2.2
      have := (z.1.info m).2.2
      have := (w.1.info h).2.2
      omega
    have k : ¬splits (levelAt X i) (levelAt Z r) a b := by
      rintro ⟨V,q,_,x⟩
      exact s.lock ⟨V,v.finer a1 u V q,x⟩
    rw [← zr] at g
    have y := ((table_stairs v z).smooth i u (r+1) h).2
    rw [show r+1+1 = r+2 from rfl,last] at y
    have zero := table_step v z u m g
    rw [ite_eq_right k,same] at zero
    omega
  next d => rw [table,table,t _ m d]

theorem improve (v : tree X) (w : tree Y) (ne : X ≠ Y) :
    ∃ Z, tree Z ∧ hamming Y Z = 1 ∧ flaws n (table X Y) = flaws n (table X Z) + 1 := by
  obtain ⟨p,r,a,b,l,h,e,s,k,m⟩ := next_sep v w ne
  obtain ⟨Z,z,d,t,g⟩ := insert_pair w h k m
  have q := flaws_congr (table_patch v w z l h e s t g)
  refine ⟨Z,z,d,?_⟩
  rw [q]
  apply (table_stairs v w).inversion_drop h
  refine ⟨p+1,by omega,?_⟩
  have y := k.down (w.finer (Nat.le_succ _) (by omega))
  unfold rise
  rw [target_row w e s l (by omega),target_row w e s (show p ≤ r+1 by omega) (by omega),
    target_row w e s (show p ≤ r+2 by omega) h]
  simp [k,y,m]

theorem greedy_walk (v : tree X) (w : tree Y) :
    Walk tree X (flaws n (table X Y)) Y := by
  generalize e : flaws n (table X Y) = k
  induction k using Nat.strong_induction_on generalizing Y with
  | ind k ih =>
    by_cases a : X = Y
    · subst Y
      rw [clean (fun _ h _ l => table_diag v h l)] at e
      exact e ▸ Walk.nil v
    obtain ⟨Z,z,d,g⟩ := improve v w a
    rw [← e,g]
    exact (ih (flaws n (table X Z)) (by omega) z rfl).snoc w ((hamming_symm Z Y).trans d)

end RankedDistance
