module
public import RankedDistance.Lower
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {r p i j : ℕ}

def patch (Y : Chain n) (j : ℕ) (U : Cover n) : Chain n :=
  fun i => if i.val = j then U else Y i

theorem patch_at (Y : Chain n) (U : Cover n) (e : i < n) (j : ℕ) :
    levelAt (patch Y j U) i = if i = j then U else levelAt Y i := by
  simp only [levelAt,dite_eq_left e,patch]

theorem patch_one (Y : Chain n) (U : Cover n) (e : j < n) (h : U ≠ levelAt Y j) :
    hamming Y (patch Y j U) = 1 := by
  rw [hamming_one]
  refine ⟨⟨j,e⟩,?_,?_⟩
  · simpa only [levelAt,dite_eq_left e,patch,ite_true] using h.symm
  intro a t
  simp [patch,show a.val ≠ j from fun w => t (Fin.ext w)]

theorem patch_tree (w : tree Y) (h : r+2 < n) (q : proper C)
    (b : Step (levelAt Y r) C) (d : Step C (levelAt Y (r+2))) :
    tree (patch Y (r+1) C) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i e
    simpa [patch,e] using w.1.1 i e
  · intro i e
    simpa [patch,show i.val ≠ r+1 by omega] using w.1.2.1 i e
  · intro i j e
    by_cases v : i.val = r
    · have g : j.val = r+1 := by omega
      rw [← v,levelAt_fin] at b
      simpa [patch,g,show i.val ≠ r+1 by omega] using b
    by_cases t : i.val = r+1
    · have g : j.val = r+2 := by omega
      rw [← g,levelAt_fin] at d
      simpa [patch,t,show j.val ≠ r+1 by omega] using d
    simpa [patch,t,show j.val ≠ r+1 by omega] using w.1.2.2 i j e
  intro i
  unfold patch
  split
  · exact q.1.1
  exact w.2 i

theorem next_sep (v : tree X) (w : tree Y) (ne : X ≠ Y) :
    ∃ p r : ℕ, ∃ a b : Fin n, p ≤ r ∧ r+2 < n ∧ levelAt X p = levelAt Y p ∧
      adds (levelAt X p) (levelAt X (p+1)) a b ∧
      separates (levelAt Y (r+1)) a b ∧ ¬separates (levelAt Y (r+2)) a b := by
  have ex : ∃ i, i < n ∧ levelAt X i ≠ levelAt Y i := by
    by_contra! t
    exact ne (tree.eq_layers t)
  obtain ⟨p,⟨l,d⟩,low⟩ := Nat.findX ex
  cases p with
  | zero => exact (d ((v.1.base l).trans (w.1.base l).symm)).elim
  | succ p =>
    have e : levelAt X p = levelAt Y p := by
      by_contra g
      exact low p (by omega) ⟨by omega,g⟩
    obtain ⟨a,b,t⟩ := v.adds l
    have s := v.compare l w e d t
    have f : ∃ j, j < n ∧ ¬separates (levelAt Y j) a b :=
      ⟨n-1,by omega,w.top_fixed (by omega) a b⟩
    obtain ⟨j,⟨m,u⟩,lo⟩ := Nat.findX f
    have g : p+1 < j := by
      by_contra! k
      exact u (s.down (w.finer k l))
    refine ⟨p,j-2,a,b,by omega,by omega,e,t,?_,?_⟩
    · by_contra q
      exact lo (j-2+1) (by omega) ⟨by omega,q⟩
    rwa [show j-2+2 = j by omega]

theorem insert_pair (w : tree Y) (e : r+2 < n) (x : separates (levelAt Y (r+1)) a b)
    (y : ¬separates (levelAt Y (r+2)) a b) :
    ∃ Z, tree Z ∧ hamming Y Z = 1 ∧
      (∀ j < n, j ≠ r+1 → levelAt Z j = levelAt Y j) ∧
      adds (levelAt Y r) (levelAt Z (r+1)) a b := by
  obtain ⟨U,u,l,t,c⟩ := (w.proper (show r < n by omega)).join
    (x.down (w.finer (Nat.le_succ _) (by omega)))
  have g : finer U (levelAt Y (r+2)) := by
    intro V v
    exact (t.2 V).mpr ⟨w.finer (by omega) e V v,by by_contra b;exact y ⟨V,v,b⟩⟩
  have f := g.step u (w.proper e) (by
    have := (w.1.info e).2.2
    have := (w.1.info (show r < n by omega)).2.2
    omega)
  have ne : U ≠ levelAt Y (r+1) := fun h => t.lock (h.symm ▸ x)
  refine ⟨_,patch_tree w e u l f,patch_one _ _ (by omega) ne,?_,?_⟩
  · intro j h k
    exact (patch_at _ _ h _).trans (ite_eq_right k)
  rwa [patch_at _ _ (by omega),ite_eq_left rfl]

end RankedDistance
