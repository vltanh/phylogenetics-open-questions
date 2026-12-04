module
public import ThresholdCP.Defs
import all ThresholdCP.Defs
public section
open scoped Classical
namespace ThresholdCP

private theorem layer_closed {n H : ℕ} (P : Input n H) (h : ℕ) :
    closed P (layers P h) (layers P (h+1)) (h+1) := by
  change closed P (layers P h)
    (fun i j => ∀ E, closed P (layers P h) E (h+1) → E i j) (h+1)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i E hE
    exact hE.1.refl i
  · intro i j hij E hE
    exact hE.1.symm (hij E hE)
  · intro i j k hij hjk E hE
    exact hE.1.trans (hij E hE) (hjk E hE)
  · intro b hb hlo E hE
    exact hE.2.1 b hb hlo
  · intro t ht hprev E hE
    exact hE.2.2.1 t ht hprev
  · intro t ht
    exact ⟨fun hij E hE => (hE.2.2.2.1 t ht).mp (hij E hE),
      fun hij E hE => (hE.2.2.2.1 t ht).mpr (hij E hE)⟩
  · intro t ht
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hij E hE
      exact (hE.2.2.2.2 t ht).1.mp (hij E hE)
    · intro hij E hE
      exact (hE.2.2.2.2 t ht).1.mpr (hij E hE)
    · intro hij E hE
      exact (hE.2.2.2.2 t ht).2.mp (hij E hE)
    · intro hij E hE
      exact (hE.2.2.2.2 t ht).2.mpr (hij E hE)

/-- Lemma 1. Nested equivalence layers encode decreasing depth thresholds. -/
theorem nested (n H : ℕ) (P : Input n H) (h : ℕ) :
    Equivalence (layers P h) ∧ ∀ i j, layers P (h+1) i j → layers P h i j := by
  induction h with
  | zero =>
    exact ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ => trivial⟩
  | succ h ih =>
    have hc := layer_closed P h
    refine ⟨hc.1, ?_⟩
    have hn : closed P (layers P (h+1)) (layers P (h+1)) (h+1+1) := by
      refine ⟨hc.1, ?_, ?_, hc.2.2.2.1, hc.2.2.2.2⟩
      · exact fun b hb hbound => hc.2.1 b hb (by omega)
      · exact fun t ht hac => hc.2.2.1 t ht (ih.2 _ _ hac)
    intro i j hij
    exact hij (layers P (h+1)) hn

private theorem layers_down {n H : ℕ} (P : Input n H) {h k : ℕ}
    (hhk : h ≤ k) {i j : Fin n} (hij : layers P k i j) : layers P h i j := by
  induction hhk with
  | refl => exact hij
  | step _ ih => exact ih ((nested n H P _).2 _ _ hij)

/-- Lemma 1. Every feasible matrix supports each join made at a visited layer. -/
theorem sound (n H : ℕ) (P : Input n H) (D : Matrix n) (hf : feasible P D)
    (h : ℕ) (hh : h ≤ H+1) (i j : Fin n) (hij : layers P h i j) :
    h ≤ D i j := by
  rcases hf with ⟨hsym,hdiag,_,hmin,htriple,hfan,hinterval⟩
  induction h generalizing i j with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    have hd : closed P (layers P h) (fun x y => h+1 ≤ D x y) (h+1) := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro x
        rwa [hdiag x]
      · intro x y hxy
        rwa [hsym y x]
      · exact fun hxy hyz => (le_min hxy hyz).trans (hmin _ _ _)
      · exact fun b hb hlow => hlow.trans (hinterval b hb).1
      · intro t ht hac
        have hbelow := ih (by omega) _ _ hac
        have hstrict := (htriple t ht).1
        omega
      · intro t ht
        change h+1 ≤ D t.a t.c ↔ h+1 ≤ D t.b t.c
        rw [(htriple t ht).2]
      · intro t ht
        rcases hfan t ht with ⟨h₁,h₂⟩
        simp [h₁,h₂]
    exact hij (fun x y => h+1 ≤ D x y) hd

private theorem depth_le_horizon {n H : ℕ} (P : Input n H) (i j : Fin n) :
    depth P i j ≤ H+1 := by
  unfold depth
  refine Finset.sup_le ?_
  intro h hh
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
  exact Nat.le_of_lt_succ hr

private theorem layer_of_depth {n H : ℕ} (P : Input n H) (i j : Fin n) :
    layers P (depth P i j) i j := by
  classical
  unfold depth
  let levels := (Finset.range (H+2)).filter (fun h => layers P h i j)
  change layers P (levels.sup id) i j
  have h0 : 0 ∈ levels := by simp [levels, layers]
  have hmax := Finset.max'_mem levels ⟨0,h0⟩
  have hd : levels.sup id = levels.max' ⟨0,h0⟩ := by
    apply le_antisymm
    · exact Finset.sup_le (fun h hh => Finset.le_max' levels h hh)
    · exact Finset.le_sup (f := id) hmax
  rw [hd]
  exact (Finset.mem_filter.mp hmax).2

private theorem layer_iff_depth {n H : ℕ} (P : Input n H) (h : ℕ) (hh : h ≤ H+1)
    (i j : Fin n) : layers P h i j ↔ h ≤ depth P i j := by
  refine ⟨?_, fun hdep => layers_down P hdep (layer_of_depth P i j)⟩
  intro hLayer
  unfold depth
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hLayer⟩)

private theorem depth_symm {n H : ℕ} (P : Input n H) (i j : Fin n) :
    depth P i j = depth P j i := by
  have bound (x y : Fin n) : depth P x y ≤ depth P y x :=
    (layer_iff_depth P _ (depth_le_horizon P x y) y x).mp
      ((nested n H P _).1.symm (layer_of_depth P x y))
  exact le_antisymm (bound i j) (bound j i)

private theorem depth_le_of_feasible {n H : ℕ} (P : Input n H) (D : Matrix n)
    (hf : feasible P D) (i j : Fin n) : depth P i j ≤ D i j :=
  sound n H P D hf _ (depth_le_horizon P i j) _ _ (layer_of_depth P i j)

private theorem depth_feasible {n H : ℕ} (P : Input n H) (ha : accepted P) :
    feasible P (depth P) := by
  refine ⟨depth_symm P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact le_antisymm (depth_le_horizon P i i)
      ((layer_iff_depth P (H+1) le_rfl i i).mp ((nested n H P (H+1)).1.refl i))
  · intro i j hne
    by_contra! hone
    have htop := (layer_iff_depth P (H+1) le_rfl i j).mpr (by omega)
    exact hne (ha.2 i j htop)
  · intro i j k
    let h := min (depth P i j) (depth P j k)
    have hh : h ≤ H+1 := (min_le_left ..).trans (depth_le_horizon P i j)
    exact (layer_iff_depth P h hh i k).mp
      ((nested n H P h).1.trans ((layer_iff_depth P h hh i j).mpr (min_le_left ..))
        ((layer_iff_depth P h hh j k).mpr (min_le_right ..)))
  · intro t ht
    have hne : t.a ≠ t.c := by
      have ha := (List.nodup_cons.mp t.distinct).1
      exact fun hac => ha (hac ▸ (by simp : t.c ∈ [t.b,t.c]))
    have hlt : depth P t.a t.c ≤ H := by
      by_contra! hone
      exact hne (ha.2 t.a t.c ((layer_iff_depth P (H+1) le_rfl _ _).mpr (by omega)))
    let h := depth P t.a t.c
    have hforce := (layer_closed P h).2.2.1 t ht (layer_of_depth P t.a t.c)
    refine ⟨(layer_iff_depth P (h+1) (by omega) _ _).mp hforce, ?_⟩
    have equal (k : ℕ) : layers P k t.a t.c ↔ layers P k t.b t.c := by
      cases k with
      | zero => exact Iff.rfl
      | succ k => exact (layer_closed P k).2.2.2.1 t ht
    exact le_antisymm
      ((layer_iff_depth P _ (depth_le_horizon P t.a t.c) _ _).mp
        ((equal _).mp (layer_of_depth P t.a t.c)))
      ((layer_iff_depth P _ (depth_le_horizon P t.b t.c) _ _).mp
        ((equal _).mpr (layer_of_depth P t.b t.c)))
  · intro t ht
    have equal (k : ℕ) : (layers P k t.a t.b ↔ layers P k t.a t.c) ∧
        (layers P k t.a t.c ↔ layers P k t.b t.c) := by
      cases k with
      | zero => exact ⟨Iff.rfl,Iff.rfl⟩
      | succ k => exact (layer_closed P k).2.2.2.2 t ht
    refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
    · exact (layer_iff_depth P _ (depth_le_horizon P t.a t.b) _ _).mp
        ((equal _).1.mp (layer_of_depth P t.a t.b))
    · exact (layer_iff_depth P _ (depth_le_horizon P t.a t.c) _ _).mp
        ((equal _).1.mpr (layer_of_depth P t.a t.c))
    · exact (layer_iff_depth P _ (depth_le_horizon P t.a t.c) _ _).mp
        ((equal _).2.mp (layer_of_depth P t.a t.c))
    · exact (layer_iff_depth P _ (depth_le_horizon P t.b t.c) _ _).mp
        ((equal _).2.mpr (layer_of_depth P t.b t.c))
  · intro b hb
    have hlo : b.lo ≤ H+1 := by
      have hbnd := b.bounds
      omega
    refine ⟨(layer_iff_depth P b.lo hlo _ _).mp ?_, ?_⟩
    · cases heq : b.lo with
      | zero => trivial
      | succ k => exact (layer_closed P k).2.1 b hb (by omega)
    · by_contra! hhigh
      exact ha.1 _ (depth_le_horizon P b.a b.b) b hb hhigh (layer_of_depth P b.a b.b)

/-- Theorem 2. The acceptance test is exact. -/
theorem feasibility (n H : ℕ) (P : Input n H) :
    accepted P ↔ ∃ D : Matrix n, feasible P D := by
  refine ⟨fun ha => ⟨depth P, depth_feasible P ha⟩, ?_⟩
  rintro ⟨D, hf⟩
  refine ⟨?_, ?_⟩
  · intro h hh b hb hhigh hLayer
    have hbound := sound n H P D hf h hh b.a b.b hLayer
    have hinterval := (hf.2.2.2.2.2.2 b hb).2
    omega
  · intro i j hLayer
    by_contra hne
    have hbound := sound n H P D hf (H+1) le_rfl i j hLayer
    have hmax := hf.2.2.1 i j hne
    omega

/-- Theorem 2. The accepted depth table is the least feasible matrix. -/
theorem least (n H : ℕ) (P : Input n H) (ha : accepted P) :
    feasible P (depth P) ∧ ∀ D : Matrix n, feasible P D → ∀ i j, depth P i j ≤ D i j :=
  ⟨depth_feasible P ha, depth_le_of_feasible P⟩

/-- Theorem 3, doubling estimate for the list containing one repeatedly moved label. -/
theorem move_bound (n k : ℕ) (size : ℕ → ℕ) (hstart : 1 ≤ size 0)
    (hd : ∀ j < k, 2 * size j ≤ size (j+1)) (hend : size k ≤ n) :
    2^k ≤ n := by
  suffices lower : ∀ j ≤ k, 2^j ≤ size j by exact (lower k (le_refl _)).trans hend
  intro j hj
  induction j with
  | zero => simpa using hstart
  | succ i ih =>
    have hi : i < k := by omega
    calc
      2^(i+1) = 2 * 2^i := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * size i := Nat.mul_le_mul_left 2 (ih (by omega))
      _ ≤ size (i+1) := hd i hi

end ThresholdCP
