module
public import RankedDistance.Trace
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {p q m : ℕ} {I : Ranks n} {d e : Tally n}

def surplus (X Y : Chain n) (d : Tally n) : Tally n := fun i => d i - mismatch X Y i

theorem Route.total (r : Route I X d Y) :
    (∑ i ∈ I, d i) = (∑ i ∈ I, mismatch X Y i) + ∑ i ∈ I, surplus X Y d i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ h => (Nat.add_sub_of_le (r.minimum h)).symm

theorem Route.cost (r : Route univ X d Y) :
    (∑ i, d i) = hamming X Y + ∑ i, surplus X Y d i := by
  rw [r.total,total_mismatch]

theorem surplus_eq (X Y : Chain n) (h : ∀ i ∈ I, d i = e i) :
    (∑ i ∈ I, surplus X Y d i) = ∑ i ∈ I, surplus X Y e i :=
  sum_congr rfl fun i j => congrArg (· - mismatch X Y i) (h i j)

theorem Route.free (r : Route I X d Y) (h : a ∈ I) (l : d a ≤ 1) :
    surplus X Y d a = 0 := by simp [surplus,r.tight h l]

theorem window_all (t : q+1 = n) : window n 0 q = univ := by
  ext i
  simp only [mem_univ,in_window,iff_true]
  omega

theorem sum_glue {f : Tally n} (l : p ≤ q)
    (z : ∀ i, i.val = p → f i = 0) :
    (∑ i ∈ window n 0 q, f i) = (∑ i ∈ window n 0 p, f i) + ∑ i ∈ window n p q, f i := by
  have t := sum_union_inter (s₁ := window n 0 p) (s₂ := window n p q) (f := f)
  rw [window_join (Nat.zero_le _) l] at t
  have e : ∑ i ∈ window n 0 p ∩ window n p q, f i = 0 := by
    apply sum_eq_zero
    intro i j
    simp only [mem_inter,in_window] at j
    exact z _ (by omega)
  rwa [e,add_zero] at t

def prefixCost (e : Fin m → ℕ) (j : ℕ) := ∑ i ∈ univ.filter (fun i : Fin m => i.val < j), e i

theorem prefixCost_next (e : Fin m → ℕ) (i : Fin m) :
    prefixCost e (i.val+1) = prefixCost e i.val + e i := by
  have t : univ.filter (fun j : Fin m => j.val < i.val+1) =
      insert i (univ.filter (fun j => j.val < i.val)) := by
    ext j
    simp only [mem_insert,mem_filter,mem_univ,Fin.ext_iff,true_and]
    omega
  unfold prefixCost
  rw [t,sum_insert (by simp),add_comm]

theorem prefixCost_all (e : Fin m → ℕ) : prefixCost e m = ∑ i, e i := by
  simp [prefixCost]

theorem total_pieces {f : Tally n} {a : Fin (m+1) → Fin n} (t : StrictMono a)
    (first : ∀ i, i.val = 0 → (a i).val = 0)
    (last : ∀ i, i.val = m → (a i).val+1 = n)
    (z : ∀ i, f (a i) = 0) :
    (∑ i : Fin m, ∑ j ∈ window n (a i.castSucc).val (a i.succ).val, f j) = ∑ j, f j := by
  let e (i : Fin m) := ∑ j ∈ window n (a i.castSucc).val (a i.succ).val, f j
  have aux (j : ℕ) (h : j ≤ m) :
      prefixCost e j = ∑ i ∈ window n 0 (a ⟨j,by omega⟩).val, f i := by
    induction j with
    | zero =>
      have q := first ⟨0,by omega⟩ rfl
      have w : prefixCost e 0 = 0 := by simp [prefixCost]
      rw [w]
      symm
      apply sum_eq_zero
      intro i l
      rw [in_window] at l
      exact (congrArg f (show i = a ⟨0,by omega⟩ from Fin.ext (by omega))).trans (z _)
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      have l := t (Fin.castSucc_lt_succ (i := i))
      have v : ∀ x : Fin n, x.val = (a i.castSucc).val → f x = 0 :=
        fun x eq => (congrArg f (Fin.ext eq)).trans (z _)
      rw [prefixCost_next e i,ih (by omega)]
      exact (sum_glue (Fin.le_def.mp l.le) v).symm
  have h := aux m le_rfl
  rwa [prefixCost_all,window_all (last _ rfl)] at h

end RankedDistance
