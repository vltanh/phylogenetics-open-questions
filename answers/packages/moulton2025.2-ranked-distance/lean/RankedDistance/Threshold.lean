module
public import RankedDistance.Stitch
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem excess_certificate {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (s : ℕ) :
    dist valid X Y ≤ hamming X Y + s ↔ tiled X Y s := by
  refine ⟨slice_path hn hx hy,?_⟩
  rintro ⟨m,_,a,t,b,c,e,u,w⟩
  have aux (j : ℕ) (h : j ≤ m) :
      paid 0 (a ⟨j,by omega⟩).val X Y (prefixCost e j) := by
    induction j with
    | zero =>
      rw [b _ rfl,show prefixCost e 0 = 0 by simp [prefixCost]]
      exact paid.initial hx hy
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      have z := (w i).2.pay (a i.succ).isLt
      have k := Fin.le_def.mp (t (Fin.castSucc_lt_succ (i := i))).le
      rw [prefixCost_next e i]
      exact (ih (by omega)).join z (a i.castSucc).isLt k
  have h := aux m le_rfl
  rw [prefixCost_all] at h
  exact (h.bound (c _ rfl) hx hy).trans (Nat.add_le_add_left u _)

end RankedDistance
