module
public import LCSThreshold.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical

private theorem shorter {l x : List Bool} {i j k : ℕ}
    (sub : l.Sublist (x.take i)) (h : i ≤ j+k) :
    (l.take (l.length-k)).Sublist (x.take j) := by
  rw [← List.take_append_drop j (x.take i)] at sub
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp sub
  have bound := hb.length_le
  rw [List.length_drop,List.length_take] at bound
  have cut : (a ++ b).length - k ≤ a.length := by rw [List.length_append]; omega
  rw [List.take_append_of_le_length cut]
  rw [List.take_take] at ha
  have left : (x.take (min j i)).Sublist (x.take j) := by
    simpa only [List.take_take,min_eq_left (min_le_left j i)] using
      List.take_sublist (min j i) (x.take j)
  exact (List.take_sublist _ _).trans (ha.trans left)

theorem pref_sensitivity {n : ℕ} (i j : Fin (n+1)) (k : ℕ) (p : WordPair n)
    (l : i.val ≤ j.val+k) (r : j.val ≤ i.val+k) :
    pref i p ≤ pref j p + k := by
  obtain ⟨u,size,hx,hy⟩ := get_common ((List.ofFn p.1).take i.val)
    ((List.ofFn p.2).take (n-i.val))
  have h := below_common (shorter hx l)
    (shorter hy (show n-i.val ≤ n-j.val+k by omega))
  rw [List.length_take,min_eq_left (Nat.sub_le _ _),size] at h
  unfold pref
  exact_mod_cast Nat.sub_le_iff_le_add.mp h

end LCSThreshold
