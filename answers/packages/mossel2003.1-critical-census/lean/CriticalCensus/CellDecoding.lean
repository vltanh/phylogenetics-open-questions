module

public import CriticalCensus.Tiles

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem grid_separation {d b H : ℕ} {F : Family d} {L : Frame d}
    (hb : 2 ≤ b) (hp : independent F b H) (hg : gridded F H L)
    (π : Vec (d+1)) (n : ℕ) (hn : H ≤ n)
    (i j : Fin (d+1)) (x y : Level (d+1)) (hx : occurs F n i x) (hy : occurs F n j y)
    (z : Vec d) (hz : 0 < spread L b π n (counts x) z)
    (hz' : 0 < spread L b π n (counts y) z) : counts x = counts y := by
  have hcell (u : Level (d+1)) (hu : 0 < spread L b π n (counts u) z) :
      scale b n • z + offset b π n - realPoint (projected u) ∈ shape L := by
    rw [← restore_projection hb π n, add_sub_add_right_eq_sub, ← smul_sub]
    by_contra h
    change 0 < tile L (scale b n) (centered b π n u) z at hu
    rw [tile, Set.indicator_of_notMem h, mul_zero] at hu
    exact lt_irrefl _ hu
  have heq := unique_cell (hg n hn i x hx) (hg n hn j y hy) (hcell x hz) (hcell y hz')
  have hproj (a : Fin d) : counts x a.castSucc = counts y a.castSucc := by
    simpa [realPoint, projected] using congrFun heq a
  have hlength {l : Fin (d+1)} {u : Level (d+1)} (hu : occurs F n l u) : u.length = b^n := by
    by_contra h
    obtain ⟨hconst, _, hmono⟩ := (hp n hn).2.2 l
    have htest (t : Level (d+1)) (ht : t.length = b^n) : (if t = u then (1:ℝ) else 0) = 0 := by
      simp [show t ≠ u from fun e => h (e ▸ ht)]
    have hzero : F n [l] (fun t => if t = u then 1 else 0) = F n [l] (fun _ => 0) :=
      le_antisymm (hmono _ _ fun t ht => (htest t ht).le)
        (hmono _ _ fun t ht => (htest t ht).ge)
    exact (ne_of_gt hu) (hzero.trans (hconst 0))
  have hsum {l : Fin (d+1)} {u : Level (d+1)} (hu : occurs F n l u) :
      ∑ a, counts u a = b^n := by
    simpa [counts, hlength hu] using (Multiset.sum_count_eq_card (s := Finset.univ)
      (m := (u : Multiset (Fin (d+1)))) (fun a _ => Finset.mem_univ a))
  funext a
  refine Fin.lastCases ?_ hproj a
  have hs := (hsum hx).trans (hsum hy).symm
  simp only [Fin.sum_univ_castSucc, hproj] at hs
  exact Nat.add_left_cancel hs

end CriticalCensus
