module
public import RankedDistance.Anchors
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem slice_path (hn : 2 ≤ n) (v : valid X) (w : valid Y)
    {s : ℕ} (h : dist valid X Y ≤ hamming X Y + s) : tiled X Y s := by
  obtain ⟨d,r,t,u⟩ := (shortest v w).route
  obtain ⟨m,l,a,g,b,c,z,j⟩ := regular_anchors hn t
  have cost : (∑ i, surplus X Y d i) ≤ s := by rw [r.cost] at u;omega
  have free (i) := r.free (mem_univ _) (z i)
  refine ⟨m,l,a,g,b,c,fun i => ∑ x ∈ window n (a i.castSucc).val (a i.succ).val,
    surplus X Y d x,le_trans (total_pieces g b c free).le cost,?_⟩
  intro i
  dsimp only
  refine ⟨gap_bound g j cost i,?_⟩
  let p := a i.castSucc
  let q := a i.succ
  obtain ⟨e,v',eq⟩ := r.cut (subset_univ (window n p.val q.val))
  have rel : p.val ≤ q.val := Fin.le_def.mp (g Fin.castSucc_lt_succ).le
  have y : regular p.val q.val e := by
    intro x f
    rcases f with f|f
    · have u : x = p := Fin.ext f
      subst x
      rw [eq _ (in_window.mpr ⟨le_rfl,rel⟩)]
      exact z _
    have u : x = q := Fin.ext f
    subst x
    rw [eq _ (in_window.mpr ⟨rel,le_rfl⟩)]
    exact z _
  have tile := v'.tile q.isLt y
  rw [v'.total,surplus_eq X Y eq,← tile_sum X Y p.val q.isLt] at tile
  exact tile

end RankedDistance
