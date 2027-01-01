module

public import EditRadius.PrivateBlock
public import EditRadius.Erase

@[expose] public noncomputable section

namespace EditRadius

open Finset

def lefts (v : List Duo) := v.map Prod.fst
def rights (v : List Duo) := v.map Prod.snd

def fixedSegments (W : Word) (r : ℕ) (v : List Duo) :=
  ∀ d ∈ v, tile W r d.1 = tile W r d.2

theorem coupled_sub {W : Word} {r : ℕ} {u v : List Duo} {z : List Event}
    (ok : coupled W r z v) (sub : u.Sublist v) : coupled W r z u := by
  exact ⟨fun d hd => ok.1 d (sub.subset hd), ok.2.sublist sub⟩

/-- **Proposition 6** (`prop:transfer`). Removing the groups whose segment indices differ pays for restoring their partners. -/
theorem reduce_segments {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (ok : coupled W r z v) (hs : legal W.length A 0 (lefts v))
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (opt : v.length = lev W (write 0 W (lefts v)))
    (size : v.length ≤ r) (d : lev (write 0 W (lefts v)) (write 0 W z) ≤ r) :
    ∃ w : List Duo, w.Sublist v ∧ fixedSegments W r w ∧
      lev (write 0 W (lefts w)) (write 0 W z) + v.length ≤
      lev (write 0 W (lefts v)) (write 0 W z) + w.length := by
  induction v using WellFounded.induction (measure (fun s : List Duo => s.length)).wf with
  | h v ih =>
    by_cases all : fixedSegments W r v
    · exact ⟨v,List.Sublist.refl _,all,le_rfl⟩
    unfold fixedSegments at all
    push Not at all
    obtain ⟨l,m,u,a,b,rfl,pos,ab,last,left,mid,right,away⟩ := private_block ok all
    have sub : (l++u).Sublist (l++m++u) :=
      (List.sublist_append_left l m).append_right _
    have ls : (lefts (l++u)).Sublist (lefts (l++m++u)) := sub.map _
    have hs' : legal W.length A 0 (lefts l ++ lefts m ++ lefts u) := by
      simpa [lefts] using hs
    have hop : (lefts l ++ lefts m ++ lefts u).length =
        lev W (write 0 W (lefts l ++ lefts m ++ lefts u)) := by simpa [lefts] using opt
    have save := erase_span hs' hz sz ab last
      (by simpa [lefts,idx,tile] using left)
      (by simpa [lefts,idx,tile] using mid)
      (by simpa [lefts,idx,tile] using right)
      away hop (by simpa [lefts] using size) (by simpa [lefts] using d)
    have lost : lev (write 0 W (lefts (l++u))) (write 0 W z) + m.length ≤
        lev (write 0 W (lefts (l++m++u))) (write 0 W z) := by simpa [lefts] using save
    have short : (lefts (l++m++u)).length = lev W (write 0 W (lefts (l++m++u))) := by
      simpa [lefts] using opt
    have best := sub_opt ls hs short
    have smaller : (l++u).length < (l++m++u).length := by simp [pos]
    obtain ⟨w,sw,good,price⟩ := ih _ smaller (coupled_sub ok sub) (legal_sublist ls hs)
      (by simpa [lefts] using best) (smaller.le.trans size) ((Nat.le_add_right _ _).trans (lost.trans d))
    refine ⟨w,sw.trans sub,good,?_⟩
    simp only [List.length_append] at *
    omega

end EditRadius
