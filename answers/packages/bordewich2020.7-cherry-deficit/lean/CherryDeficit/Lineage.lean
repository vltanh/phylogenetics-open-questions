module
public import CherryDeficit.Restore
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

theorem Iso.self (t : Tree) : Iso t t := by
  induction t with
  | leaf => exact .leaf _
  | fork _ _ ih ij => exact .fork ih ij

theorem Iso.symm {t u : Tree} (h : Iso t u) : Iso u t := by
  induction h with
  | leaf => exact .leaf _
  | fork _ _ ih ij => exact .fork ih ij
  | swap _ _ ih ij => exact .swap ij ih

theorem Iso.trans {t u v : Tree} (h : Iso t u) (g : Iso u v) : Iso t v := by
  induction h generalizing v with
  | leaf => exact g
  | fork _ _ ih ij =>
    cases g with
    | fork a b => exact .fork (ih a) (ij b)
    | swap a b => exact .swap (ih a) (ij b)
  | swap _ _ ih ij =>
    cases g with
    | fork a b => exact .swap (ih b) (ij a)
    | swap a b => exact .fork (ih b) (ij a)

def Fits (D : Diagram) (t : Tree) (x : ℕ) (s : List ℕ) :=
  anchor D.order t = x ∧ row D.order t x <+ s ∧
    ∀ v, v ≠ x → row D.order t v <+ D.slots v

variable {D : Diagram} {X : Finset ℕ} {x y : ℕ} {a b t : Tree} {s z : List ℕ}

theorem Fits.inc (h : Fits D t x s) (p : s <+ z) : Fits D t x z :=
  ⟨h.1,h.2.1.trans p,h.2.2⟩

theorem Fits.leaf (D : Diagram) (x) (s) : Fits D (leaf x) x s :=
  ⟨rfl,by simp,by simp⟩

theorem Fits.join (ha : Fits D a x s) (hb : Fits D b y (D.slots y))
    (lt : D.order.idxOf x < D.order.idxOf y) (nd : (labels (fork a b)).Nodup) :
    Fits D (fork a b) x (y::s) ∧ Fits D (fork b a) x (y::s) := by
  have dis := (nodup_append.mp nd).2.2
  have notb : row D.order b x = [] := by
    apply row_absent
    rw [←ha.1]
    exact fun h => dis _ (anchor_mem ..) _ h rfl
  have l : D.order.idxOf (anchor D.order a) < D.order.idxOf (anchor D.order b) := by
    rwa [ha.1,hb.1]
  have other (v) (ne : v ≠ x) :
      row D.order a v ++ row D.order b v <+ D.slots v ∧
      row D.order b v ++ row D.order a v <+ D.slots v := by
    by_cases g : v ∈ labels b
    · have empty : row D.order a v = [] := row_absent (fun h => dis _ h _ g rfl) _
      have sub : row D.order b v <+ D.slots v := by
        by_cases e : v = y
        · subst v;exact hb.2.1
        exact hb.2.2 v e
      simpa [empty] using sub
    simpa [row_absent g D.order] using ha.2.2 v ne
  constructor
  · refine ⟨(anchor_lt l).trans ha.1,?_,?_⟩
    · simpa [row_lt l,ha.1,hb.1,notb] using ha.2.1.cons_cons y
    intro v ne
    simpa [row_lt l,ha.1,Ne.symm ne] using (other v ne).1
  refine ⟨by simp [anchor,ha.1,hb.1,lt.not_ge],?_,?_⟩
  · simpa [row_fork,arc,ha.1,hb.1,lt.not_gt,notb] using ha.2.1.cons_cons y
  intro v ne
  simpa [row_fork,arc,ha.1,hb.1,lt.not_gt,Ne.symm ne] using (other v ne).2

theorem path_fits (h : Valid X D) (f : ℕ → Edge) (k) (hx : x ∈ X) (nt : (labels t).Nodup)
    (iso : Iso (treeOf D f k x) t) : Fits D t x (D.slots x) := by
  induction k generalizing x t with
  | zero => rw [treeOf] at iso;cases iso;exact .leaf ..
  | succ k ih =>
    rw [unfold_tree] at iso
    have step (l) (cond : ∀ y ∈ l, y ∈ X ∧ D.order.idxOf x < D.order.idxOf y)
        (t : Tree) (nd : (labels t).Nodup) (it : Iso (stringTree (treeOf D f k) x l) t) :
        Fits D t x l := by
      induction l generalizing t with
      | nil => unfold stringTree at it; simp only [foldr_nil] at it; cases it; exact .leaf ..
      | cons y l rec =>
        have g := cond _ (mem_cons_self ..)
        have tail := fun u h => cond u (mem_cons_of_mem y h)
        change Iso (fork (stringTree (treeOf D f k) x l) (treeOf D f k y)) t at it
        cases it with
        | fork m n =>
          obtain ⟨u,v,_⟩ := nodup_append.mp nd
          exact ((rec tail _ u m).join (ih g.1 v n) g.2 nd).1
        | swap m n =>
          obtain ⟨v,u,_⟩ := nodup_append.mp nd
          exact ((rec tail _ u m).join (ih g.1 v n) g.2 ((perm_append_comm).nodup_iff.mp nd)).2
    have sub : retained D f x <+ D.slots x := by
      simpa [retained] using Sublist.map Prod.fst
        (filter_sublist (l:=(D.slots x).zipIdx) (p:=live f x))
    exact (step _ (fun y m => h.2.2.1 x hx _ (sub.subset m)) t nt iso).inc sub

theorem lineage_iff {X : Finset ℕ} {D : Diagram} {t : Tree}
    (_hn : 2 ≤ X.card) (hD : Valid X D) (ht : On X t) :
    DiagramDisplays D t ↔ Matches D t := by
  refine ⟨?_,to_display hD ht⟩
  rintro ⟨u,e,f,_,iso⟩
  have hu : u ∈ X := (valid_mem hD).mp (mem_of_mem_head? e)
  have g := path_fits hD f _ hu ht.1 iso
  intro v _
  by_cases z : v = u
  · subst v;exact g.2.1
  exact g.2.2 _ z

end CherryDeficit
