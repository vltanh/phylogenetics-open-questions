module
public import TransferRatio.Place
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s : Tree}

theorem merge_step (ht : t.onTaxa n) (hu : u.onTaxa n)
    (h : IsAF (t.mark n) (u.mark n) p)
    (i : b ∈ p) (m : b ∈ t.clusters) (d : b ≠ t.labels) :
    ∃ (s : Tree) (q : Forest) (k : ℕ), s.onTaxa n ∧ Steps n t s k ∧ k ≤ 1 ∧ q.card < p.card ∧
      IsAF (s.mark n) (u.mark n) q := by
  have f : n ∉ b := fun l => ht.fresh (below m l)
  obtain ⟨c,j,ne,l,sep⟩ := choose_neighbor hu h.symm i f
  obtain ⟨s,pl⟩ := place ht hu h i m d j ne l
  obtain ⟨w,r⟩ := pl.made
  obtain ⟨k,st,le⟩ := r.go ht m d
  let y := (p.erase b).erase c
  let q := insert (b ∪ c) y
  have rest (a) (z : a ∈ y) : a ∈ p ∧ b ≠ a ∧ c ≠ a := by
    obtain ⟨o,z1⟩ := mem_erase.mp z
    obtain ⟨p1,r1⟩ := mem_erase.mp z1
    exact ⟨r1,p1.symm,o.symm⟩
  have o (a) (z : a ∈ y) : Disjoint (b ∪ c) a := by
    obtain ⟨e,u1,u2⟩ := rest a z
    exact disjoint_union_left.mpr ⟨(h.2.2.2 _ i _ e u1).1,(h.2.2.2 _ j _ e u2).1⟩
  have a1 := (h.ok i).mono (show b ⊆ b ∪ c from subset_union_left)
  have g : b ∪ c ∉ y := by
    intro a
    obtain ⟨x,n⟩ := a1
    exact disjoint_left.mp (o _ a) n n
  have j1 := mem_erase.mpr ⟨Ne.symm ne,j⟩
  refine ⟨s,q,k,r.tax,st,le,?_,?_⟩
  · have u1 := card_erase_add_one i
    have u2 := card_erase_add_one j1
    have u3 : q.card = y.card + 1 := card_insert_of_notMem g
    unfold y at u3
    omega
  have e := elabels r.tax hu
  refine ⟨e,?_,?_⟩
  · have x : insert b (insert c y) = p := by unfold y;rw [insert_erase j1,insert_erase i]
    have u1 := h.symm.2.1
    rw [← x,biUnion_insert,biUnion_insert,id_eq,id_eq,← union_assoc] at u1
    unfold q
    rw [biUnion_insert,id_eq,u1,e]
  change Good _ _ (insert _ y)
  rw [good_insert g]
  refine ⟨⟨?_,?_⟩,⟨a1,pl.agree⟩,?_⟩
  · intro a x
    obtain ⟨l,a2,_⟩ := rest a x
    exact ⟨h.ok l,r.keep ht h i l a2⟩
  · intro a x v y1 u1
    obtain ⟨l,a2,_⟩ := rest a x
    obtain ⟨o,v2,_⟩ := rest v y1
    obtain ⟨a3,_,z⟩ := h.2.2.2 _ l _ o u1
    exact ⟨a3,r.save ht h i l a2 o v2 u1,z⟩
  intro a x
  obtain ⟨u1,u2,u3⟩ := rest a x
  exact ⟨o _ x,pl.sep _ u1 u2 u3,sep _ u1 u2 u3⟩

theorem Steps.last (h : Steps n t u x) : u.onTaxa n := by
  cases h with
  | zero _ a _ => exact a
  | succ _ m => exact m.2.1

theorem Steps.comp (l : Steps n t s x) (r : Steps n s u y) : Steps n t u (x+y) := by
  induction r with
  | @zero v h g e =>
    change Steps n t v x
    cases l with
    | zero a _ k => exact .zero a g (k.trans e)
    | @succ q u k z w =>
      obtain ⟨i,j,m,b,a,c,o,l,r⟩ := w
      have eq := h.2.trans g.2.symm
      exact .succ z ⟨i,g,fun p => m (p.trans e.symm),b,a,e ▸ c,o,
        by unfold Tree.restriction at l ⊢;rwa [← e],
        by unfold Tree.restriction at r ⊢;rwa [← e,← eq]⟩
  | succ _ m ih => exact .succ ih m

theorem forest_path (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : IsAF (t.mark n) (u.mark n) p) :
    ∃ k, Steps n t u k ∧ k ≤ p.card - 1 := by
  induction p using WellFounded.induction (measure (fun v : Forest => v.card)).wf generalizing t with
  | h p ih =>
    rcases pendant_or_equal ht hu h with e|⟨b,i,m,d⟩
    · exact ⟨0,.zero ht hu e,Nat.zero_le _⟩
    obtain ⟨s,q,x,j,k,l,o,e⟩ := merge_step ht hu h i m d
    obtain ⟨y,v,r⟩ := ih q o s j e
    have z := card_pos.mpr e.ne
    exact ⟨_,k.comp v,by omega⟩

theorem marked_distance (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum (t.mark n) (u.mark n) := by
  obtain ⟨p,h,k⟩ := least (elabels ht hu)
  obtain ⟨x,i,y⟩ := forest_path n t u ht hu p h
  have g : distance n t u ≤ x := Nat.sInf_le (s := {k : ℕ | Steps n t u k}) i
  have r : Steps n t u (distance n t u) :=
    Nat.sInf_mem (s := {k : ℕ | Steps n t u k}) ⟨_,i⟩
  exact le_antisymm ((g.trans y).trans k.ge) (from_steps r)

end TransferRatio
