module
public import LevelTwoWern.Clades
public import LevelTwoWern.Validity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation

private def branch (N : Network) (m : Bool) (h : History) (x y : ℕ) : Prop :=
  (m = false ∨ (x,y) ∈ N.genetic) ∧ Switch N h x y

private def family (N : Network) (m : Bool) : Set (Finset ℕ) :=
  {C | C.Nonempty ∧ ∃ h x y, branch N m h x y ∧ Descends N h y C}

private lemma family_spec (N : Network) (m : Bool) :
    family N m = if m then GainSets N else Clades N := by
  cases m <;> ext C <;> simp [family,branch,GainSets,Clades,and_assoc]

private lemma contact_ends {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : ∃ c ∈ N.contacts, IsContactArc c h x y) :
    x ∉ N.leaves ∧ y ∉ N.leaves ∧ x ∈ N.vertices ∧ y ∈ N.vertices := by
  obtain ⟨c,hc,⟨_,rfl⟩|⟨_,rfl⟩⟩ := e
  · have ct := v.2.2.2.1 (x,y) hc
    exact ⟨ct.1,ct.2.1,(vcon v hc).1,(vcon v hc).2.1⟩
  · have ct := v.2.2.2.1 (y,x) hc
    exact ⟨ct.2.1,ct.1,(vcon v hc).2.1,(vcon v hc).1⟩

private lemma switch_ends {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Switch N h x y) : x ∉ N.leaves ∧ y ∈ N.vertices ∧ x ∈ N.vertices := by
  rcases e with ⟨g,_⟩ | c
  · refine ⟨?_,(vgen v g).2.1,(vgen v g).1⟩
    intro hx
    have deg := v.2.2.2.2.2.2.2.2.1 x hx
    unfold Outdegree at deg
    have hm : (x,y) ∈ N.genetic.filter (fun e => e.1 = x) := mem_filter.mpr ⟨g,rfl⟩
    rw [card_eq_zero.mp deg] at hm
    exact notMem_empty _ hm
  · have ct := contact_ends v c
    exact ⟨ct.1,ct.2.2.2,ct.2.2.1⟩

private lemma no_transfer {N : Network} (v : Valid N) {y : ℕ}
    (hy : y ∈ N.leaves ∨ y ∉ N.vertices) (h : History) :
    ¬ ∃ c ∈ N.contacts, Receives c h y := by
  rintro ⟨⟨u,w⟩,hc,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact hy.elim (v.2.2.2.1 _ hc).2.1 (fun e => e (vcon v hc).2.1)
  · exact hy.elim (v.2.2.2.1 _ hc).1 (fun e => e (vcon v hc).1)

private def liftPort (z x : ℕ) : ℕ := if x = 0 then z else x

private def foldPort (l z x : ℕ) : ℕ := if x = l ∨ x = z then 0 else x

private lemma branch_graft {N : Network} (v : Valid N) (a : 0 ∈ N.leaves)
    {l z : ℕ} (hl : l ∉ N.vertices) (hz : z ∉ N.vertices)
    (m : Bool) (h : History) (x y : ℕ) :
    branch (graftOne N l z) m h x y ↔
      (∃ u w, branch N m h u w ∧ x = liftPort z u ∧ y = liftPort z w) ∨
      (x = z ∧ (y = 0 ∨ y = l)) := by
  have unchanged {u : ℕ} (nh : u ∉ N.leaves) : liftPort z u = u :=
    ite_eq_right (by rintro rfl; exact nh a)
  have gen {u w : ℕ} (g : (u,w) ∈ N.genetic) (n : ¬ ∃ c ∈ N.contacts, Receives c h w) :
      branch N m h u w := ⟨.inr g,.inl ⟨g,n⟩⟩
  have new {u w : ℕ} (g : (u,w) ∈ (graftOne N l z).genetic)
      (n : ¬ ∃ c ∈ N.contacts, Receives c h w) :
      branch (graftOne N l z) m h u w := ⟨.inr g,.inl ⟨g,n⟩⟩
  have n0 := no_transfer v (.inl a) h
  constructor
  · rintro ⟨hm,⟨g,n⟩|c⟩
    · rcases (graft_arc _ _ _ _ _).mp g with ⟨e,ny⟩ | ⟨e,rfl⟩ | p
      · have edge := gen e n
        exact .inl ⟨x,y,edge,(unchanged (switch_ends v edge.2).1).symm,
          (ite_eq_right ny).symm⟩
      · have edge := gen e n0
        exact .inl ⟨x,0,edge,(unchanged (switch_ends v edge.2).1).symm,rfl⟩
      · exact .inr p
    · obtain ⟨nx,ny,vx,vy⟩ := contact_ends v (h := h) (x := x) (y := y) c
      refine .inl ⟨x,y,⟨?_,.inr c⟩,(unchanged nx).symm,(unchanged ny).symm⟩
      rcases hm with m0|g
      · exact .inl m0
      · rcases (graft_arc _ _ _ _ _).mp g with ⟨e,_⟩ | ⟨_,rfl⟩ | ⟨rfl,_⟩
        · exact .inr e
        · exact (hz vy).elim
        · exact (hz vx).elim
  · rintro (⟨u,w,e,rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩)
    · rw [unchanged (switch_ends v e.2).1]
      rcases e with ⟨hm,⟨g,n⟩|c⟩
      · by_cases hw : w = 0
        · subst w
          exact new ((graft_arc _ _ _ _ _).mpr (.inr (.inl ⟨g,rfl⟩)))
            (no_transfer v (.inr hz) h)
        · rw [show liftPort z w = w from ite_eq_right hw]
          exact new ((graft_arc _ _ _ _ _).mpr (.inl ⟨g,hw⟩)) n
      · have nw := (contact_ends v c).2.1
        rw [unchanged nw]
        exact ⟨hm.imp_right fun g => (graft_arc _ _ _ _ _).mpr
          (.inl ⟨g,by rintro rfl; exact nw a⟩),.inr c⟩
    · exact new ((graft_arc _ _ _ _ _).mpr (.inr (.inr ⟨rfl,.inl rfl⟩))) n0
    · exact new ((graft_arc _ _ _ _ _).mpr (.inr (.inr ⟨rfl,.inr rfl⟩)))
        (no_transfer v (.inr hl) h)

private lemma graft_path {N : Network} (v : Valid N) (a : 0 ∈ N.leaves)
    {l z : ℕ} (hl : l ∉ N.vertices) (hz : z ∉ N.vertices)
    (h : History) (x y : ℕ) (hx : x ∈ N.vertices) (hy : y ∈ (graftOne N l z).leaves) :
    ReflTransGen (Switch (graftOne N l z) h) (liftPort z x) y ↔
    ReflTransGen (Switch N h) x (foldPort l z y) := by
  have old {u : ℕ} (hu : u ∈ N.vertices) : u ≠ l ∧ u ≠ z :=
    ⟨fun e => hl (e ▸ hu),fun e => hz (e ▸ hu)⟩
  have inverse {u : ℕ} (hu : u ∈ N.vertices) : foldPort l z (liftPort z u) = u := by
    by_cases h0 : u = 0
    · simp [h0,foldPort,liftPort]
    · simp [h0,foldPort,liftPort,(old hu).1,(old hu).2]
  have project {u w : ℕ} (p : ReflTransGen (Switch (graftOne N l z) h) u w) :
      ReflTransGen (Switch N h) (foldPort l z u) (foldPort l z w) := by
    induction p with
    | refl => exact .refl
    | @tail i j _ e ih =>
      refine ih.trans ?_
      rcases (branch_graft v a hl hz false h i j).mp ⟨.inl rfl,e⟩ with
        ⟨u,w,b,rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩
      · rw [inverse (switch_ends v b.2).2.2,inverse (switch_ends v b.2).2.1]
        exact .single b.2
      · simp [foldPort]
        exact .refl
      · simp [foldPort]
        exact .refl
  have liftPath {u w : ℕ} (p : ReflTransGen (Switch N h) u w) :
      ReflTransGen (Switch (graftOne N l z) h) (liftPort z u) (liftPort z w) := by
    induction p with
    | refl => exact .refl
    | @tail i j _ e ih =>
      exact ih.tail ((branch_graft v a hl hz false h _ _).mpr
        (.inl ⟨i,j,⟨.inl rfl,e⟩,rfl,rfl⟩)).2
  constructor
  · intro p
    simpa only [inverse hx] using project p
  · intro p
    refine (liftPath p).trans ?_
    by_cases tip : y = 0 ∨ y = l
    · have eq : foldPort l z y = 0 := by rcases tip with rfl|rfl <;> simp [foldPort]
      rw [eq]
      exact .single ((branch_graft v a hl hz false h z y).mpr (.inr ⟨rfl,tip⟩)).2
    · have ny := not_or.mp tip
      have vy := (mem_erase.mp (v.2.1 ((mem_insert.mp hy).resolve_left ny.2))).2
      simp [foldPort,liftPort,ny.1,ny.2,(old vy).2]
      exact .refl

private def expandLeaves (l : ℕ) (D : Finset ℕ) : Finset ℕ :=
  if 0 ∈ D then insert l D else D

private lemma graft_descends {N : Network} (v : Valid N) (a : 0 ∈ N.leaves)
    {l z : ℕ} (hl : l ∉ N.vertices) (hz : z ∉ N.vertices)
    {h : History} {x : ℕ} (hx : x ∈ N.vertices) {D : Finset ℕ} (hd : Descends N h x D) :
    Descends (graftOne N l z) h (liftPort z x) (expandLeaves l D) := by
  have old {u : ℕ} (hu : u ∈ N.leaves) : u ≠ l ∧ u ≠ z :=
    let hv := (mem_erase.mp (v.2.1 hu)).2
    ⟨fun e => hl (e ▸ hv),fun e => hz (e ▸ hv)⟩
  constructor
  · intro y hy
    change y ∈ insert l N.leaves
    unfold expandLeaves at hy
    split at hy
    · exact mem_insert.mpr ((mem_insert.mp hy).imp_right fun e => hd.1 e)
    · exact mem_insert_of_mem (hd.1 hy)
  · intro y hy
    rw [graft_path v a hl hz h x y hx hy]
    rcases mem_insert.mp hy with rfl|m
    · have hnl : y ∉ D := fun e => (old (hd.1 e)).1 rfl
      by_cases h0 : 0 ∈ D <;> simp [foldPort,expandLeaves,← hd.2 0 a,hnl,h0]
    · have eq : foldPort l z y = y := by simp [foldPort,(old m).1,(old m).2]
      rw [eq,← hd.2 y m]
      unfold expandLeaves
      split <;> simp [(old m).1]

private lemma descends_tip {N : Network} (v : Valid N) (h : History)
    {x : ℕ} (hx : x ∈ N.leaves) : Descends N h x {x} := by
  refine ⟨singleton_subset_iff.mpr hx,fun y _ => ?_⟩
  rw [mem_singleton]
  constructor
  · rintro rfl
    exact .refl
  · intro p
    rcases p.cases_head with e|⟨_,e,_⟩
    · exact e.symm
    · exact ((switch_ends v e).1 hx).elim

private lemma descends_eq {N : Network} {h : History} {x : ℕ} {C D : Finset ℕ}
    (hc : Descends N h x C) (hd : Descends N h x D) : C = D := by
  exact Subset.antisymm
    (fun i hi => (hd.2 i (hc.1 hi)).mpr ((hc.2 i (hc.1 hi)).mp hi))
    (fun i hi => (hc.2 i (hd.1 hi)).mpr ((hd.2 i (hd.1 hi)).mp hi))

private lemma descends_some (N : Network) (h : History) (x : ℕ) :
    ∃ D, Descends N h x D := by
  classical
  exact ⟨N.leaves.filter fun y => ReflTransGen (Switch N h) x y, filter_subset _ _,
    fun y hy => mem_filter.trans (and_iff_right hy)⟩

private def growFamily (l : ℕ) (F : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {C | C = {0} ∨ C = {l} ∨ ∃ D ∈ F, expandLeaves l D = C}

private lemma family_graft {N : Network} (v : Valid N) (a : 0 ∈ N.leaves)
    {l z : ℕ} (hl : l ∉ N.vertices) (hz : z ∉ N.vertices) (hne : l ≠ z) (m : Bool) :
    family (graftOne N l z) m = growFamily l (family N m) := by
  have vg := valid_step N v a l z hl hz hne
  have tip {x : ℕ} (hx : x = 0 ∨ x = l) : x ∈ (graftOne N l z).leaves := by
    rcases hx with rfl|rfl
    · exact mem_insert_of_mem a
    · exact mem_insert_self _ _
  have add {x : ℕ} (hx : x = 0 ∨ x = l) : {x} ∈ family (graftOne N l z) m := by
    let h : History := fun _ => .zero
    exact ⟨singleton_nonempty _,h,z,x,(branch_graft v a hl hz m h z x).mpr (.inr ⟨rfl,hx⟩),
      descends_tip vg h (tip hx)⟩
  ext C
  constructor
  · rintro ⟨ne,h,x,y,e,hc⟩
    rcases (branch_graft v a hl hz m h x y).mp e with ⟨u,w,b,rfl,rfl⟩|⟨_,hy⟩
    · obtain ⟨D,hd⟩ := descends_some N h w
      have eq := descends_eq (graft_descends v a hl hz (switch_ends v b.2).2.1 hd) hc
      have dn : D.Nonempty := by
        apply ne_empty_iff_nonempty.mp
        rintro rfl
        exact ne.ne_empty (by simpa [expandLeaves] using eq.symm)
      exact .inr (.inr ⟨D,⟨dn,h,u,w,b,hd⟩,eq⟩)
    · have eq := descends_eq hc (descends_tip vg h (tip hy))
      rcases hy with rfl|rfl
      · exact .inl eq
      · exact .inr (.inl eq)
  · rintro (rfl|rfl|⟨D,⟨dn,h,u,w,b,hd⟩,rfl⟩)
    · exact add (.inl rfl)
    · exact add (.inr rfl)
    · refine ⟨?_,h,liftPort z u,liftPort z w,(branch_graft v a hl hz m h _ _).mpr
        (.inl ⟨u,w,b,rfl,rfl⟩),graft_descends v a hl hz (switch_ends v b.2).2.1 hd⟩
      unfold expandLeaves
      split
      · exact insert_nonempty _ _
      · exact dn

private lemma graft_family_step (N : Network) (hn : N = firstNet ∨ N = secondNet)
    (k : ℕ) (m : Bool) :
    family (graft N (k+1)) m = growFamily (17 + 2*k) (family (graft N k) m) := by
  obtain ⟨v,vertices⟩ := graft_valid N hn k
  rw [graft]
  apply family_graft v (graft_zero N hn k)
  · rw [vertices,mem_range]
    omega
  · rw [vertices,mem_range]
    omega
  · omega

theorem graft_clades (k : ℕ) : Clades (graft firstNet k) = Clades (graft secondNet k) ∧
    GainSets (graft firstNet k) = GainSets (graft secondNet k) := by
  have eq (m : Bool) : family (graft firstNet k) m = family (graft secondNet k) m := by
    induction k with
    | zero =>
      rw [graft,graft,family_spec,family_spec,base_clades.1,base_clades.2]
    | succ k ih =>
      rw [graft_family_step firstNet (.inl rfl),graft_family_step secondNet (.inr rfl),ih]
  constructor
  · simpa [family_spec] using eq false
  · simpa [family_spec] using eq true

end LevelTwoWern
