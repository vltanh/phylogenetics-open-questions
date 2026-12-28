module
public import ScaffoldData

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X]

def bin (c : X→Color) (i : Color) : Option (Tree X) :=
  comb ((univ : Finset X).toList.filter (fun x=>c x=i))

@[simp] theorem in_bin (c : X→Color) (i : Color) (x : X) :
    x∈leavesO (bin c i) ↔ c x=i := by simp [bin]

theorem proper_bin (c : X→Color) (i : Color) : properO (bin c i) :=
  proper_comb _ ((Finset.nodup_toList _).filter _)

def scaffold (b : Color→Option (Tree X)) (v w : Color) : Option (Tree X) :=
  join (join (b 0) (b v)) (join (b 1) (b w))

def column (c : X→Color) := scaffold (bin c) 2 3
def diagonal (c : X→Color) := scaffold (bin c) 3 2

private theorem four_cases (i : Color) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by fin_cases i <;> simp

private theorem scaffold_full (c : X→Color) (v w:Color) (vw:v=2 ∧ w=3 ∨ v=3 ∧ w=2) :
    leavesO (scaffold (bin c) v w)=univ := by
  ext x
  rcases vw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [scaffold,leaves_join,mem_union,in_bin,mem_univ,iff_true] <;>
    have := four_cases (c x) <;> tauto

private theorem scaffold_proper (c : X→Color) (v w : Color) (vw:v=2 ∧ w=3 ∨ v=3 ∧ w=2) :
    properO (scaffold (bin c) v w) := by
  have dj (x y : Color) (ne : x≠y) : Disjoint (leavesO (bin c x)) (leavesO (bin c y)) := by
    rw [Finset.disjoint_left]; simp only [in_bin]; intro i hi hj; exact ne (hi.symm.trans hj)
  have joint (a b d e: Color) (ab:a≠b) (de:d≠e) (ad:a≠d) (ae:a≠e) (bd:b≠d) (be:b≠e) :
      properO (join (join (bin c a) (bin c b)) (join (bin c d) (bin c e))) := by
    apply proper_join _ _ (proper_join _ _ (proper_bin _ _) (proper_bin _ _) (dj _ _ ab))
      (proper_join _ _ (proper_bin _ _) (proper_bin _ _) (dj _ _ de))
    simp only [leaves_join,Finset.disjoint_union_left,Finset.disjoint_union_right]
    exact ⟨⟨dj _ _ ad,dj _ _ bd⟩,⟨dj _ _ ae,dj _ _ be⟩⟩
  rcases vw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply joint <;> decide

theorem column_full (c : X→Color) : leavesO (column c)=univ := scaffold_full c _ _ (Or.inl ⟨rfl,rfl⟩)
theorem diagonal_full (c : X→Color) : leavesO (diagonal c)=univ := scaffold_full c _ _ (Or.inr ⟨rfl,rfl⟩)
theorem column_proper (c : X→Color) : properO (column c) := scaffold_proper c _ _ (Or.inl ⟨rfl,rfl⟩)
theorem diagonal_proper (c : X→Color) : properO (diagonal c) := scaffold_proper c _ _ (Or.inr ⟨rfl,rfl⟩)

omit [Fintype X] in
private theorem contains_pair (q : Vote X) (t : Tree X) (hs : shows q t) :
    (q 0∈leaves t ∧ q 1∈leaves t) ∨ (q 2∈leaves t ∧ q 3∈leaves t) := by
  induction t with
  | leaf x => exact hs.elim (fun h=>Or.inl ⟨h.1,h.2.1⟩) (fun h=>Or.inr ⟨h.1,h.2.1⟩)
  | fork l r il ir =>
    rcases hs with h|h|h
    · exact h.elim (fun z=>Or.inl ⟨z.1,z.2.1⟩) (fun z=>Or.inr ⟨z.1,z.2.1⟩)
    · simpa only [leaves,mem_union] using (il h).imp (fun z=>⟨Or.inl z.1,Or.inl z.2⟩) (fun z=>⟨Or.inl z.1,Or.inl z.2⟩)
    · simpa only [leaves,mem_union] using (ir h).imp (fun z=>⟨Or.inr z.1,Or.inr z.2⟩) (fun z=>⟨Or.inr z.1,Or.inr z.2⟩)

private theorem bin_pair (c : X→Color) (q : Vote X) (i : Color) (h : showsO q (bin c i)) :
    c (q 0)=c (q 1) ∨ c (q 2)=c (q 3) := by
  have hb : (q 0∈leavesO (bin c i) ∧ q 1∈leavesO (bin c i)) ∨
       (q 2∈leavesO (bin c i) ∧ q 3∈leavesO (bin c i)) := by
    cases e : bin c i with
    | none => simp [e,showsO] at h
    | some t => exact contains_pair q t (by simpa [e,showsO] using h)
  simp only [in_bin] at hb
  exact hb.imp (fun z=>z.1.trans z.2.symm) (fun z=>z.1.trans z.2.symm)

def matchCut (p : Color→Bool) (c : Four Color) : Bool :=
  (p c.1 && p c.2.1 && !p c.2.2.1 && !p c.2.2.2) ||
  (p c.2.2.1 && p c.2.2.2 && !p c.1 && !p c.2.1)

def groupCut (v w : Color) (c : Four Color) : Bool :=
  matchCut (fun x=>x=0 || x=v) c || matchCut (fun x=>x=1 || x=w) c

private theorem scaffold_show (c : X→Color) (q : Vote X) (v w : Color)
    (vw : v=2 ∧ w=3 ∨ v=3 ∧ w=2) :
    showsO q (scaffold (bin c) v w) ↔ (∃ i, showsO q (bin c i)) ∨ groupCut v w (tup4 (c ∘ q)) := by
  have allCut : ¬cut (leavesO (scaffold (bin c) v w)) q := by rw [scaffold_full c v w vw]; simp [cut]
  have bins : ((showsO q (bin c 0) ∨ showsO q (bin c v)) ∨ showsO q (bin c 1) ∨ showsO q (bin c w)) ↔ ∃i,showsO q (bin c i) := by
    constructor
    · rintro ((h|h)|h|h) <;> exact ⟨_,h⟩
    · rintro ⟨i,hi⟩
      rcases vw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> tauto
  have pool (i j : Color) :
      cut (leavesO (bin c i) ∪ leavesO (bin c j)) q ↔
        matchCut (fun x=> x=i || x=j) (tup4 (c ∘ q)) := by
    dsimp only [matchCut,tup4,Function.comp_apply]
    simp [cut,and_assoc]
  rw [←bins]
  change showsO q (join _ _) ↔ _
  have noTop : ¬cut (leavesO (join (bin c 0) (bin c v)) ∪ leavesO (join (bin c 1) (bin c w))) q := by simpa only [scaffold,leaves_join] using allCut
  rw [shows_join,or_iff_left noTop]
  simp only [shows_join,pool,groupCut,Bool.or_eq_true]
  tauto

/-- The sole information used about a successful display inside a bin is
that its two leaves have the same colour. A monochromatic cutting pair
always gives a successful display at that bin's root. -/
private theorem finite_scaffold : ∀ (c : Four Color) (b : Bool),
    (b=true → c.1=c.2.1 ∨ c.2.2.1=c.2.2.2) →
    (∀i, matchCut (fun x=>x=i) c=true → b=true) →
    ((if b || groupCut 2 3 c then 1 else 0 : ℤ) -
     (if b || groupCut 3 2 c then 1 else 0 : ℤ))=contrast c := by decide +kernel

theorem scaffold_difference (c : X→Color) (q : Vote X) :
    ((if showsO q (column c) then 1 else 0 : ℤ) -
      (if showsO q (diagonal c) then 1 else 0 : ℤ))=contrast (tup4 (c ∘ q)) := by
  classical
  let has := ∃i,showsO q (bin c i)
  have e := finite_scaffold (tup4 (c ∘ q)) (decide has)
    (fun h=>by obtain ⟨i,z⟩ := of_decide_eq_true h; exact bin_pair c q i z)
    (fun i h=>by
      apply decide_eq_true
      refine ⟨i,root_shows q _ ?_⟩
      dsimp only [matchCut,tup4,Function.comp_apply] at h
      simpa [cut,and_assoc] using h)
  simpa only [column,diagonal,scaffold_show c q 2 3 (Or.inl ⟨rfl,rfl⟩),
    scaffold_show c q 3 2 (Or.inr ⟨rfl,rfl⟩),Bool.or_eq_true,decide_eq_true_eq,has] using e

end CompleteQuartets
