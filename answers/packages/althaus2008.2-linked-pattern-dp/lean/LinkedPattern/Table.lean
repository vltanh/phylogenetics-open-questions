module

public import LinkedPattern.Method
public import LinkedPattern.Tags

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {I Y A : Type*} [DecidableEq A] {F : Probe I Y A} {C : List I}
  {mark : Y → TagSummary} {t u v a b d e : Tree Y}


theorem SameKey.refl (t : Tree Y) : SameKey F C mark t t :=
  ⟨.refl _,rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem SameKey.trans (h : SameKey F C mark t u) (k : SameKey F C mark u v) :
    SameKey F C mark t v := by
  refine ⟨h.1.trans k.1,h.2.1.trans k.2.1,fun i m z => ?_⟩
  obtain ⟨p,r⟩ := h.2.2 i m z
  obtain ⟨q,s⟩ := k.2.2 i m z
  exact ⟨p.trans q,by omega⟩

theorem Preferred.trans (h : Preferred F C mark t u) (k : Preferred F C mark u v) :
    Preferred F C mark t v := ⟨h.1.trans k.1,h.2.trans k.2⟩

def increment (f : Y → Finset A) (a b : Tree Y) : ℕ :=
  if ((fitch f a).1 ∩ (fitch f b).1).Nonempty then 0 else 1

theorem combine_score (f : Y → Finset A) (a b : Tree Y) :
    (fitch f (.fork a b)).2 =
      (fitch f a).2 + (fitch f b).2 + increment f a b := by
  unfold increment
  rw [fitch_fork,combine]
  split <;> rfl

theorem join_info (f : Y → Finset A) (x : (fitch f a).1 = (fitch f d).1)
    (y : (fitch f b).1 = (fitch f e).1) :
    (fitch f (.fork a b)).1 = (fitch f (.fork d e)).1 ∧
      increment f a b = increment f d e := by
  simp only [fitch_fork,combine,increment,x,y]
  split <;> exact ⟨rfl,trivial⟩

theorem SameKey.join (x : SameKey F C mark a d) (y : SameKey F C mark b e) :
    SameKey F C mark (.fork a b) (.fork d e) := by
  refine ⟨x.1.append y.1,by rw [flags,flags,x.2.1,y.2.1],fun i m k => ?_⟩
  have inc (z : Option Bool) := join_info _ (x.2.2 i m z).1 (y.2.2 i m z).1
  refine ⟨(inc k).1,?_⟩
  simp only [combine_score,(inc k).2,(inc none).2]
  have := (x.2.2 i m k).2
  have := (y.2.2 i m k).2
  omega

theorem total_join (F : Probe I Y A) (C : List I) (a b : Tree Y) :
    mass F C (.fork a b) = mass F C a + mass F C b +
      (C.map fun i => increment (F i none) a b).sum := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    simp only [mass,List.map_cons,List.sum_cons,combine_score] at *
    omega

theorem Preferred.join (x : Preferred F C mark a d) (y : Preferred F C mark b e) :
    Preferred F C mark (.fork a b) (.fork d e) := by
  refine ⟨x.1.join y.1,?_⟩
  rw [total_join,total_join]
  have eq : (C.map fun i => increment (F i none) a b) =
      (C.map fun i => increment (F i none) d e) :=
    List.map_inj_left.mpr (fun i m => (join_info _ (x.1.2.2 i m none).1 (y.1.2.2 i m none).1).2)
  rw [eq]
  exact Nat.add_le_add_right (Nat.add_le_add x.2 y.2) _

theorem minimum_key (F : Probe I Y A) (C : List I) (mark : Y → TagSummary) (t : Tree Y) :
    ∃ u, Preferred F C mark u t ∧ ∀ v, SameKey F C mark v t → mass F C u ≤ mass F C v := by
  let vals : Set ℕ := {n | ∃ u, SameKey F C mark u t ∧ n = mass F C u}
  have m : mass F C t ∈ vals := ⟨t,.refl _,rfl⟩
  obtain ⟨u,h,e⟩ := Nat.sInf_mem (show vals.Nonempty from ⟨_,m⟩)
  refine ⟨u,⟨h,e ▸ Nat.sInf_le m⟩,fun v k => ?_⟩
  rw [←e]
  exact Nat.sInf_le ⟨v,k,rfl⟩

theorem selected_rep (F : Probe I Y A) (C : List I) (mark : Y → TagSummary) (t : Tree Y) :
    ∃ s, Selected F C mark s ∧ Preferred F C mark s t := by
  obtain ⟨u,h,k⟩ := minimum_key F C mark t
  cases u with
  | tip x => exact ⟨_,by rw [Selected];trivial,h⟩
  | fork l r =>
    have len := h.1.1.length_eq
    have hl := tip_len l
    have hr := tip_len r
    obtain ⟨a,z,p⟩ := selected_rep F C mark l
    obtain ⟨b,w,q⟩ := selected_rep F C mark r
    have g := p.join q
    have s := g.trans h
    refine ⟨_,?_,s⟩
    rw [Selected]
    exact ⟨z,w,fun v x => g.2.trans (k v (x.trans s.1))⟩
termination_by (tips t).length
decreasing_by all_goals rw [←len,tips,List.length_append];omega

def paid (F : Probe I Y A) (C : List I) (p : List Bool) (t : Tree Y) :=
  (C.zipWith (fun i k => (fitch (F i (some k)) t).2) p).sum

theorem cross_paid (h : Matches F C t u) (p : List Bool) (len : p.length = C.length) :
    paid F C p t + mass F C u = paid F C p u + mass F C t := by
  induction C generalizing p with
  | nil => rfl
  | cons i C ih =>
    cases p with
    | nil => simp at len
    | cons k p =>
      have z := ih (fun j m => h j (List.mem_cons_of_mem _ m)) p (by simpa using len)
      have := (h i List.mem_cons_self (some k)).2
      simp only [paid,mass,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at *
      omega

theorem paid_le (h : Preferred F C mark t u) (p : List Bool) (len : p.length = C.length) :
    paid F C p t ≤ paid F C p u := by
  have := cross_paid h.1.2.2 p len
  have := h.2
  omega

end
end LinkedPattern
