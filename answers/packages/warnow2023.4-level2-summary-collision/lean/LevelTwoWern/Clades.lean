module
public import LevelTwoWern.Defs
public import LevelTwoWern.Switches
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation

namespace CladeTable

local instance (c : Arc) (h : History) (x : ℕ) : Decidable (Receives c h x) := by
  unfold Receives
  infer_instance

def liveArcs (N : Network) (h : History) : Finset Arc :=
  (N.genetic.filter fun e => ¬ ∃ c ∈ N.contacts, Receives c h e.2) ∪
    N.contacts.biUnion fun c =>
      match h c with
      | .zero => ∅
      | .forward => {c}
      | .backward => {(c.2,c.1)}

lemma mem_liveArcs (N : Network) (h : History) (a b : ℕ) :
    (a,b) ∈ liveArcs N h ↔ Switch N h a b := by
  simp only [liveArcs,mem_union,mem_filter,mem_biUnion,Switch]
  refine or_congr_right (exists_congr fun c => and_congr_right fun _ => ?_)
  rcases c with ⟨u,v⟩
  cases e : h (u,v) <;> simp [IsContactArc,e,and_comm]

private def CheckRow (N : Network) (h : History) (D : ℕ → Finset ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ e ∈ liveArcs N h, e.2 ∈ N.vertices ∧ r e.2 < r e.1) ∧
  ∀ x ∈ N.vertices, D x = ({x} ∩ N.leaves) ∪
    ((liveArcs N h).filter fun e => e.1 = x).biUnion (fun e => D e.2)

private lemma checked_descends {N : Network} {h : History} {D : ℕ → Finset ℕ} {r : ℕ → ℕ}
    (check : CheckRow N h D r) (v : ℕ) (hv : v ∈ N.vertices) :
    Descends N h v (D v) := by
  have step (x : ℕ) (hx : x ∈ N.vertices) (y : ℕ) : y ∈ D x ↔
      (y = x ∧ y ∈ N.leaves) ∨ ∃ z, Switch N h x z ∧ y ∈ D z := by
    rw [check.2 x hx]
    simp only [mem_union,mem_inter,mem_singleton,mem_biUnion,mem_filter,Prod.exists,
      mem_liveArcs]
    constructor
    · rintro (hxy | ⟨u,z,⟨e,rfl⟩,hz⟩)
      · exact .inl hxy
      · exact .inr ⟨z,e,hz⟩
    · rintro (hxy | ⟨z,e,hz⟩)
      · exact .inl hxy
      · exact .inr ⟨x,z,⟨e,rfl⟩,hz⟩
  have go (k : ℕ) (x : ℕ) (hx : x ∈ N.vertices) (hk : r x < k) (y : ℕ) :
      y ∈ D x ↔ y ∈ N.leaves ∧ ReflTransGen (Switch N h) x y := by
    induction k generalizing x with
    | zero => omega
    | succ k ih =>
      have sub (z : ℕ) (e : Switch N h x z) :
          y ∈ D z ↔ y ∈ N.leaves ∧ ReflTransGen (Switch N h) z y := by
        obtain ⟨hz,hz'⟩ := check.1 (x,z) ((mem_liveArcs _ _ _ _).mpr e)
        exact ih z hz (lt_of_lt_of_le hz' (Nat.lt_succ_iff.mp hk))
      rw [step x hx]
      constructor
      · rintro (⟨rfl,hl⟩ | ⟨z,e,hz⟩)
        · exact ⟨hl,.refl⟩
        · obtain ⟨hl,hp⟩ := (sub z e).mp hz
          exact ⟨hl,hp.head e⟩
      · rintro ⟨hl,hp⟩
        rcases hp.cases_head with rfl|⟨z,e,hz⟩
        · exact .inl ⟨rfl,hl⟩
        · exact .inr ⟨z,e,(sub z e).mpr ⟨hl,hz⟩⟩
  have hs := go (r v + 1) v hv (Nat.lt_succ_self _)
  refine ⟨fun y hy => ((hs y).mp hy).1, fun y hy => ?_⟩
  exact (hs y).trans (and_iff_right hy)

def model (b : Bool) : Network := if b then secondNet else firstNet

private def height (s : TwoSwitches) : ℕ → ℕ
  | 16 => 6
  | 9 => 5
  | 7 | 8 => 4
  | 12 | 13 => 3
  | 10 => if s.1 = .forward then 2 else 1
  | 11 => if s.1 = .backward then 2 else 1
  | 14 => if s.2 = .forward then 2 else 1
  | 15 => if s.2 = .backward then 2 else 1
  | _ => 0

def table (b : Bool) (s : TwoSwitches) (x : ℕ) : Finset ℕ :=
  let p := if b then exchange else id
  let B : Finset ℕ := if s.1 = .forward then {p 1,p 2} else {p 1}
  let C : Finset ℕ := if s.1 = .backward then {p 2,p 1} else {p 2}
  let F : Finset ℕ := if s.2 = .forward then {p 5,p 6} else {p 5}
  let G : Finset ℕ := if s.2 = .backward then {p 6,p 5} else {p 6}
  let D := insert 3 (if s.1 = .forward then ∅ else C)
  let E := insert 4 (if s.2 = .backward then ∅ else F)
  let V := D ∪ (if s.2 = .forward then ∅ else G)
  match x with
  | 7 => E ∪ (if s.1 = .backward then ∅ else B)
  | 8 => V
  | 9 => insert 0 V
  | 10 => B
  | 11 => C
  | 12 => D
  | 13 => E
  | 14 => F
  | 15 => G
  | 16 => range 7
  | _ => {x}

private lemma table_check (b : Bool) (s : TwoSwitches) :
    CheckRow (model b) (basicHistory s) (table b s) (height s) := by
  unfold CheckRow
  rcases s with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> decide +kernel

private def pool (b geneticOnly : Bool) : Finset (Finset ℕ) :=
  univ.biUnion fun s : TwoSwitches =>
    (((liveArcs (model b) (basicHistory s)).filter
      (fun e => geneticOnly = false ∨ e ∈ (model b).genetic)).image
        (fun e => table b s e.2)).erase ∅

lemma table_spec (b : Bool) (s : TwoSwitches) (a x : ℕ) (C : Finset ℕ)
    (hs : Switch (model b) (basicHistory s) a x) :
    table b s x = C ↔ Descends (model b) (basicHistory s) x C := by
  have chk := table_check b s
  have hx := (chk.1 (a,x) ((mem_liveArcs _ _ _ _).mpr hs)).1
  have hd := checked_descends chk x hx
  constructor
  · rintro rfl
    exact hd
  · intro hc
    ext y
    by_cases hy : y ∈ (model b).leaves
    · rw [hd.2 y hy,hc.2 y hy]
    · exact iff_of_false (fun h => hy (hd.1 h)) (fun h => hy (hc.1 h))

lemma gain_iff (b : Bool) (s : TwoSwitches) (a x : ℕ) (C : Finset ℕ) :
    GainOrConstant (model b) s (some (a,x)) C ↔
      (a,x) ∈ (model b).genetic ∧ (a,x) ∈ liveArcs (model b) (basicHistory s) ∧
      table b s x = C ∧ C.Nonempty := by
  rw [mem_liveArcs]
  constructor
  · rintro (⟨e,_⟩ | ⟨u,v,e,hg,hs,hd,hn⟩)
    · contradiction
    · cases e
      exact ⟨hg,hs,(table_spec b s a x C hs).mpr hd,hn⟩
  · rintro ⟨hg,hs,e,hn⟩
    exact .inr ⟨a,x,rfl,hg,hs,(table_spec b s a x C hs).mp e,hn⟩

private lemma mem_pool (b geneticOnly : Bool) (C : Finset ℕ) :
    C ∈ pool b geneticOnly ↔ C.Nonempty ∧ ∃ h a x,
      (geneticOnly = false ∨ (a,x) ∈ (model b).genetic) ∧
      Switch (model b) h a x ∧ Descends (model b) h x C := by
  simp only [pool,mem_biUnion,mem_erase,mem_image,mem_filter,Prod.exists,mem_liveArcs]
  constructor
  · rintro ⟨i,j,_,hne,a,x,⟨hs,hg⟩,he⟩
    exact ⟨ne_empty_iff_nonempty.mp hne,basicHistory (i,j),a,x,hg,hs,
      (table_spec b (i,j) a x C hs).mp he⟩
  · rintro ⟨hne,h,a,x,hg,hs,hd⟩
    have hc : (model b).contacts = firstNet.contacts := by cases b <;> rfl
    rw [switch_basic hc h] at hs
    rw [descends_basic hc h] at hd
    exact ⟨h (10,11),h (14,15),mem_univ _,hne.ne_empty,a,x,⟨hs,hg⟩,(table_spec b _ a x C hs).mpr hd⟩

private lemma pool_eq (geneticOnly : Bool) : pool false geneticOnly = pool true geneticOnly := by
  cases geneticOnly <;> decide +kernel

end CladeTable

open CladeTable in
theorem base_clades : Clades firstNet = Clades secondNet ∧
    GainSets firstNet = GainSets secondNet := by
  constructor
  · have eq (b : Bool) : Clades (model b) = ↑(pool b false) := by
      ext C
      simp only [Clades,Set.mem_ofPred_eq,mem_coe,mem_pool,true_or,true_and]
    exact (eq false).trans ((congrArg (fun f : Finset (Finset ℕ) => (f : Set (Finset ℕ)))
      (pool_eq false)).trans (eq true).symm)
  · have eq (b : Bool) : GainSets (model b) = ↑(pool b true) := by
      ext C
      simp only [GainSets,Set.mem_ofPred_eq,mem_coe,mem_pool,Bool.true_eq_false,false_or]
    exact (eq false).trans ((congrArg (fun f : Finset (Finset ℕ) => (f : Set (Finset ℕ)))
      (pool_eq true)).trans (eq true).symm)

end LevelTwoWern
