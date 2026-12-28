module
public import LevelTwoWern.Suppression
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation
open scoped Classical

private lemma sides_paint {N : Network} (v : Valid N) {C : Finset ℕ} (hc : C ∈ SplitSides N) :
    ∃ (h : History) (f : ℕ → Bool), OneCut (Live N h) f ∧
      ∀ y ∈ N.leaves, f y = true ↔ y ∈ C := by
  rcases hc.2.2 with ⟨_,h,_,u,_,hd⟩ | ⟨_,h,_,u,_,hd⟩
  · refine ⟨h,_,Switched.suppress_cut v (Switched.paint v h u true),?_⟩
    intro y hy
    simp [hd.2 y hy]
  · refine ⟨h,_,Switched.suppress_cut v (Switched.paint v h u false),?_⟩
    intro y hy
    simp [← hd.2 y hy,hy]

private lemma painted_side {N : Network} (v : Valid N) {h : History} {g : ℕ → Bool}
    (cut : OneCut (Switch N h) g) {a c : ℕ} (ha : a ∈ N.leaves) (hc : c ∈ N.leaves)
    (ga : g a = true) (gc : g c = false) :
    N.leaves.filter (fun y => g y = true) ∈ SplitSides N := by
  have change : ∃ x y, Switch N h x y ∧ g x ≠ g y := by
    by_contra! he
    have ea := Switched.constant v h g he (mem_erase.mp (v.2.1 ha)).2
    have ec := Switched.constant v h g he (mem_erase.mp (v.2.1 hc)).2
    exact (show true ≠ false by decide) (ga.symm.trans (ea.symm.trans (ec.trans gc)))
  obtain ⟨x,y,e,k⟩ := change
  let C := N.leaves.filter (fun z => g z = true)
  have live : C.Nonempty := ⟨a,mem_filter.mpr ⟨ha,ga⟩⟩
  have neg : c ∉ C := by simp [C,gc]
  have proper : C ⊂ N.leaves :=
    (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨c,hc,neg⟩
  refine ⟨live,proper,?_⟩
  cases root : g N.root with
  | false =>
    left
    refine ⟨live,h,x,y,e,filter_subset _ _,?_⟩
    intro z hz
    rw [← Switched.cut_side v cut e k (mem_erase.mp (v.2.1 hz)).2]
    simp [hz,root]
  | true =>
    right
    refine ⟨⟨c,mem_sdiff.mpr ⟨hc,neg⟩⟩,h,x,y,e,sdiff_subset,?_⟩
    intro z hz
    rw [← Switched.cut_side v cut e k (mem_erase.mp (v.2.1 hz)).2]
    simp [hz,root]

theorem displays_cut (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (a b c d : ℕ) (card : ({a,b,c,d} : Finset ℕ).card = 4)
    (sub : {a,b,c,d} ⊆ N.leaves) :
    Displays N a b c d ↔ ∃ (h : History) (f : ℕ → Bool),
      f a = true ∧ f b = true ∧ f c = false ∧ f d = false ∧ OneCut (Live N h) f := by
  have ha : a ∈ N.leaves := sub (by simp)
  have hb : b ∈ N.leaves := sub (by simp)
  have hc : c ∈ N.leaves := sub (by simp)
  have hd : d ∈ N.leaves := sub (by simp)
  constructor
  · rintro ⟨_,_,C,hs,pa,pb,nc,nd⟩
    obtain ⟨h,f,cut,eq⟩ := sides_paint v hs
    exact ⟨h,f,(eq a ha).mpr pa,(eq b hb).mpr pb,
      Bool.eq_false_iff.mpr (mt (eq c hc).mp nc),Bool.eq_false_iff.mpr (mt (eq d hd).mp nd),cut⟩
  · rintro ⟨h,f,fa,fb,fc,fd,cut⟩
    obtain ⟨u,root⟩ := Switched.root_child v h (v.2.1 ha)
    let g (x : ℕ) := f (Switched.project N u x)
    have same {x : ℕ} (hx : x ∈ N.leaves) : g x = f x := by
      simp [g,Switched.project,(mem_erase.mp (v.2.1 hx)).1]
    have lift : OneCut (Switch N h) g := Switched.lift_cut v s root cut
    have ga := (same ha).trans fa
    have gc := (same hc).trans fc
    refine ⟨card,sub,_,painted_side v lift ha hc ga gc,mem_filter.mpr ⟨ha,ga⟩,
      mem_filter.mpr ⟨hb,(same hb).trans fb⟩,?_,?_⟩
    · simp [gc]
    · simp [same hd,fd]

end LevelTwoWern
