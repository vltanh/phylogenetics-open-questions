module
public import LevelTwoWern.SwitchTree
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation

namespace Switched

lemma root_edge {N : Network} (v : Valid N) {h : History} {x : ℕ}
    (e : Switch N h N.root x) : (N.root,x) ∈ N.genetic ∧ ¬ Takes N h x := by
  rcases e with g | c
  · exact g
  · have nr := ((adj_split v N.root x).mpr (.inr (contact_edge c).1)).1
    exact ((mem_erase.mp nr).1 rfl).elim

lemma live_step {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Switch N h x y) (nr : x ≠ N.root) : Live N h x y := by
  have vy := (vertices v e).2
  rcases e with ⟨g,n⟩ | ⟨c,hc,d⟩
  · obtain ⟨vx,_,xy⟩ := vgen v g
    refine .inr ⟨⟨mem_erase.mpr ⟨nr,vx⟩,vy,xy,.inl g⟩,?_,fun k => n k.2⟩
    rintro ⟨p|⟨_,p,_⟩,_⟩
    · obtain ⟨_,inc,_⟩ := v.2.2.2.2.2.2.2.2.2.2
      exact (inc (x,y) g).not_ge (inc (y,x) p).le
    · exact nr ((v.2.2.2.2.2.2.1 y vy).unique g p)
  · exact .inl ⟨c,hc,.inl d⟩

lemma live_siblings {N : Network} (v : Valid N) (s : SimpleSuppression N)
    {h : History} {x y : ℕ} (e : Switch N h N.root x) (d : Switch N h N.root y) (ne : x ≠ y) :
    Live N h x y ∧ ¬ ContactAdj N x y := by
  have ex := root_edge v e
  have ey := root_edge v d
  have adj : BackboneAdj N x y :=
    ⟨(vertices v e).2,(vertices v d).2,ne,.inr (.inr ⟨ex.1,ey.1⟩)⟩
  exact ⟨.inr ⟨adj,fun k => ex.2 k.2,fun k => ey.2 k.2⟩,no_overlap v s adj⟩

lemma live_cases {N : Network} (v : Valid N) {h : History} {x y : ℕ} (e : Live N h x y) :
    (Switch N h x y ∧ x ≠ N.root) ∨ (Switch N h y x ∧ y ≠ N.root) ∨
    (Switch N h N.root x ∧ Switch N h N.root y ∧ x ≠ y) := by
  have from_contact {a b : ℕ} (c : ∃ t ∈ N.contacts, IsContactArc t h a b) :
      Switch N h a b ∧ a ≠ N.root := by
    exact ⟨.inr c,(mem_erase.mp ((adj_split v a b).mpr (.inr (contact_edge c).1)).1).1⟩
  rcases e with ⟨c,hc,d|d⟩|⟨⟨hx,hy,ne,edge⟩,nx,ny⟩
  · exact .inl (from_contact ⟨c,hc,d⟩)
  · exact .inr (.inl (from_contact ⟨c,hc,d⟩))
  · rcases edge with g|g|⟨u,w⟩
    · exact .inl ⟨.inl ⟨g,fun t => ny ⟨.inl g,t⟩⟩,(mem_erase.mp hx).1⟩
    · exact .inr (.inl ⟨.inl ⟨g,fun t => nx ⟨.inl g,t⟩⟩,(mem_erase.mp hy).1⟩)
    · exact .inr (.inr ⟨.inl ⟨u,fun t => nx ⟨.inr ⟨u,w,ne⟩,t⟩⟩,
        .inl ⟨w,fun t => ny ⟨.inr ⟨w,u,ne.symm⟩,t⟩⟩,ne⟩)

private lemma root_children {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Switch N h N.root x) (d : Switch N h N.root y) (ne : x ≠ y) :
    {x,y} = {z : ℕ | (N.root,z) ∈ N.genetic} := by
  let C := N.genetic.filter (fun e => e.1 = N.root)
  have eq : {(N.root,x),(N.root,y)} = C := by
    apply eq_of_subset_of_card_le
    · simp [C,insert_subset_iff,(root_edge v e).1,(root_edge v d).1]
    · rw [card_pair (by simp [ne])]
      exact v.2.2.2.2.2.2.2.1.le
  ext u
  have mem : (N.root,u) ∈ C ↔ (N.root,u) ∈ N.genetic := by simp [C]
  rw [← eq] at mem
  simpa using mem

lemma suppress_cut {N : Network} (v : Valid N) {h : History} {f : ℕ → Bool}
    (cut : OneCut (Switch N h) f) : OneCut (Live N h) f := by
  let key (u w : ℕ) : Set ℕ := if u = N.root then {z | (N.root,z) ∈ N.genetic} else {u,w}
  have obtain_edge (x y : ℕ) (e : Live N h x y) (k : f x ≠ f y) :
      ∃ u w, Switch N h u w ∧ f u ≠ f w ∧ ({x,y} : Set ℕ) = key u w := by
    rcases live_cases v e with ⟨p,nr⟩|⟨p,nr⟩|⟨p,q,ne⟩
    · exact ⟨x,y,p,k,by simp [key,nr]⟩
    · exact ⟨y,x,p,k.symm,by simp [key,nr,Set.pair_comm]⟩
    · have eq (w : ℕ) : ({x,y} : Set ℕ) = key N.root w := by
        simpa [key] using root_children v p q ne
      by_cases hx : f N.root = f x
      · exact ⟨N.root,y,q,fun hy => k (hx.symm.trans hy),eq y⟩
      · exact ⟨N.root,x,p,hx,eq x⟩
  intro x y z w e d k l
  obtain ⟨i,j,p,pk,eq⟩ := obtain_edge _ _ e k
  obtain ⟨u,t,q,ql,eq'⟩ := obtain_edge _ _ d l
  obtain ⟨rfl,rfl⟩ := directed v cut p q pk ql
  exact Set.pair_eq_pair_iff.mp (eq.trans eq'.symm)

lemma root_child {N : Network} (v : Valid N) (h : History) {x : ℕ}
    (hx : x ∈ N.vertices.erase N.root) : ∃ u, Switch N h N.root u := by
  obtain ⟨n,m⟩ := mem_erase.mp hx
  obtain ⟨u,e,_⟩ := (rooted v h m).cases_head.resolve_left n.symm
  exact ⟨u,e⟩

def project (N : Network) (u x : ℕ) : ℕ := if x = N.root then u else x

lemma project_target {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Switch N h x y) (u : ℕ) : project N u y = y :=
  ite_eq_right (mem_erase.mp (vertices v e).2).1

lemma project_live {N : Network} (v : Valid N) (s : SimpleSuppression N) {h : History}
    {u : ℕ} (root : Switch N h N.root u) {x y : ℕ} (e : Switch N h x y) :
    project N u x = project N u y ∨ Live N h (project N u x) (project N u y) := by
  rw [project_target v e]
  by_cases r : x = N.root
  · subst x
    rw [show project N u N.root = u from ite_eq_left rfl]
    exact or_iff_not_imp_left.mpr (fun ne => (live_siblings v s root e ne).1)
  · rw [show project N u x = x from ite_eq_right r]
    exact .inr (live_step v e r)

lemma lift_cut {N : Network} (v : Valid N) (s : SimpleSuppression N)
    {h : History} {u : ℕ} (root : Switch N h N.root u) {f : ℕ → Bool}
    (cut : OneCut (Live N h) f) : OneCut (Switch N h) (fun x => f (project N u x)) := by
  intro x y z w e d k l
  have p := (project_live v s root e).resolve_left (fun eq => k (congrArg f eq))
  have q := (project_live v s root d).resolve_left (fun eq => l (congrArg f eq))
  have swap_impossible {a b c d : ℕ} (edge : Switch N h a b) (other : Switch N h c d)
      (hr : a = N.root) (eq : project N u a = d) (rev : b = project N u c) :
      project N u a = project N u b := by
    subst a
    have du : u = d := by simpa [project] using eq
    rw [← du] at other
    have cr := parent v other root
    subst c
    rw [project_target v edge,rev]
  have eq := cut _ _ _ _ p q k l
  rw [project_target v e,project_target v d] at eq
  rcases eq with ⟨_,rfl⟩|⟨a,b⟩
  · exact .inl ⟨parent v e d,rfl⟩
  · by_cases r : x = N.root
    · exact (k (congrArg f (swap_impossible e d r a b))).elim
    by_cases t : z = N.root
    · exact (l (congrArg f (swap_impossible d e t b.symm a.symm))).elim
    simp only [project,r,t,ite_false] at a b
    exact .inr ⟨a,b⟩

end Switched

lemma live_connected (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (h : History) (f : ℕ → Bool) (he : ∀ x y, Live N h x y → f x = f y)
    (x y : ℕ) (hx : x ∈ N.vertices.erase N.root) (hy : y ∈ N.vertices.erase N.root) :
    f x = f y := by
  obtain ⟨u,root⟩ := Switched.root_child v h hx
  let g (i : ℕ) := f (Switched.project N u i)
  have same (i j : ℕ) (e : Switch N h i j) : g i = g j := by
    rcases Switched.project_live v s root e with eq|edge
    · exact congrArg f eq
    · exact he _ _ edge
  have eq := (Switched.constant v h g same (mem_erase.mp hx).2).symm.trans
    (Switched.constant v h g same (mem_erase.mp hy).2)
  simpa [g,Switched.project,(mem_erase.mp hx).1,(mem_erase.mp hy).1] using eq

end LevelTwoWern
