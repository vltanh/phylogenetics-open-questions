module
public import LevelTwoWern.SupportDefs
public import LevelTwoWern.SwitchTree
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation
open scoped Classical

private lemma changed_below {N : Network} {h : History} {x y : ℕ} {state : ℕ → ℕ}
    (p : ReflTransGen (Switch N h) x y) (diff : state x ≠ state y) :
    ∃ a b, ReflTransGen (Switch N h) x a ∧ Switch N h a b ∧ state a ≠ state b ∧
      ReflTransGen (Switch N h) b y := by
  induction p with
  | refl => exact (diff rfl).elim
  | @tail a b path e ih =>
    by_cases same : state a = state b
    · obtain ⟨u,w,before,arc,change,after⟩ := ih (by rwa [same])
      exact ⟨u,w,before,arc,change,after.tail e⟩
    · exact ⟨a,b,path,e,same,.refl⟩

private lemma monochrome_side {N : Network} (v : Valid N) {h : History} {state : ℕ → ℕ}
    {a b x y : ℕ} (e : Switch N h a b) (diff : state a ≠ state b)
    (path : ReflTransGen (fun u w => (Switch N h u w ∨ Switch N h w u) ∧ state u = state w) x y) :
    ReflTransGen (Switch N h) b y ↔ ReflTransGen (Switch N h) b x := by
  have step {u w : ℕ} (d : Switch N h u w) (same : state u = state w) :
      ReflTransGen (Switch N h) b w ↔ ReflTransGen (Switch N h) b u := by
    refine Switched.descend_step v d ?_
    rintro rfl
    exact diff ((congrArg state (Switched.parent v e d)).trans same)
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    rcases edge with ⟨d|d,same⟩
    · exact (step d same).trans ih
    · exact (step d same.symm).symm.trans ih

lemma Supports.separates {N : Network} {S : Finset ℕ} {tip : ℕ → ℕ}
    (pat : Supports N S tip) (v : Valid N) (sub : S ⊆ N.leaves)
    (r s : ℕ) (hr : r ∈ S.image tip) (hs : s ∈ S.image tip) (ne : r ≠ s) :
    ∃ C ∈ GainSets N,
      ((∀ i ∈ S, tip i = r → i ∈ C) ∧ (∀ i ∈ S, tip i = s → i ∉ C)) ∨
      ((∀ i ∈ S, tip i = s → i ∈ C) ∧ (∀ i ∈ S, tip i = r → i ∉ C)) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  obtain ⟨h,state,agree,inheritance,paths⟩ := pat
  have vertex (z : ℕ) (hz : z ∈ S) : z ∈ N.vertices :=
    (mem_erase.mp (v.2.1 (sub hz))).2
  let A := N.vertices.filter fun w =>
    ReflTransGen (Switch N h) w x ∧ ReflTransGen (Switch N h) w y
  have root : N.root ∈ A := mem_filter.mpr ⟨v.1,Switched.rooted v h (vertex _ hx),
    Switched.rooted v h (vertex _ hy)⟩
  obtain ⟨rank,inc⟩ := Switched.rank v h
  obtain ⟨w,hw,best⟩ := exists_max_image A rank ⟨_,root⟩
  obtain ⟨_,px,py⟩ := mem_filter.mp hw
  have mono {u : ℕ} (p : ReflTransGen (Switch N h) w u) : rank w ≤ rank u := by
    induction p with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (inc _ _ e).le
  have go (z t : ℕ) (hz : z ∈ S) (ht : t ∈ S) (pz : ReflTransGen (Switch N h) w z)
      (diff : state w ≠ state z)
      (maximal : ∀ u ∈ N.vertices, ReflTransGen (Switch N h) u z →
        ReflTransGen (Switch N h) u t → rank u ≤ rank w) :
      ∃ C ∈ GainSets N, (∀ i ∈ S, tip i = tip z → i ∈ C) ∧
        (∀ i ∈ S, tip i = tip t → i ∉ C) := by
    obtain ⟨a,b,p,e,change,q⟩ := changed_below pz diff
    have miss : ¬ ReflTransGen (Switch N h) b t := by
      intro bt
      exact (lt_of_le_of_lt (mono p) (inc _ _ e)).not_ge
        (maximal b (mem_erase.mp (Switched.vertices v e).2).2 q bt)
    have gen : (a,b) ∈ N.genetic := by
      rcases e with ⟨g,_⟩|⟨c,hc,⟨f,rfl⟩|⟨f,rfl⟩⟩
      · exact g
      · exact (change (inheritance _ hc (by simp [f]))).elim
      · exact (change (inheritance _ hc (by simp [f])).symm).elim
    let C := N.leaves.filter fun j => ReflTransGen (Switch N h) b j
    have keep {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (eq : tip i = tip j) :
        ReflTransGen (Switch N h) b i ↔ ReflTransGen (Switch N h) b j :=
      monochrome_side v e change
        (paths _ (vertex _ hj) _ (vertex _ hi) (by rw [agree _ hi,agree _ hj,eq]))
    refine ⟨C,⟨⟨z,mem_filter.mpr ⟨sub hz,q⟩⟩,h,a,b,gen,e,filter_subset _ _,?_⟩,?_,?_⟩
    · intro i hi
      exact mem_filter.trans (and_iff_right hi)
    · exact fun i hi eq => mem_filter.mpr ⟨sub hi,(keep hi hz eq).mpr q⟩
    · exact fun i hi eq hc => miss ((keep hi ht eq).mp (mem_filter.mp hc).2)
  by_cases change : state w = state x
  · have diff : state w ≠ state y := by rw [change,agree _ hx,agree _ hy]; exact ne
    obtain ⟨C,m,k⟩ := go y x hy hx py diff
      (fun u hu uy ux => best u (mem_filter.mpr ⟨hu,ux,uy⟩))
    exact ⟨C,m,.inr k⟩
  · obtain ⟨C,m,k⟩ := go x y hx hy px change
      (fun u hu ux uy => best u (mem_filter.mpr ⟨hu,ux,uy⟩))
    exact ⟨C,m,.inl k⟩

end LevelTwoWern
