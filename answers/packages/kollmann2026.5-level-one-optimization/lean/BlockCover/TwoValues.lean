module

public import BlockCover.TwoPlans

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Double

variable {B X Y : Network} {x y m n : ℕ} {c p q : Prop}

lemma values {t : Bool} (d : Double B x X y Y) (b : Couple B x y t)
    (a : Exact X m p) (e : Exact Y n q) (one : p ∨ q) :
    Exact (double B x X y Y) (if t then m*n+n else max (m*n) (m+n)) (p ∧ q) ∧
      Optimal (double B x X y Y) false false (m*n) := by
  let G := double B x X y Y
  choose O I J o i j r using fun w : Row G => d.decode w.property
  let A := (tasks X true).via (fun w : Row G => ⟨I w,i w⟩)
  let E := (tasks Y true).via (fun w : Row G => ⟨J w,j w⟩)
  let v (w : Row G) := wins B (O w)
  have a' : A.Bound m p := a.lower.via _
  have b' : E.Bound n q := e.lower.via _
  have prod := a'.mul b' one
  obtain ⟨T,u,l,k,fixed⟩ := b.test
  have ne : T.arcs ≠ ∅ := by
    intro z
    exact b.ne ((empty_root z l).symm.trans (empty_root z k))
  have cross (s : Bool) :
      Requests.Refines (tasks G s) ((A.both E).gate (fun w => s = true → t = true → v w = x)) := by
    rintro _ ⟨_,⟨_,⟨_,⟨U,h,rfl⟩,rfl⟩,_,⟨_,⟨V,g,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,d.embed_display u h g,rfl⟩,?_⟩
    intro w z
    obtain ⟨z₀,z₁,z₂⟩ := r w _ _ _ u h g s (Or.inr ne) z
    refine ⟨?_,z₁ l,z₂ k⟩
    intro hs
    subst s
    exact fixed _ (o w) z₀
  have ordinary := min_of d.binary (d.ordinary_plan b a.toSupply e.toSupply) (by simp)
    ((prod.gate _).refine (cross false)).cost
  refine ⟨?_,ordinary⟩
  let L := A.gate (fun w => v w = x)
  let R := E.gate (fun w => v w = y)
  obtain ⟨U,h⟩ := exists_display a.binary
  obtain ⟨V,g⟩ := exists_display e.binary
  have right : Requests.Refines (tasks G true) R := by
    rintro _ ⟨_,⟨_,⟨V',g',rfl⟩,rfl⟩,rfl⟩
    have ty := d.top.tip_display d.y_in
    refine ⟨_,⟨_,d.embed_display ty h g',rfl⟩,?_⟩
    intro w z
    obtain ⟨z₀,_,z₂⟩ := r w _ _ _ ty h g' true (Or.inl rfl) z
    exact ⟨(reduced_tip _).mp z₀ rfl,z₂ (by simp)⟩
  have r' : R.Bound n (p ∧ q) := (b'.gate _).weaken And.right
  cases t with
  | true =>
    refine ⟨triangle_plan d b a.toSupply e.toSupply,?_⟩
    exact (Requests.Bound.add (prod.gate _) r' (Requests.gates fun w h j =>
      b.ne ((h rfl rfl).symm.trans j))).refine (Requests.join (cross true) right)
  | false =>
    refine ⟨fork_plan d b a.toSupply e.toSupply,?_⟩
    by_cases small : m*n ≤ m+n
    · rw [ite_eq_right (by decide),max_eq_right small]
      have left : Requests.Refines (tasks G true) L := by
        rintro _ ⟨_,⟨_,⟨U',h',rfl⟩,rfl⟩,rfl⟩
        have tx := d.top.tip_display d.first.hole
        refine ⟨_,⟨_,d.embed_display tx h' g,rfl⟩,?_⟩
        intro w z
        obtain ⟨z₀,z₁,_⟩ := r w _ _ _ tx h' g true (Or.inl rfl) z
        exact ⟨(reduced_tip _).mp z₀ rfl,z₁ (by simp)⟩
      have l' : L.Bound m (p ∧ q) := (a'.gate _).weaken And.left
      exact (l'.add r' (Requests.gates fun w h j => b.ne (h.symm.trans j))).refine
        (Requests.join left right)
    rw [ite_eq_right (by decide),max_eq_left (le_of_not_ge small)]
    exact (prod.gate _).refine (cross true)

end Double
end
end BlockCover
