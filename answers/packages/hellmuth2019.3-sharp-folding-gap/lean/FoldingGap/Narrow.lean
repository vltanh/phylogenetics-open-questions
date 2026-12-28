module

public import FoldingGap.Sole
public import FoldingGap.Deep

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure
variable {V : Type} [Fintype V] {N : Graph V Tax} {u v z : V}

theorem split_frame (ok : Multi N) (few : trees N ≤ 2) (recn : Reconciles input N) :
    ∃ u v z, u ≠ v ∧ Arc N N.top u ∧ Arc N N.top v ∧
      Hybrid N u ∧ Hybrid N v ∧ Reach N u z ∧ Reach N v z ∧
      TreePoint N z ∧ ∀ a, Reach N z (N.leaf a) := by
  obtain ⟨f,fit⟩ := recn
  have sp : input.spec 0 := .inl rfl
  obtain ⟨x,y,hx,hy,u,v,e,g,d,pu,pv⟩ := fit.split _ sp
  have root := ok.diversion e g d
  have reaches (m : V) (h : imageOfChild input N f 0 m) :
      ∃ z, TreePoint N z ∧ Reach N m z := by
    obtain ⟨a,b,ne,p,q⟩ := (top fit h).2
    exact ok.internal_below p q ne
  obtain ⟨z,t,p⟩ := reaches _ hx
  have topId : f.head 0 = N.top := by
    by_contra ne
    have above := ok.apex (v:=f.head 0) (fun h => by simp [TreePoint,h,ok.root_children] at root)
    have lt := ok.before above (Ne.symm ne)
    have gt := (ok.increases _ _ e).trans_le (ok.ordered (pu.trans p))
    exact gt.ne (congrArg _ (ok.sole few t (lt.trans gt) root lt))
  rw [topId] at e g
  have lo := (ok.increases _ _ e).trans_le (ok.ordered (pu.trans p))
  have strict (m) (h : imageOfChild input N f 0 m) : N.rank N.top < N.rank m := by
    obtain ⟨a,b⟩ := fit.split_cone ok sp h
    rw [topId] at a b
    exact ok.before a b
  have target (m) (h : imageOfChild input N f 0 m) : Reach N m z := by
    obtain ⟨w,y,a⟩ := reaches _ h
    exact (ok.sole few t lo y ((strict _ h).trans_le (ok.ordered a))) ▸ a
  have q := pv.trans (target _ hy)
  have r := pu.trans p
  have not_tree (a : V) (h : Arc N N.top a) : ¬ (TreePoint N a ∧ a ≠ z) :=
    fun x => x.2 (ok.sole few t lo x.1 (ok.increases _ _ h))
  refine ⟨u,v,z,d,e,g,(ok.converging e g r q d t).resolve_right (not_tree _ e),
    (ok.converging g e q r d.symm t).resolve_right (not_tree _ g),r,q,t,?_⟩
  intro a
  have table : ∀ b, ∃ j ∈ input.branch 0, b ∈ input.colors j := by decide
  obtain ⟨i,hi,m⟩ := table a
  have im : imageOfChild input N f 0 (f.head i) := .inr ⟨i,hi,rfl⟩
  exact ok.descends_from few t (strict _ im) (target _ im) (fit.has_color good m)

theorem tiny_level (ok : Multi N) (few : trees N ≤ 2) (recn : Reconciles input N)
    (showing : Covers input N) : 7 ≤ level N := by
  obtain ⟨u,v,z,d,e,g,hu,hv,p,q,t,all⟩ := split_frame ok few recn
  have lo := (ok.increases _ _ e).trans_le (ok.ordered p)
  have pick (a : Tax) : ∃ j, Boundary N j ∧ Reach N z j ∧ Reach N j (N.leaf a) := by
    obtain ⟨w,F,f,n⟩ := misses ok showing a
    exact Multi.first_change f (all a) (ok.mark few t lo f) n
  choose j hj using pick
  have high (a : Tax) : N.rank z < N.rank (j a) :=
    ok.before (hj a).2.1 (fun h => ok.branch_free (ok.boundary_hybrid (hj a).1) (h ▸ t))
  have inj : Function.Injective j := by
    intro a b h
    by_contra ne
    obtain ⟨w,tw,f⟩ := ok.internal_below (hj a).2.2 (h.symm ▸ (hj b).2.2) ne
    have gt := (high a).trans_le (ok.ordered f)
    exact gt.ne' (congrArg _ (ok.sole few t lo tw (lo.trans gt)))
  let A := univ.image j
  have away (x : V) (h : Reach N x z) : x ∉ A := by
    intro m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact (high a).not_ge (ok.ordered h)
  have card : (insert u (insert v A)).card = 7 := by
    rw [card_insert_of_notMem (by simp [d,away u p]),
      card_insert_of_notMem (away v q),card_image_of_injective _ inj]
    decide
  obtain ⟨w,F,f,_⟩ := misses ok showing 0
  have both (x : V) (r : x ∈ insert u (insert v A)) :
      (Hybrid N x ∧ Arc N N.top x ∧ Reach N x z) ∨
      (Boundary N x ∧ Reach N z x) := by
    rw [mem_insert,mem_insert] at r
    rcases r with rfl|rfl|r
    · exact .inl ⟨hu,e,p⟩
    · exact .inl ⟨hv,g,q⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp r
    exact .inr ⟨(hj a).1,(hj a).2.1⟩
  have block : commonBlock N (insert u (insert v A)) := by
    constructor
    · intro x r
      exact (both x r).elim And.left (fun h => ok.boundary_hybrid h.1)
    intro x r y s
    rcases both x r with ⟨_,a,b⟩|⟨a,b⟩ <;> rcases both y s with ⟨_,c,k⟩|⟨c,k⟩
    · exact ok.triangle a c b k
    · exact ok.link_boundary few c a (b.trans k) f
    · intro del dx dy
      have path := ok.link_boundary few a c (k.trans b) f del dy dx
      generalize y = i, x = l at path ⊢
      induction path with
      | refl => exact .refl
      | tail _ h ih => exact ih.head ⟨h.2.1,h.1,h.2.2.symm⟩
    · exact ok.boundary_together a c
  exact card.ge.trans (le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,block⟩))

end Figure

end FoldingGap
