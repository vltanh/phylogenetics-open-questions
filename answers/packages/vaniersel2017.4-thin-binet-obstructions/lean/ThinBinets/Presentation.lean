module

public import ThinBinets.Types

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X Y : Type} {n : ℕ}

/-- `lem:pull` Substitution preserves the label of every pair. -/
theorem plan_pull (t : Plan X) (f : Y → X) (x y : Y) :
    (t.pull f).call x y = t.call (f x) (f y) := by
  induction t with
  | tips => rfl
  | split s l a b ha hb => simp only [Plan.pull, Plan.call, comp_apply, ha, hb]

/-- `lem:forward` Every expression has a split plan with the same pair labels. -/
theorem expr_plan (t : Expr n) (x y : Fin n) : t.plan.call x y = t.colour x y := by
  induction t with
  | leaf => rfl
  | join s a b ha hb => simp [Expr.plan, Expr.colour, Plan.call, ha, hb]

def GoodOn (S : Finset (Fin n)) (t : Plan (Fin n)) (e : Expr n) :=
  e.labels = S ∧ e.leafCount = S.card ∧ ∀ x ∈ S, ∀ y ∈ S, e.colour x y = t.call x y

theorem tips_on (S : Finset (Fin n)) (h : S.Nonempty) :
    ∃ e, GoodOn S .tips e := by
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty h).elim
  | @insert a S na ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨e,he,c,m⟩ := ih hs
      refine ⟨.join false (.leaf a) e,?_,?_,?_⟩
      · simp [Expr.labels,he]
      · simp [Expr.leafCount,c,na,add_comm]
      intro x hx y hy
      simp only [Expr.colour,Expr.labels,mem_singleton,Plan.call]
      split_ifs <;> try (first | rfl | contradiction)
      exact m x ((mem_insert.mp hx).resolve_left (by assumption))
        y ((mem_insert.mp hy).resolve_left (by assumption))
    · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨.leaf a,by simp [Expr.labels],by simp [Expr.leafCount],fun _ _ _ _ => rfl⟩

/-- `lem:realize` Pruning empty sides and expanding terminal blocks gives a genuine expression. -/
theorem plan_expr (t : Plan (Fin n)) (S : Finset (Fin n)) (h : S.Nonempty) :
    ∃ e : Expr n, e.labels = S ∧ e.leafCount = S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, e.colour x y = t.call x y := by
  induction t generalizing S with
  | tips => exact tips_on S h
  | split s l a b ha hb =>
    let A := S.filter fun x => l x
    let B := S.filter fun x => ¬l x
    have eq : A ∪ B = S := filter_union_filter_not_eq _ S
    have left : ∀ x ∈ S, x ∈ A ↔ l x := fun x hx => by simp [A,hx]
    have right : ∀ x ∈ S, x ∈ B ↔ ¬l x := fun x hx => by simp [B,hx]
    by_cases p : A.Nonempty
    · by_cases q : B.Nonempty
      · obtain ⟨ea,la,ca,ma⟩ := ha A p
        obtain ⟨eb,lb,cb,mb⟩ := hb B q
        refine ⟨.join s ea eb,by rw [Expr.labels,la,lb,eq],?_,?_⟩
        · rw [Expr.leafCount,ca,cb]
          exact card_filter_add_card_filter_not _
        intro x hx y hy
        simp only [Expr.colour,la,left x hx,left y hy,Plan.call]
        split_ifs <;> try rfl
        · exact ma x ((left x hx).mpr (by assumption)) y ((left y hy).mpr (by assumption))
        · exact mb x ((right x hx).mpr (by assumption)) y ((right y hy).mpr (by assumption))
      · have onlyL : ∀ x ∈ S, l x := fun x hx =>
          Classical.byContradiction fun hx' => q ⟨x,(right x hx).mpr hx'⟩
        obtain ⟨e,le,ce,me⟩ := ha S h
        refine ⟨e,le,ce,fun x hx y hy => ?_⟩
        simpa [Plan.call,onlyL x hx,onlyL y hy] using me x hx y hy
    · have onlyR : ∀ x ∈ S, ¬l x := fun x hx hx' => p ⟨x,(left x hx).mpr hx'⟩
      obtain ⟨e,le,ce,me⟩ := hb S h
      refine ⟨e,le,ce,fun x hx y hy => ?_⟩
      simpa [Plan.call,onlyR x hx,onlyR y hy] using me x hx y hy

end
end ThinBinets
