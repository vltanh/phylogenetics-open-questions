module
public import OrderlySplits.Depth
public import OrderlySplits.Rotate
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {X Q : Finset α}

omit [DecidableEq α] in
theorem refine_positions (d : α → ℕ) (q : ℕ → Positions α) : ∃ p : Positions α, ∀ u v,
    p u ≤ p v → d u ≤ d v ∧ ∀ t, d u = t → d v = t → q t u ≤ q t v := by
  let f := fun u => toLex (d u,q (d u) u)
  have inj : Function.Injective f := by
    intro u v e
    obtain ⟨g,h⟩ := Prod.mk.inj (toLex.injective e)
    rw [g] at h
    exact (q _).injective h
  obtain ⟨p,b⟩ := orderBy f inj
  refine ⟨p,?_⟩
  intro u v e
  have w := (b u v).mp e
  unfold f at w
  rw [Prod.Lex.toLex_le_toLex] at w
  change d u < d v ∨ d u = d v ∧ q (d u) u ≤ q (d v) v at w
  rcases w with k|⟨k,l⟩
  · exact ⟨k.le,fun _ _ _ => by omega⟩
  refine ⟨k.le,fun t i j => ?_⟩
  rwa [i,j] at l

def Between (F : System α) (X : Finset α) (p : Positions α) :=
  ∀ ⦃A⦄, hasSide F A → A ⊆ X → ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ X, p x ≤ p y → p y ≤ p z → y ∈ A

theorem order_block (b : Block F X Q) (h : cornerClosed F) (i : independent F)
    (ih : ∀ Y ⊂ X, Y ≠ univ → ∃ p, Between F Y p) : ∃ p, Between F X p := by
  let d := depth F X Q
  let Y := fun t => X.filter fun u => d u = t
  have recs (t : ℕ) : ∃ p, Between F (Y t) p := by
    have k : Y t ⊆ X := filter_subset ..
    have l : Y t ⊂ X := ssubset_def.mpr ⟨k,fun e =>
      (b.smaller h i t).not_ge (card_le_card e)⟩
    exact ih _ l (fun e => b.proper (Subset.antisymm (subset_univ _) (e ▸ k)))
  choose q j using recs
  obtain ⟨p,f⟩ := refine_positions d q
  refine ⟨p,?_⟩
  intro A s m x u z v y w a c
  by_contra n
  obtain ⟨k,g⟩ := f _ _ a
  obtain ⟨l,r⟩ := f _ _ c
  have sub : A ⊆ Y (d y) := by
    intro w e
    refine mem_filter.mpr ⟨m e,?_⟩
    rcases le_total (d w) (d y) with t|t
    · have eq : d w = d z := b.gap h i s m e v n t l
      omega
    have eq : d x = d w := b.gap h i s m u e n k t
    omega
  have dx := (mem_filter.mp (sub u)).2
  have dz := (mem_filter.mp (sub v)).2
  exact n (j _ s sub x u z v y (mem_filter.mpr ⟨w,rfl⟩) (g _ dx rfl) (r _ rfl dz))

theorem order_subset (h : cornerClosed F) (i : independent F) (X : Finset α)
    (l : X ≠ univ) : ∃ p, Between F X p := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    let G := (univ : System α).filter fun A => hasSide F A ∧ A.Nonempty ∧ A ⊂ X
    by_cases e : G.Nonempty
    · obtain ⟨Q,j,r⟩ := exists_max_image G card e
      obtain ⟨_,q,n,k⟩ := mem_filter.mp j
      apply order_block (Q := Q) _ h i ih
      refine ⟨l,q,n,k,?_⟩
      intro S s m p
      exact (eq_of_subset_of_card_le m (r S
        (mem_filter.mpr ⟨mem_univ _,s,n.mono m,p⟩))).symm
    refine ⟨Fintype.equivFin α,?_⟩
    intro A s j x a z _ y m _ _
    by_contra k
    exact e ⟨A,mem_filter.mpr ⟨mem_univ _,s,⟨x,a⟩,ssubset_def.mpr ⟨j,fun g => k (g m)⟩⟩⟩

end OrderlySplits
