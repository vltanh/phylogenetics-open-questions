module

public import ExplicitCover.MatchRows

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

def Enough {β : Type} (e : β → Slot k) (X : Finset ℕ) (v : Fin k → ℕ) :=
  ∀ x ∈ X, ∀ (α : Type) [Fintype α] (a : α → Fin k), Function.Injective a →
    (∀ i j, (x,a i) ≠ e j) → Fintype.card α ≤ bag v x

variable {α β γ : Type} {g : Job C k → Slot k} {e : β → Slot k}
    {v w : Fin k → ℕ} {X : Finset ℕ}

lemma add_spares {α : Type} [Fintype α] (x : ℕ) (hx : x ∈ X)
    (h : Enough e X v) (t : α → Slot k) (it : Function.Injective t)
    (sep : ∀ i j, t i ≠ e j) {δ : Type} [Fintype δ]
    (a : δ → Fin k) (ia : Function.Injective a) (av : ∀ i j, (x,a i) ≠ e j)
    (at' : ∀ i j, (x,a i) ≠ t j) :
    Fintype.card δ + bag (Prod.fst ∘ t) x ≤ bag v x := by
  let Y := {j // (t j).1 = x}
  let b := fun j : Y => (t j.val).2
  have eq (j : Y) : (x,b j) = t j.val := Prod.ext j.property.symm rfl
  have ib : Function.Injective b := by
    intro i j z
    exact Subtype.ext (it ((eq i).symm.trans ((congrArg (Prod.mk x) z).trans (eq j))))
  have inj := sum_inj ia ib (fun i j u => at' i j.val
    ((congrArg (Prod.mk x) u).trans (eq j)))
  have le := h x hx _ _ inj (by
    rintro (i|j) l
    · exact av i l
    change (x,b j) ≠ _
    rw [eq]
    exact sep _ _)
  rw [Fintype.card_sum] at le
  simpa only [Y,bag,count,Nat.card_eq_fintype_card,Function.comp_def] using le

lemma capacity_of (b : C.card ≤ k) (h : Enough e U.leaves v)
    (ig : Function.Injective g) (sep : ∀ i j, g i ≠ e j)
    (high : ∀ j, demand C (e j).1 ≤ (e j).2.val)
    (slack : ∀ j, demand C (g (.inr j)).1 ≤ (g (.inr j)).2.val) :
    Fits U (Prod.fst ∘ g) v := by
  intro x hx
  let a := Fin.castLE ((demand_le C x).trans b)
  have ok {u : Slot k} (q : demand C u.1 ≤ u.2.val) (i : Fin (demand C x)) :
      (x,a i) ≠ u := by
    intro z
    rw [← z] at q
    exact i.isLt.not_ge q
  have t := add_spares x hx h (fun i => g (.inr i))
    (fun _ _ w => Sum.inr.inj (ig w)) (fun _ _ => sep _ _) a
    (fun _ _ q => Fin.ext (congrArg (@Fin.val k) q)) (fun i j => ok (high j) i)
    (fun i j => ok (slack j) i)
  rw [Fintype.card_fin] at t
  exact t

lemma pool_after {j : γ → Slot k} (h : Enough e X v) (ig : Function.Injective g)
    (sep : ∀ i l, g i ≠ e l)
    (child : ∀ l, ∃ m, j m = e l) (here : ∀ i, ∃ m, j m = g i)
    (bal : ∀ x ∈ X, bag w x + bag (Prod.fst ∘ g) x = bag v x) :
    Enough j X w := by
  intro x hx δ _ a ia av
  have t := add_spares x hx h g ig sep a ia
    (fun i l => by obtain ⟨m,s⟩ := child l;rw [← s];exact av i m)
    (fun i l => by obtain ⟨m,s⟩ := here l;rw [← s];exact av i m)
  rw [← bal x hx] at t
  exact Nat.le_of_add_le_add_right t

lemma realize (ht : T.labels.Nodup) (p : OnlyPairs F) {e : Jobs F k T → Slot k}
    (h : Matching T F k e) : ∃ R : Rows k, Good T F R ∧ Enough e T.leaves (out T R) := by
  induction T with
  | tip x =>
    refine ⟨fun _ _ => true,Good.tip p _ _,?_⟩
    intro z hz α _ a ia _
    obtain rfl : z = x := by simpa using hz
    have eq (R : Rows k) (i : Fin k) : out (.tip z) R i = z := rfl
    have t := Fintype.card_le_of_injective a ia
    simpa [bag,count_sum,eq] using t
  | fork U V a b =>
    obtain ⟨hu,hv,_⟩ := nodup.mp ht
    obtain ⟨l,hl,el⟩ := a hu h.first
    obtain ⟨r,hr,er⟩ := b hv h.second
    let t : Job (crossing U V F) k → Slot k := fun j => e (.inl j)
    have it : Function.Injective t := fun _ _ w => Sum.inl.inj (h.inj w)
    have sep (i) (j : Jobs F k U ⊕ Jobs F k V) : t i ≠ e (.inr j) := by
      intro w
      cases h.inj w
    have legal : Legal U V (Prod.fst ∘ t) := ⟨fun j => h.valid (.inl (.inl j)),
      fun i => (h.valid (.inl (.inr i))).1⟩
    have slack (i) : demand (crossing U V F) (t (.inr i)).1 ≤ (t (.inr i)).2.val :=
      (h.valid (.inl (.inr i))).2
    have bound := (rank_fork.mp h.ranks).1
    have lfit := capacity_of bound el it (fun i j => sep i (.inl j))
      (fun j => (h.valid (.inr (.inl j))).2) slack
    have rfit := capacity_of bound er it (fun i j => sep i (.inr j))
      (fun j => (h.valid (.inr (.inr j))).2) slack
    obtain ⟨R,m,u,v⟩ := arrange ht p bound legal hl hr lfit rfit
    have root (i) : ∃ m, e m = t i := ⟨.inl i,rfl⟩
    have left := pool_after el it (fun i j => sep i (.inl j))
      (fun j => ⟨.inr (.inl j),rfl⟩) root u
    have right := pool_after er it (fun i j => sep i (.inr j))
      (fun j => ⟨.inr (.inr j),rfl⟩) root v
    refine ⟨R,m,fun x hx => ?_⟩
    rw [fork_leaves] at hx
    rcases mem_union.mp hx with hx|hx
    · exact left x hx
    exact right x hx

end
end Pairs

end ExplicitCover
