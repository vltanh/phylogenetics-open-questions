module

public import ExplicitCover.LocalSlots

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

structure Matching (T : Tree) (F : Family) (k : ℕ) (e : Jobs F k T → Slot k) : Prop where
  ranks : Ranks F k T
  inj : Function.Injective e
  valid : ∀ j, Allowed F k T j (e j)

def Dense (T : Tree) (R : Rows k) (e : Jobs F k T → Slot k) :=
  ∀ j, bag (out T R) (e j).1 ≤ (e j).2.val

lemma allowed_in (i : Jobs F k T) (p : Slot k) (h : Allowed F k T i p) :
    p.1 ∈ T.leaves := by
  induction T with
  | tip => exact Empty.elim i
  | fork U V l r =>
    rw [fork_leaves]
    rcases i with (A|j)|(a|b)
    · have w : p.1 ∈ (fork U V).leaves := (mem_filter.mp A.property).2.1 h
      rwa [fork_leaves] at w
    · have w : p.1 ∈ (fork U V).leaves := h.1
      rwa [fork_leaves] at w
    · exact mem_union_left _ (l _ h.1)
    exact mem_union_right _ (r _ h.1)

lemma rank_fork :
    Ranks F k (fork U V) ↔ (crossing U V F).card ≤ k ∧ Ranks F k U ∧ Ranks F k V := Iff.rfl

lemma Matching.first {e : Jobs F k (fork U V) → Slot k} (m : Matching (fork U V) F k e) :
    Matching U F k (fun j => e (.inr (.inl j))) :=
  ⟨(rank_fork.mp m.ranks).2.1,fun _ _ h => Sum.inl.inj (Sum.inr.inj (m.inj h)),
    fun j => (m.valid (.inr (.inl j))).1⟩

lemma Matching.second {e : Jobs F k (fork U V) → Slot k} (m : Matching (fork U V) F k e) :
    Matching V F k (fun j => e (.inr (.inr j))) :=
  ⟨(rank_fork.mp m.ranks).2.2,fun _ _ h => Sum.inr.inj (Sum.inr.inj (m.inj h)),
    fun j => (m.valid (.inr (.inr j))).1⟩

lemma sum_inj {α β γ : Type} {f : α → γ} {g : β → γ}
    (a : Function.Injective f) (b : Function.Injective g) (d : ∀ x y, f x ≠ g y) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (a h)
  · exact (d _ _ h).elim
  · exact (d _ _ h.symm).elim
  exact congrArg Sum.inr (b h)

lemma transfer {α : Type} {f : α → Slot k} {l : Jobs F k U → Slot k}
    (h : Matching U F k l) {R : Rows k} (m : Dense U R l)
    (v : Fin k → ℕ) (clear : ∀ x ∈ U.leaves, bag v x = 0)
    (b : ∀ j, (f j).2.val < bag (out U R) (f j).1 + bag v (f j).1) :
    ∀ i j, f i ≠ l j := by
  intro i j he
  have lt := b i
  rw [he,clear _ (allowed_in _ _ (h.valid j)),add_zero] at lt
  exact lt.not_ge (m _)

lemma match_rows (ht : T.labels.Nodup) (p : OnlyPairs F) (R : Rows k) (h : Good T F R) :
    ∃ e : Jobs F k T → Slot k, Matching T F k e ∧ Dense T R e := by
  induction T generalizing R with
  | tip x =>
    exact ⟨Empty.elim,⟨True.intro,fun a => Empty.elim a,fun a => Empty.elim a⟩,fun a => Empty.elim a⟩
  | fork U V a b =>
    obtain ⟨hu,hv,d⟩ := nodup.mp ht
    obtain ⟨l,r,c⟩ := (cross_rows ht p R).mp h
    obtain ⟨u,mu,du⟩ := a hu _ l
    obtain ⟨v,mv,dv⟩ := b hv _ r
    obtain ⟨bound,e,eq⟩ := number_jobs c
    let g := lost U V R ∘ e
    have m : Layout U V (crossing U V F) R e g := ⟨eq,fun _ => rfl⟩
    obtain ⟨f,inj,z,slack,top,lt⟩ := slots_here d (cross_split d p) m
    have ul (j) := allowed_in j _ (mu.valid j)
    have vr (j) := allowed_in j _ (mv.valid j)
    have cl (x) (hx : x ∈ U.leaves) := missing (disjoint_left.mp d hx) (below R true)
    have cr (x) (hx : x ∈ V.leaves) := missing (disjoint_right.mp d hx) (below R false)
    have fu := transfer mu du _ cl lt
    have fv := transfer mv dv _ cr (f := f) (fun j => by rw [add_comm];exact lt j)
    let outSlot : Jobs F k (fork U V) → Slot k := Sum.elim f (Sum.elim u v)
    refine ⟨outSlot,⟨rank_fork.mpr ⟨bound,mu.ranks,mv.ranks⟩,?_,?_⟩,?_⟩
    · apply sum_inj inj
      · apply sum_inj mu.inj mv.inj
        intro i j eq
        exact separated d (ul i) (vr j) (congrArg Prod.fst eq)
      rintro i (j|j)
      · exact fu i j
      exact fv i j
    · rintro ((A|i)|(i|i))
      · exact z.1 A
      · exact ⟨z.2 i,slack i⟩
      · exact ⟨mu.valid i,((Nat.le_add_right ..).trans ((m.capacity d).1 _ (ul i))).trans (du i)⟩
      exact ⟨mv.valid i,((Nat.le_add_right ..).trans ((m.capacity d).2 _ (vr i))).trans (dv i)⟩
    rintro (j|(i|i))
    · exact top j
    · exact ((Nat.le_add_right ..).trans ((m.bal d).1 _ (ul i)).le).trans (du i)
    exact ((Nat.le_add_right ..).trans ((m.bal d).2 _ (vr i)).le).trans (dv i)

end
end Pairs

end ExplicitCover
