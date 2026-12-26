module
public import ExcessFlow.Rate
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

theorem transversal {I B : Type} [DecidableEq I] [DecidableEq B]
    (path : I → Finset B) (top : I → B) (rank : I → ℕ)
    (home : ∀ i, top i ∈ path i)
    (meet : ∀ i j, rank j ≤ rank i → ∀ b ∈ path i, b ∈ path j → top i ∈ path j)
    (pool : Finset I) :
    ∃ f : Finset I, f ⊆ pool ∧ (∀ i ∈ f, ∀ j ∈ f, i ≠ j → Disjoint (path i) (path j)) ∧
      ∀ i ∈ pool, ∃ j ∈ f, top j ∈ path i := by
  induction pool using Finset.strongInductionOn with
  | _ p ih =>
    by_cases h : p.Nonempty
    · obtain ⟨x,hx,r⟩ := exists_max_image p rank h
      let rest := p.filter (fun i => top x ∉ path i)
      have sub : rest ⊆ p := filter_subset _ _
      have out : x ∉ rest := by simp [rest,home]
      have strict := (ssubset_iff_of_subset sub).mpr ⟨x,hx,out⟩
      obtain ⟨f,u,v,w⟩ := ih rest strict
      have away (i : I) (hi : i ∈ f) : Disjoint (path x) (path i) := by
        apply disjoint_left.mpr
        intro b m n
        exact (mem_filter.mp (u hi)).2 (meet x i (r i (sub (u hi))) b m n)
      refine ⟨insert x f,insert_subset hx (Subset.trans u sub),?_,?_⟩
      · intro i hi j hj e
        rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
        · exact (e rfl).elim
        · exact away _ b
        · exact (away _ a).symm
        · exact v _ a _ b e
      intro i hi
      by_cases a : top x ∈ path i
      · exact ⟨x,mem_insert_self _ _,a⟩
      obtain ⟨j,hj,k⟩ := w i (mem_filter.mpr ⟨hi,a⟩)
      exact ⟨j,mem_insert_of_mem hj,k⟩
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅,by simp⟩

theorem hit_cost {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (bags : B → Finset P) (t c s : Finset P) (a : Least bags t c s)
    (hit : Finset B)
    (sep : ∀ x ∈ c, ∀ y ∈ t, y ∉ c → ¬ Relation.ReflTransGen
      (fun u v => ∃ b ∉ hit, u ∈ bags b ∧ v ∈ bags b) x y) :
    cost bags s ≤ hit.card := by
  classical
  let arc (u v : P) := ∃ b ∉ hit, u ∈ bags b ∧ v ∈ bags b
  let chosen := univ.filter fun y => ∃ x ∈ c, Relation.ReflTransGen arc x y
  have eq : chosen ∩ t = c := by
    ext y
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_inter.mp h
      obtain ⟨x,hx,p⟩ := (mem_filter.mp h1).2
      by_contra n
      exact sep x hx y h2 n p
    intro h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,y,h,Relation.ReflTransGen.refl⟩,
      (mem_inter.mp (show y ∈ s ∩ t by rw [a.agrees]; exact h)).2⟩
  apply (a.optimal _ eq).trans
  calc
    _ ≤ ∑ b : B, if b ∈ hit then 1 else 0 := by
      apply sum_le_sum
      intro b _
      by_cases e : b ∈ hit
      · simp [e,mixed]
        split <;> omega
      rw [ite_eq_right e]
      unfold mixed
      split
      · next z =>
        obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := z
        obtain ⟨j,k⟩ := mem_inter.mp hu
        obtain ⟨x,hx,p⟩ := (mem_filter.mp k).2
        obtain ⟨l,n⟩ := mem_sdiff.mp hv
        exact (n (mem_filter.mpr ⟨mem_univ _,x,hx,p.tail ⟨b,e,j,l⟩⟩)).elim
      exact le_rfl
    _ = _ := by simp

theorem port_charge {I B P : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    [DecidableEq P] [Fintype P] (bags : B → Finset P) (t c s : Finset P)
    (a : Least bags t c s) (path : I → Finset B) (top : I → B) (rank : I → ℕ)
    (home : ∀ i, top i ∈ path i)
    (meet : ∀ i j, rank j ≤ rank i → ∀ b ∈ path i, b ∈ path j → top i ∈ path j)
    (pool : Finset I)
    (sep : ∀ hit : Finset B, (∀ i ∈ pool, ∃ b ∈ hit, b ∈ path i) →
      ∀ x ∈ c, ∀ y ∈ t, y ∉ c → ¬ Relation.ReflTransGen
        (fun u v => ∃ b ∉ hit, u ∈ bags b ∧ v ∈ bags b) x y)
    (mass : ℝ) (cap : ∀ f ⊆ pool,
      (∀ i ∈ f, ∀ j ∈ f, i ≠ j → Disjoint (path i) (path j)) →
      (f.card : ℝ) ≤ 2*mass) : (cost bags s : ℝ) ≤ 2*mass := by
  obtain ⟨f,u,v,w⟩ := transversal path top rank home meet pool
  have g : cost bags s ≤ f.card := by
    apply (hit_cost bags t c s a (f.image top) (sep _ ?_)).trans card_image_le
    intro i hi
    obtain ⟨j,hj,p⟩ := w _ hi
    exact ⟨_,mem_image_of_mem _ hj,p⟩
  exact le_trans (by exact_mod_cast g) (cap f u v)

theorem two_sides {K : Type} [DecidableEq K] (s : Finset K) (x y : K)
    [Decidable (cuts s x y)] (w : ℝ) :
    (if x ∈ s ∧ y ∉ s then w else 0) + (if y ∈ s ∧ x ∉ s then w else 0) =
    if cuts s x y then w else 0 := by
  split_ifs <;> simp_all [cuts]
  grind

end ExcessFlow
