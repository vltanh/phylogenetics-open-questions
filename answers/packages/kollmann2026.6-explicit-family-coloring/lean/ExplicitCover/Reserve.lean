module

public import ExplicitCover.Boundary
import Mathlib.Combinatorics.Hall.Finite

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset
namespace Pairs

variable {U V T : Tree} {F : Family} {m : Finset ℕ → Bool} {k : ℕ}
    {r z : Fin k → ℕ} {d : ℕ → ℕ}

lemma move_subset {α : Type} [Fintype α] (p q : α → Prop)
    (bound : Nat.card {i // p i} ≤ Nat.card {i // q i}) :
    ∃ e : Equiv.Perm α, ∀ i, p i → q (e i) := by
  classical
  obtain ⟨f⟩ : Nonempty ({i // p i} ↪ {i // q i}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card] using bound)
  obtain ⟨e,h⟩ := extend_inj (γ := {i // ¬ p i}) (fun i => (f i).val)
    (Subtype.val_injective.comp f.injective)
    (by rw [← Fintype.card_sum,Fintype.card_congr (Equiv.sumCompl p)])
  refine ⟨(Equiv.sumCompl p).symm.trans e,fun i hi => ?_⟩
  let j : {i // p i} := ⟨i,hi⟩
  change q (e ((Equiv.sumCompl p).symm ((Equiv.sumCompl p) (.inl j))))
  rw [Equiv.symm_apply_apply,h]
  exact (f j).property

lemma permute_for {W : Finset (Fin k)} (live : ∀ i, r i ∈ T.leaves)
    (win : ∀ i, z i ∈ T.leaves → r i = z i)
    (cap : ∀ x ∈ T.leaves, d x ≤ bag z x)
    (counts : ∀ x, Nat.card {i : Fin k // r i = x ∧ i ∈ W} ≤ d x) :
    ∃ e : Equiv.Perm (Fin k), (∀ i, r (e i) = r i) ∧ ∀ i ∈ W, z (e i) = r i := by
  classical
  have part (x : ℕ) :
      ∃ e : Equiv.Perm {i // r i = x}, ∀ i, i.val ∈ W → z (e i).val = x := by
    by_cases hx : x ∈ T.leaves
    · apply move_subset (fun i : {i // r i = x} => i.val ∈ W) (fun i => z i.val = x)
      rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)]
      refine (counts x).trans ((cap x hx).trans ?_)
      let f (i : {i // z i = x}) : {j : {i // r i = x} // z j.val = x} :=
        ⟨⟨i.val,(win _ (i.property.symm ▸ hx)).trans i.property⟩,i.property⟩
      exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext
        (congrArg (fun j => j.val.val) h))
    refine ⟨Equiv.refl _,fun i _ => ?_⟩
    exact (hx (i.property ▸ live i.val)).elim
  choose e he using part
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e,fun i hi => he (r i) ⟨i,rfl⟩ hi⟩

lemma roster_live (p : roster F m d T r) : ∀ i, r i ∈ T.leaves := by
  induction T generalizing r with
  | tip x =>
    intro i
    rw [show r i = x from p i]
    exact mem_singleton_self _
  | fork U V l w =>
    obtain ⟨a,b,_,u,v,c,_⟩ := p
    intro i
    rw [fork_leaves]
    rcases c i with e|e
    · rw [e]; exact mem_union_left _ (l u i)
    rw [e]; exact mem_union_right _ (w v i)

lemma reindex_table (p : table F m z T r) (e : Equiv.Perm (Fin k)) :
    table F m (z ∘ e) T (r ∘ e) := by
  induction T generalizing r with
  | tip x => exact fun i => p (e i)
  | fork U V l w =>
    obtain ⟨a,b,u,v,c,h⟩ := p
    refine ⟨_,_,l u,w v,fun i => c (e i),?_⟩
    intro A hA
    obtain ⟨i,x,y⟩ := h A hA
    refine ⟨e.symm i,?_⟩
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact ⟨x,y⟩

lemma child_wins {a b : Fin k → ℕ} (dis : Disjoint U.leaves V.leaves)
    (win : ∀ i, z i ∈ (fork U V).leaves → r i = z i)
    (pick : ∀ i, r i = a i ∨ r i = b i)
    (l : ∀ i, a i ∈ U.leaves) (w : ∀ i, b i ∈ V.leaves) :
    (∀ i, z i ∈ U.leaves → a i = z i) ∧ (∀ i, z i ∈ V.leaves → b i = z i) := by
  simp only [fork_leaves,mem_union] at win
  constructor
  · intro i h
    have e := win i (.inl h)
    exact ((pick i).resolve_right (fun t => separated dis h (w i) (e.symm.trans t))).symm.trans e
  intro i h
  have e := win i (.inr h)
  exact ((pick i).resolve_left (fun t => separated dis (l i) h (t.symm.trans e))).symm.trans e

lemma roster_of_table (ht : T.labels.Nodup) (hp : OnlyPairs F)
    (p : table F m z T r) (win : ∀ i, z i ∈ T.leaves → r i = z i) :
    roster F m (bag z) T r := by
  induction T generalizing r with
  | tip x => exact p
  | fork U V l w =>
    obtain ⟨hu,hv,dis⟩ := Tree.nodup.mp ht
    obtain ⟨a,b,ta,tb,pick,hit⟩ := p
    obtain ⟨wa,wb⟩ := child_wins dis win pick (Proof.table_states _ hu F hp m k z a ta)
      (Proof.table_states _ hv F hp m k z b tb)
    refine ⟨a,b,univ.filter (fun i => r i = z i),l hu ta wa,w hv tb wb,pick,?_,?_⟩
    · intro A h
      obtain ⟨i,e,t⟩ := hit A h
      exact ⟨i,e,fun f => mem_filter.mpr ⟨mem_univ _,win i ((mem_filter.mp h).2.1 (t f))⟩⟩
    intro x
    apply count_le (fun i => r i = x ∧ i ∈ univ.filter (fun j => r j = z j)) (fun i => z i = x)
    exact fun _ h => (mem_filter.mp h.2).2.symm.trans h.1

lemma table_of_roster (ht : T.labels.Nodup) (p : roster F m d T r)
    (win : ∀ i, z i ∈ T.leaves → r i = z i) (cap : ∀ x ∈ T.leaves, d x ≤ bag z x) :
    table F m z T r := by
  induction T generalizing r z with
  | tip x => exact p
  | fork U V l w =>
    obtain ⟨hu,hv,dis⟩ := Tree.nodup.mp ht
    have pos := roster_live p
    obtain ⟨a,b,W,pa,pb,pick,hit,counts⟩ := p
    obtain ⟨e,keep,move⟩ := permute_for pos win cap counts
    have ok (i) (h : (z ∘ e) i ∈ (fork U V).leaves) : r i = (z ∘ e) i :=
      (keep i).symm.trans (win _ h)
    obtain ⟨wa,wb⟩ := child_wins dis ok pick (roster_live pa) (roster_live pb)
    have q : table F m (z ∘ e) (fork U V) r := by
      refine ⟨a,b,l hu pa wa ?_,w hv pb wb ?_,pick,?_⟩
      · intro x hx
        rw [bag_comp]
        exact cap _ (by rw [fork_leaves];exact mem_union_left _ hx)
      · intro x hx
        rw [bag_comp]
        exact cap _ (by rw [fork_leaves];exact mem_union_right _ hx)
      intro A h
      obtain ⟨i,rfl,j⟩ := hit A h
      refine ⟨i,rfl,fun t => ?_⟩
      rw [Function.comp_apply,move i (j t),mem_insert,mem_singleton]
      exact pick i
    have qr := reindex_table q e.symm
    have same : r ∘ e.symm = r := funext fun i => by
      simpa using (keep (e.symm i)).symm
    rwa [same,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at qr

end Pairs

/-- `thm:reserve` Per-fork requests for the same final winner share a common pool. -/
theorem Proof.reserve (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (m : Finset ℕ → Bool) (k : ℕ) :
    Requests T F id m k ↔ ∃ (d : ℕ → ℕ) (r : Fin k → ℕ),
      Pairs.roster F m d T r ∧ ∀ x ∈ T.leaves, d x ≤ Nat.card {i // r i = x} := by
  rw [Proof.table T ht F hf hp m k]
  constructor
  · rintro ⟨z,_,p⟩
    exact ⟨_,z,Pairs.roster_of_table ht hp p (fun _ _ => rfl),fun _ _ => le_rfl⟩
  rintro ⟨d,r,plan,cap⟩
  exact ⟨r,Pairs.roster_live plan,Pairs.table_of_roster ht plan (fun _ _ => rfl) cap⟩

/-- `lem:double` Rounding one endpoint of each pair preserves both local capacity bounds. -/
theorem Proof.double {α : Type} (C S : Finset α) (sub : S ⊆ C) (p : α → ℚ)
    (loss : α → Bool) (range : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    (round : ∀ i ∈ C, (loss i = true → 1 ≤ 2 * p i) ∧
      (loss i = false → 2 * p i ≤ 1))
    (k m d g f : ℚ) (deg : m = C.card) (free : 0 ≤ f)
    (space : g + f + m ≤ k) (survival : (∑ i ∈ S, (1 - p i)) ≤ d) :
    let u := 2 * f + (∑ i ∈ C, (2 * p i - if loss i then 1 else 0))
    0 ≤ u ∧ 2 * g + u + m ≤ 2 * k ∧
      ((S.filter fun i => loss i = false).card : ℚ) ≤ 2 * d := by
  dsimp only
  have bounds (i) (hi : i ∈ C) :
      0 ≤ 2 * p i - (if loss i then 1 else 0) ∧
      2 * p i - (if loss i then 1 else 0) ≤ 1 := by
    obtain ⟨lo,up⟩ := range i hi
    obtain ⟨a,b⟩ := round i hi
    cases h : loss i
    · simp only [Bool.false_eq_true,↓reduceIte,sub_zero]
      exact ⟨by linarith,b h⟩
    simp only [↓reduceIte]
    exact ⟨by linarith [a h],by linarith⟩
  have low := sum_nonneg (s := C) (fun i hi => (bounds i hi).1)
  have high := sum_le_sum (s := C) (fun i hi => (bounds i hi).2)
  simp only [sum_const,nsmul_eq_mul,mul_one] at high
  refine ⟨by linarith,by linarith,?_⟩
  calc
    _ = ∑ i ∈ S, (if loss i = false then (1:ℚ) else 0) := by
      rw [← sum_filter];simp
    _ ≤ ∑ i ∈ S, 2 * (1 - p i) := by
      apply sum_le_sum
      intro i hi
      split
      · next h => linarith [(round i (sub hi)).2 h]
      linarith [(range i (sub hi)).2]
    _ ≤ 2 * d := by rw [← mul_sum];linarith

/-- `lem:integral` A fractional assignment of unit jobs to eligible slots gives a matching. -/
theorem Proof.integral {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (slots : ι → Finset β) (w : ι → β → ℚ) (pos : ∀ i j, 0 ≤ w i j)
    (allowed : ∀ i j, j ∉ slots i → w i j = 0)
    (jobs : ∀ i, ∑ j, w i j = 1) (space : ∀ j, ∑ i, w i j ≤ 1) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ slots i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' slots).mp
  intro s
  have h : (s.card : ℚ) ≤ (s.biUnion slots).card := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s.biUnion slots, w i j := by
        convert (sum_congr (s₁ := s) rfl (g := fun _ => (1:ℚ)) (fun i hi => ?_)).symm using 1
        · simp
        rw [← jobs i]
        exact sum_subset (subset_univ _) (fun j _ hj =>
          allowed i j (fun e => hj (mem_biUnion.mpr ⟨i,hi,e⟩)))
      _ = ∑ j ∈ s.biUnion slots, ∑ i ∈ s, w i j := sum_comm
      _ ≤ ∑ _j ∈ s.biUnion slots, (1:ℚ) := by
        apply sum_le_sum
        intro j _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => pos i j)).trans (space j)
      _ = _ := by simp
  exact_mod_cast h

end ExplicitCover
