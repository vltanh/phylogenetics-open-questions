module

public import FixedTreeParsimony.Separate
public import FixedTreeParsimony.Clocks
public import FixedTreeParsimony.Budget

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- `lem:graft` -/
theorem temporal_graft {n : ℕ} (hn : 2 ≤ n) (target : Tree) (ht : onTaxa target n) :
    ∃ g : Augmentation, g.valid (paddedCaterpillar n) (n - 1) ∧
      g.transfers.card = n - 1 ∧ g.isSwitching g.takeTransfers ∧
      Subdivision (addDummyBackbone n target) g.vertices
        g.takeTransfers g.root g.labels := by
  obtain ⟨d,s,rfl,p⟩ := Graft.draw target ht.1 (a := 0) (by
    rw [←List.mem_toFinset,ht.2,mem_range]; omega)
  rw [ht.2] at p
  have h := Graft.legal p hn
  exact ⟨_,h,by rw [Graft.instanceNet,n_transfers,Graft.thickness],
    Augmentation.take h,Graft.displays p hn⟩

/-- `thm:ordinary` -/
theorem single_block_reduction {n : ℕ} (hn : 2 ≤ n)
    (data : Alignment) (threshold : ℕ) :
    TreeDecision n data threshold ↔
      AugmentationDecision (paddedCaterpillar n) (n - 1) (pad n data) threshold := by
  constructor
  · intro h
    obtain ⟨p,hp,hc⟩ := anchored_parcel (by omega) h
    obtain ⟨g,hg,_,ha,hs⟩ := temporal_graft hn p.shape hp
    exact dummy_upper p hp hc hg ha hs
  · rintro ⟨g,hg,a,ha,hs⟩
    exact switching_lower (by omega) cater_labels hg ha hs

/-- `lem:star` -/
theorem three_component_cost (left right moved : Bool → ℕ) (threshold : ℕ) :
    threeComponentCost left right moved ≤ threshold ↔
    ∃ b x y z : Bool,
      left x + right y + moved z +
      (if x = b then 0 else 1) + (if y = b then 0 else 1) +
      (if z = b then 0 else 1) ≤ threshold := by
  have pick (b : Bool) (f : Bool → ℕ) :
      ∃ x, attachCost f b = f x + (if x = b then 0 else 1) := by
    simp [attachCost,eq_comm (a := false) (b := b),eq_comm (a := true) (b := b)]
    omega
  have bound (b x : Bool) (f : Bool → ℕ) :
      attachCost f b ≤ f x + (if x = b then 0 else 1) := by
    cases x <;> cases b <;> simp [attachCost]
  have h : threeComponentCost left right moved ≤ threshold ↔
      ∃ b, attachCost left b + attachCost right b + attachCost moved b ≤ threshold := by
    simp [threeComponentCost,min_le_iff]
  rw [h]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨x,hx⟩ := pick b left
    obtain ⟨y,hy⟩ := pick b right
    obtain ⟨z,hz⟩ := pick b moved
    exact ⟨b,x,y,z,by omega⟩
  · rintro ⟨b,x,y,z,hb⟩
    have hx := bound b x left
    have hy := bound b y right
    have hz := bound b z moved
    exact ⟨b,by omega⟩

/-- `lem:screen` -/
theorem wiring_screen {T : Tree} {B : ℕ} (g : Augmentation)
    (hg : g.relaxed T B) :
    ∃ D : Edge → Bool, count T (mass D) ≤ B ∧ ∀ c m, Feasible g c m →
      ∃ σ, Match T c σ ∧ count T (debit D σ) ≤ m := by
  exact screening hg

/-- `lem:encoding` -/
theorem encoding_size (n : ℕ) (E : Edges) :
    onTaxa (Cut.base n) (6*n+1) ∧
    (Cut.data n E).length = n * Cut.weight n E + 2 * E.length := by
  exact ⟨Cut.base_labels n,Cut.length_data n E⟩

/-- `lem:pendant` -/
theorem cut_certificate (n : ℕ) (E : Edges) (f : Site) :
    ∃ g : Augmentation, g.valid (Cut.base n) n ∧ g.pendant ∧ g.transfers.card = n ∧
      g.isSwitching g.takeTransfers ∧ ∃ m, m + Cut.cutSize E f ≤ Cut.cap n E ∧
        FitsBlock g.takeTransfers g.vertices g.labels (Cut.data n E) m := by
  exact ⟨_, Cut.legal f n, Cut.pendant n f, by rw [Cut.witness,n_transfers,card_range],
    Augmentation.take (Cut.legal f n), Cut.cut_upper n E f⟩

/-- `lem:floor` -/
theorem cut_floor {n : ℕ} (E : Edges) (hE : Cut.inside n E) (g : Augmentation)
    (hg : g.relaxed (Cut.base n) n) (fee : Site → ℕ)
    (hf : ∀ c, Feasible g c (fee c)) :
    ∃ f : Site, Cut.cap n E ≤ ((Cut.data n E).map fee).sum + Cut.cutSize E f := by
  by_cases h : ((Cut.data n E).map fee).sum ≤ Cut.cap n E
  · obtain ⟨f,hh⟩ := Cut.cut_lower hE hg hf
      (k := Cut.cap n E - ((Cut.data n E).map fee).sum) (by omega)
    exact ⟨f,by omega⟩
  exact ⟨fun _ => false,by omega⟩

/-- `thm:choice` -/
theorem partition_cut {n : ℕ} (E : Edges) (hE : Cut.inside n E)
    (k : ℕ) (hk : k ≤ E.length) (A : Augmentation → Prop)
    (narrow : ∀ g : Augmentation, g.valid (Cut.base n) n → g.pendant → A g)
    (wide : ∀ g, A g → g.relaxed (Cut.base n) n)
    (R : Fin (Cut.data n E).length → Fin (Cut.data n E).length → Prop) :
    (∃ f : Site, k ≤ Cut.cutSize E f) ↔
      ChoiceDecision A (Cut.data n E) (Cut.cap n E - k) R := by
  constructor
  case mpr =>
    intro h
    obtain ⟨g,hg,fee,hf,hm⟩ := partition_min wide h
    obtain ⟨f,hc⟩ := cut_floor E hE g hg fee hf
    have hu := hk.trans (Cut.margin_bound n E)
    exact ⟨f,by omega⟩
  rintro ⟨f,hf⟩
  obtain ⟨g,hg,hp,_,ha,m,hm,σ,hσ,hs⟩ := cut_certificate n E f
  exact ⟨_,narrow g hg hp,fun _ => g.takeTransfers,σ,fun _ => ha,fun _ _ _ => rfl,hσ,
    hs.trans (by omega)⟩

/-- `cor:cut` -/
theorem fixed_tree_cut {n : ℕ} (E : Edges) (hE : Cut.inside n E)
    (k : ℕ) (hk : k ≤ E.length) :
    ((∃ f : Site, k ≤ Cut.cutSize E f) ↔
      PartitionDecision (Cut.base n) n (Cut.data n E) (Cut.cap n E - k) Eq) ∧
    ((∃ f : Site, k ≤ Cut.cutSize E f) ↔
      AugmentationDecision (Cut.base n) n (Cut.data n E) (Cut.cap n E - k)) := by
  have h := partition_cut E hE k hk (fun g => g.valid (Cut.base n) n)
    (fun _ hg _ => hg) (fun _ hg => Augmentation.relax hg)
  exact ⟨h Eq,(h (fun _ _ => True)).trans all_block⟩

/-- `cor:rows` -/
theorem distinct_cut {n : ℕ} (hn : 0 < n) (E : Edges) (hE : Cut.inside n E)
    (k : ℕ) (hk : k ≤ E.length) (A : Augmentation → Prop)
    (narrow : ∀ g : Augmentation, g.valid (Cut.base n) n → g.pendant → A g)
    (wide : ∀ g, A g → g.relaxed (Cut.base n) n)
    (R : Fin (Cut.separated n E).length → Fin (Cut.separated n E).length → Prop) :
    (∀ x < 6*n+1, ∀ y < 6*n+1, x ≠ y → ∃ c ∈ Cut.separated n E, c x ≠ c y) ∧
    ((∃ f : Site, k ≤ Cut.cutSize E f) ↔
      ChoiceDecision A (Cut.separated n E) (Cut.cap n E - k + (6*n+1)) R) := by
  refine ⟨?_,?_,Cut.singleton_recover hn hE hk wide⟩
  · intro x hx y _ hxy
    exact ⟨Cut.singletonSite x,List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_range.mpr hx,rfl⟩),by simp [Cut.singletonSite,hxy]⟩
  · rintro ⟨f,hf⟩
    exact Cut.narrow narrow (Cut.super_fit hf n)

/-- `lem:bands` -/
theorem clock_bands {α : Type} (S : Finset α) (eq lt : α → α → Prop) (N : ℕ)
    (depth : α → ℕ) (hd : ∀ v, depth v ≤ N) (ha : ∀ u v, lt u v → depth u < depth v)
    (hp : ∀ u v, eq u v → u ∈ S ∨ v ∈ S) :
    (∃ τ, clockCompatible τ eq lt) ↔ ∃ b, bandsCompatible S b eq lt := by
  exact ⟨fun ⟨_,h⟩ => Clocks.compress S h,fun ⟨_,h⟩ => Clocks.expand hd ha hp h⟩

/-- `lem:billing` -/
theorem arc_factorization (T : Tree) (B : ℕ) (data : Alignment) (k : ℕ)
    (R : Fin data.length → Fin data.length → Prop) :
    PartitionDecision T B data k R ↔
    ∃ g : Augmentation, g.valid T B ∧ ArcDecision g data k R := by
  constructor
  · rintro ⟨g,hg,a,σ,ha,he,ht,hk⟩
    refine ⟨g,hg,fun i e => e ∈ a i,σ,fun i j h => by dsimp only; rw [he i j h],ht,?_⟩
    rw [toggle_cost hg]
    exact (sum_congr rfl (fun i _ => congrArg (fun x => changes x (σ i))
      (recover_toggle hg (ha i)))).le.trans hk
  · rintro ⟨g,hg,U,σ,hu,hσ,hk⟩
    exact ⟨g,hg,fun i => toggle g (U i),σ,fun _ => switch_toggle hg _,
      fun i j h => congrArg _ (hu i j h),hσ,by rwa [toggle_cost hg] at hk⟩

/-- `lem:messages` -/
theorem message_minimum (blocks : List (Finset ℕ)) (plain : ℕ → ℕ)
    (Q : ℕ → Profile) (k : ℕ) :
    partitionBill blocks plain Q ≤ k ↔
      ∃ fee : Finset ℕ → ℕ, (∀ I, recordBill I plain Q (fee I)) ∧
        (blocks.map fee).sum ≤ k := by
  have scalar (i m : ℕ) : childCost (Q i) ≤ m ↔
      ∃ b x y z, attached (Q i) b x y z ≤ m :=
    three_component_cost (Q i).1 (Q i).2.1 (Q i).2.2 m
  constructor
  · intro h
    have hn (i : ℕ) : ∃ b x y z, attached (Q i) b x y z ≤ childCost (Q i) :=
      (scalar i _).mp le_rfl
    choose b x y z hp using hn
    have he (i : ℕ) : childCost (Q i) = attached (Q i) (b i) (x i) (y i) (z i) :=
      Nat.le_antisymm ((scalar i _).mpr ⟨_,_,_,_,le_rfl⟩) (hp i)
    refine ⟨fun I => blockPrice I plain Q,?_,h⟩
    intro I
    unfold recordBill blockPrice
    rcases le_total (∑ i ∈ I, plain i) (∑ i ∈ I, childCost (Q i)) with h|h
    · exact Or.inl (min_eq_left h)
    exact Or.inr ⟨b,x,y,z,(min_eq_right h).trans (sum_congr rfl (fun i _ => he i))⟩
  · rintro ⟨fee,hf,hk⟩
    refine (List.sum_le_sum (l := blocks) (f := fun I => blockPrice I plain Q)
      (g := fee) ?_).trans hk
    intro I _
    rcases hf I with he|⟨b,x,y,z,he⟩
    · exact (min_le_left _ _).trans_eq he.symm
    · rw [he]
      exact (min_le_right _ _).trans (sum_le_sum fun i _ =>
        (scalar i _).mpr ⟨b i,x i,y i,z i,le_rfl⟩)

/-- `lem:switch` -/
theorem one_transfer_switchings {T : Tree} (g : Augmentation)
    (hg : g.valid T 1) (a : Finset Arc) :
    g.isSwitching a ↔ a = g.vertical ∨ a = g.takeTransfers := by
  constructor
  · intro ha
    by_cases h : ∃ f ∈ g.transfers, f ∈ a
    · obtain ⟨f,hf,h⟩ := h
      have all (d) (hd : d ∈ g.transfers) : d ∈ a :=
        (card_le_one.mp hg.2.1 _ hf _ hd) ▸ h
      right
      rw [←recover_toggle hg ha]
      ext d
      rw [toggle_iff,Augmentation.takeTransfers,mem_union,mem_filter]
      constructor
      · rintro (⟨hd,hp⟩|⟨hd,_⟩)
        · exact Or.inr ⟨hd,fun e he => hp _ he (all _ he)⟩
        · exact Or.inl hd
      · rintro (hd|⟨hd,hp⟩)
        · exact Or.inr ⟨hd,all _ hd⟩
        · exact Or.inl ⟨hd,fun _ he _ => hp _ he⟩
    left
    rw [←recover_toggle hg ha]
    ext d
    rw [toggle_iff]
    constructor
    · rintro (⟨hd,_⟩|⟨hd,h'⟩)
      · exact hd
      · exact (h ⟨_,hd,h'⟩).elim
    · exact fun hd => Or.inl ⟨hd,fun _ he h' => (h ⟨_,he,h'⟩).elim⟩
  · rintro (rfl|rfl)
    · exact Augmentation.noTransfers (Augmentation.relax hg)
    · exact Augmentation.take hg

/-- `lem:budget` -/
theorem quadratic_budget (T : Tree) (B : ℕ) (g : Augmentation)
    (hg : g.valid T B) (hr : g.reduced) :
    g.transfers.card ≤ ((leafLabels T).length - 1) * (2 * ((leafLabels T).length - 1)) := by
  exact Budget.quadratic hg hr

end
end FixedTreeParsimony
