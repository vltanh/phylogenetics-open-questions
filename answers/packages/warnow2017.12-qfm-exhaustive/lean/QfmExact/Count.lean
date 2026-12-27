module

public import QfmExact.Pairs

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

def tally (i : Input) (f : Quartet → ℕ) :=
  (i.quartets.map (fun p => p.2 * f p.1)).sum

def Same (i j : Input) := i.taxa = j.taxa ∧ ∀ f, tally i f = tally j f

theorem tally_test (i : Input) (f : Quartet → Bool) :
    tally i (fun q => if f q then 1 else 0) =
      ((i.quartets.filter fun p => f p.1).map Prod.snd).sum := by
  unfold tally
  induction i.quartets with
  | nil => rfl
  | cons p rest ih => by_cases h : f p.1 <;> simp [h] at ih ⊢ <;> exact ih

theorem Same.count (h : Same i j) (q : Quartet) :
    i.multiplicity q = j.multiplicity q := by
  have hh := h.2 (fun z => if z == q then 1 else 0)
  rw [tally_test _ (fun z => z == q),tally_test _ (fun z => z == q)] at hh
  exact hh

theorem Same.sat (h : Same i j) (A : Side) : i.satisfied A = j.satisfied A := by
  let f (q : Quartet) := decide ((A ∩ q.support) ∈ q.pairs)
  exact (tally_test i f).symm.trans ((h.2 _).trans (tally_test j f))

theorem Same.vio (h : Same i j) (A : Side) : i.violated A = j.violated A := by
  let f (q : Quartet) := decide ((A ∩ q.support).card = 2) &&
    !(decide ((A ∩ q.support) ∈ q.pairs))
  exact (tally_test i f).symm.trans ((h.2 _).trans (tally_test j f))

theorem Same.score (h : Same i j) (A : Side) : i.score A = j.score A := by
  simp only [Input.score,h.sat,h.vio]

theorem tally_restrict (i : Input) (A : Side) (d : ℕ) (f : Quartet → ℕ) :
    tally (i.restrict A d) f =
      tally i (fun q => if (q.support \ A).card ≤ 1 then f (renamed A d q) else 0) := by
  unfold tally Input.restrict
  simp only
  induction i.quartets with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : (p.1.support \ A).card ≤ 1
    · simp only [List.filterMap_cons,h,ite_true,List.map_cons,List.sum_cons,ih]
      rfl
    simp [h,ih]

theorem Same.restrict (h : Same i j) (A : Side) (d : ℕ) :
    Same (i.restrict A d) (j.restrict A d) := by
  refine ⟨rfl,fun f => ?_⟩
  rw [tally_restrict,tally_restrict,h.2]

theorem tally_tree (t : Tree) (m : ℕ → ℕ) (f : Quartet → ℕ) :
    tally (Input.ofTree t m) f =
      ∑ W ∈ t.taxa.powersetCard 4, (W.prod m) * f (treeQuartet t W) := by
  unfold tally Input.ofTree
  simp only [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

private theorem decompose (s : A ⊆ X) (f : Side → ℕ) :
    (∑ W ∈ X.powersetCard 4, if (W \ A).card ≤ 1 then f W else 0) =
      (∑ W ∈ A.powersetCard 4, f W) +
      ∑ b ∈ X \ A, ∑ V ∈ A.powersetCard 3, f (insert b V) := by
  let inside := A.powersetCard 4
  let outside := ((X.powersetCard 4).filter fun W => (W \ A).card = 1)
  have e : ((X.powersetCard 4).filter fun W => (W \ A).card ≤ 1) = inside ∪ outside := by
    ext W
    simp only [inside,outside,mem_filter,mem_powersetCard,mem_union]
    have h : (W \ A).card = 0 ↔ W ⊆ A := by rw [card_eq_zero,sdiff_eq_empty_iff_subset]
    have k : W ⊆ A → W ⊆ X := fun p => Subset.trans p s
    grind
  have dis : Disjoint inside outside := by
    refine disjoint_left.mpr ?_
    intro W hw h
    have q := (mem_powersetCard.mp hw).1
    have g := (mem_filter.mp h).2
    rw [sdiff_eq_empty_iff_subset.mpr q, card_empty] at g
    contradiction
  rw [← sum_filter,e,sum_union dis]
  congr 1
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => insert p.1 p.2)
  · rintro ⟨b,V⟩ hp
    obtain ⟨hb,hv⟩ := mem_product.mp hp
    obtain ⟨bx,ba⟩ := mem_sdiff.mp hb
    obtain ⟨v,sz⟩ := mem_powersetCard.mp hv
    have ne : b ∉ V := fun h => ba (v h)
    have k : insert b V \ A = {b} := by
      ext i
      have h : i ∈ V → i ∈ A := fun t => v t
      simp
      grind
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset bx (Subset.trans v s),
      by rw [card_insert_of_notMem ne,sz]⟩, by rw [k,card_singleton]⟩
  · rintro ⟨b,V⟩ hp ⟨c,U⟩ hq he
    simp only [mem_product,mem_sdiff,mem_powersetCard] at hp hq
    change insert b V = insert c U at he
    have k : b ∈ insert c U := by rw [← he]; simp
    have z : b = c := (mem_insert.mp k).resolve_right (fun h => hp.1.2 (hq.2.1 h))
    subst c
    have j := congrArg (fun W : Side => W.erase b) he
    have nb : b ∉ V := fun h => hp.1.2 (hp.2.1 h)
    have nu : b ∉ U := fun h => hp.1.2 (hq.2.1 h)
    simpa [erase_insert nb,erase_insert nu] using j
  · intro W hw
    obtain ⟨hc,nn⟩ := mem_filter.mp hw
    obtain ⟨wx,sz⟩ := mem_powersetCard.mp hc
    obtain ⟨b,he⟩ := card_eq_one.mp nn
    have hb := mem_sdiff.mp (show b ∈ W \ A from he.symm ▸ mem_singleton_self b)
    have h : W.erase b ⊆ A := by
      intro i hi
      obtain ⟨ne,k⟩ := mem_erase.mp hi
      by_contra ha
      exact ne (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨k,ha⟩))
    exact ⟨(b,W.erase b),mem_product.mpr ⟨mem_sdiff.mpr ⟨wx hb.1,hb.2⟩,
      mem_powersetCard.mpr ⟨h,by rw [card_erase_of_mem hb.1,sz]⟩⟩,insert_erase hb.1⟩
  · intros; rfl

private theorem decompose_child (hd : d ∉ A) (f : Side → ℕ) :
    (∑ W ∈ (insert d A).powersetCard 4, f W) =
    (∑ W ∈ A.powersetCard 4, f W) + ∑ V ∈ A.powersetCard 3, f (insert d V) := by
  have e : insert d A \ A = {d} := by ext i; simp; grind
  have h := decompose (subset_insert d A) f
  rw [e,sum_singleton] at h
  rw [← h]
  refine sum_congr rfl ?_
  intro W hw
  have s : W \ A ⊆ {d} := by
    rw [← e]
    exact sdiff_subset_sdiff (mem_powersetCard.mp hw).1 Subset.rfl
  have c : (W \ A).card ≤ 1 := by simpa using card_le_card s
  simp [c]

private theorem rename_id (d : ℕ) (s : W ⊆ A) : W.image (rename A d) = W :=
  (image_congr (g := id) fun _ h => by simp [rename,s h]).trans image_id

private theorem prod_child (hd : d ∉ A) (s : W ⊆ A) :
    W.prod (childMass X A m d) = W.prod m := by
  apply prod_congr rfl
  intro i hi
  have h : i ≠ d := fun e => hd (e ▸ s hi)
  simp [childMass,h]

theorem projected_tally {u : Tree} (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A)
    (hu : u.taxa = insert d A) (he : u.splits = projected (insert d A) t.splits) :
    Same ((Input.ofTree t m).restrict A d)
         (Input.ofTree u (childMass t.taxa A m d)) := by
  refine ⟨hu.symm,fun f => ?_⟩
  rw [tally_restrict,tally_tree,tally_tree,hu]
  have dd := (mem_sdiff.mp hd).2
  let F (W : Side) := W.prod m * f (treeQuartet u (W.image (rename A d)))
  trans ∑ W ∈ t.taxa.powersetCard 4, if (W \ A).card ≤ 1 then F W else 0
  · refine sum_congr rfl ?_
    intro W hw
    obtain ⟨hs,sz⟩ := mem_powersetCard.mp hw
    simp only [show (treeQuartet t W).support = W from rfl]
    split
    next h => rw [treeRename ha hd he hs sz h]
    next => rw [mul_zero]
  rw [decompose (side_sub ha),decompose_child dd]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl ?_
    intro W hw
    have sub := (mem_powersetCard.mp hw).1
    unfold F
    rw [rename_id _ sub,prod_child dd sub]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro V hv
  have sub := (mem_powersetCard.mp hv).1
  have v : d ∉ V := fun k => dd (sub k)
  rw [prod_insert v,prod_child dd sub]
  simp only [childMass,ite_true,mul_assoc,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro b hb
  have nb := (mem_sdiff.mp hb).2
  have h : b ∉ V := fun k => nb (sub k)
  simp [F,prod_insert h,image_insert,rename_id d sub,rename,nb,mul_assoc]

theorem tree_supports (tree : Tree) (mass : ℕ → ℕ) :
    ProductSupports (Input.ofTree tree mass) mass := by
  intro f
  exact tally_tree tree mass (fun q => f q.support)

theorem arbitrary_supports (input : Input) (m : ℕ → ℕ)
    (side : Side) (outside : ℕ) (sub : side ⊆ input.taxa) (fresh : outside ∉ side)
    (prod : ProductSupports input m) :
    ProductSupports (input.restrict side outside) (childMass input.taxa side m outside) := by
  intro f
  have e : tally (input.restrict side outside) (fun q => f q.support) =
      ∑ W ∈ input.taxa.powersetCard 4,
      W.prod m * (if (W \ side).card ≤ 1 then f (W.image (rename side outside)) else 0) := by
    rw [tally_restrict]
    exact prod (fun W => if (W \ side).card ≤ 1 then f (W.image (rename side outside)) else 0)
  change tally (input.restrict side outside) (fun q => f q.support) =
    ∑ W ∈ (insert outside side).powersetCard 4, W.prod (childMass input.taxa side m outside) * f W
  rw [e]
  let F (W : Side) := W.prod m * f (W.image (rename side outside))
  trans ∑ W ∈ input.taxa.powersetCard 4, if (W \ side).card ≤ 1 then F W else 0
  · refine sum_congr rfl ?_
    intro W hw
    split
    next => rfl
    next => rw [mul_zero]
  rw [decompose sub,decompose_child fresh]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl ?_
    intro W hw
    have sub := (mem_powersetCard.mp hw).1
    unfold F
    rw [rename_id _ sub,prod_child fresh sub]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro V hv
  have sub := (mem_powersetCard.mp hv).1
  have v : outside ∉ V := fun k => fresh (sub k)
  rw [prod_insert v,prod_child fresh sub]
  simp only [childMass,ite_true,mul_assoc,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro b hb
  have nb := (mem_sdiff.mp hb).2
  have h : b ∉ V := fun k => nb (sub k)
  simp [F,prod_insert h,image_insert,rename_id outside sub,rename,nb,mul_assoc]

theorem contraction (t : Tree) (m : ℕ → ℕ) (A : Side) (d : ℕ)
    (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A) (size : 2 ≤ A.card) :
    ∃ u : Tree, u.taxa = insert d A ∧ u.splits = projected (insert d A) t.splits ∧
      Same ((Input.ofTree t m).restrict A d) (Input.ofTree u (childMass t.taxa A m d)) := by
  have k : 2 ≤ (insert d A).card := le_trans size (card_le_card (subset_insert _ _))
  obtain ⟨u,hu,he⟩ := Tree.induced (insert_sub ha hd) k
  exact ⟨u,hu,he,projected_tally ha hd hu he⟩

end QfmExact
