module

public import EdgeMuConsensus.PathDefs

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusProof

open EdgeMuConsensusDraft
open Finset
open scoped Classical

open Relation

variable {V X : Type*} (G : PathGraph V X)

lemma tip_ancestor (x : V) (i : X)
    (only : ∀ z, G.child z = ∅ → 0 < G.count z i → z = x)
    (y : V) (hy : 0 < G.count y i) : above G y x := by
  induction y using (measure G.rank).wf.induction with
  | h y ih =>
    rcases (G.child y).eq_empty_or_nonempty with ht | hn
    · rw [only y ht hy]
      exact .refl
    · rw [G.recursion y hn i] at hy
      have ex : ∃ z ∈ G.child y, 0 < G.count z i := by
        by_contra! h
        simp [sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (h z hz)] at hy
      obtain ⟨z,hz,h⟩ := ex
      exact .head hz (ih z (G.below y z hz) h)

lemma step_le (x y : V) (e : y ∈ G.child x) (i : X) : G.count y i ≤ G.count x i := by
  rw [G.recursion x ⟨y,e⟩ i]
  exact single_le_sum (f := fun v => G.count v i) (fun _ _ => Nat.zero_le _) e

lemma on_chain (x : V) : ∃ i, 0 < G.count x i ∧
    ∀ y, 0 < G.count y i → above G y x ∨ above G x y := by
  induction x using (measure G.rank).wf.induction with
  | h x ih =>
    rcases (G.child x).eq_empty_or_nonempty with ht | hn
    · obtain ⟨i,hi,h⟩ := G.labels x ht
      exact ⟨i,hi,fun y hy => Or.inl (tip_ancestor G x i h y hy)⟩
    obtain ⟨z,hz,_,only⟩ := G.treeChild x hn
    obtain ⟨i,hi,h⟩ := ih z (G.below x z hz)
    refine ⟨i,hi.trans_le (step_le G x z hz i),fun y hy => ?_⟩
    rcases h y hy with h1 | h2
    · rcases ReflTransGen.cases_tail h1 with h3 | ⟨w,hw,e⟩
      · subst y
        exact Or.inr (.single hz)
      · rw [only w e] at hw
        exact .inl hw
    · exact .inr (.head hz h2)

lemma along_le (x y : V) (e : above G x y) (i : X) : G.count y i ≤ G.count x i := by
  induction e with
  | refl => exact le_rfl
  | tail _ he ih => exact (step_le G _ _ he i).trans ih

lemma descended (x y : V) (h : above G x y) (hne : x ≠ y)
    (e : G.count x = G.count y) :
    (G.child x).card = 1 ∧ ∃ z ∈ G.child x, above G z y ∧ G.count z = G.count y ∧
      (G.child z).card ≠ 1 := by
  obtain ⟨z,hz,hzy⟩ := (ReflTransGen.cases_head h).resolve_left hne
  have he : G.count z = G.count y := by
    funext i
    exact le_antisymm ((step_le G _ _ hz i).trans (congrFun e i).le) (along_le G _ _ hzy i)
  have one : G.child x = {z} := by
    ext v
    rw [mem_singleton]
    refine ⟨fun hv => ?_, fun h => h.symm ▸ hz⟩
    by_contra hn
    obtain ⟨i,hi,_⟩ := on_chain G v
    have hp : G.count v i ≤ ∑ a ∈ (G.child x).erase z, G.count a i :=
      single_le_sum (f := fun a => G.count a i) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hn,hv⟩)
    have eq := G.recursion x ⟨z,hz⟩ i
    rw [← add_sum_erase _ _ hz, e, he] at eq
    omega
  obtain ⟨q,hq,hcard,_⟩ := G.treeChild x ⟨z,hz⟩
  rw [one,mem_singleton] at hq
  subst q
  exact ⟨by rw [one,card_singleton], z,hz,hzy,he,hcard⟩

lemma same_type (x y : V) (h : above G x y) (e : G.count x = G.count y)
    (tag : (G.child x).card = 1 ↔ (G.child y).card = 1) : x = y := by
  by_contra ne
  obtain ⟨one,z,_,he,eq,non⟩ := descended G x y h ne e
  have hne : z ≠ y := by rintro rfl; exact non (tag.mp one)
  exact non (descended G z y he hne eq).1

theorem tagged_injective {V X : Type*} (G : PathGraph V X) (x y : V)
    (tag : (G.child x).card = 1 ↔ (G.child y).card = 1)
    (e : G.count x = G.count y) : x = y := by
  obtain ⟨i,h,hc⟩ := on_chain G x
  rw [e] at h
  rcases hc y h with h1 | h2
  · exact (same_type G y x h1 e.symm tag.symm).symm
  · exact same_type G x y h2 e tag

end EdgeMuConsensusProof
