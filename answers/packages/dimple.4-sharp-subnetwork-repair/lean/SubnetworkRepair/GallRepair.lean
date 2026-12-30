module

public import SubnetworkRepair.Gall
public import SubnetworkRepair.Weights

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

lemma gall_compatible {I L : Type*} [Fintype I] [DecidableEq L]
    (schedule : I → Finset L) (allowed : L → Prop)
    (g : Candidates L allowed) (i : I) (q : Required L allowed)
    (hi : i ∈ gallCoverage schedule q) :
    gallProject i ((gallMerger schedule allowed).record g i) q = gallTrinet g q :=
  gall_projection g.val (schedule i) q.val.labels (mem_filter.mp hi).2

lemma gall_separation {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop) (active : Finset I)
    (a b : Candidates L allowed) (hne : a ≠ b)
    (_ : (gallMerger schedule allowed).guide a = (gallMerger schedule allowed).guide b) :
    ∃ q : Required L allowed, gallCoverage schedule q ∩ active ⊆
      differing active ((gallMerger schedule allowed).record a)
        ((gallMerger schedule allowed).record b) := by
  have sep : ∃ q, gallTrinet a q ≠ gallTrinet b q := by
    by_contra h
    exact hne (gall_encoding allowed a b (fun q => by_contradiction (fun hn => h ⟨q,hn⟩)))
  obtain ⟨q,hq⟩ := sep
  exact ⟨q,trinet_disagreement_propagates active (gallCoverage schedule)
    (gallMerger schedule allowed).record gallTrinet gallProject
    (gall_compatible schedule allowed) a b q hq⟩

lemma gall_witness {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    (schedule : I → Finset L) (allowed : L → Prop) (active : Finset I)
    (q : Required L allowed) :
    ∃ a b : Candidates L allowed, a ≠ b ∧
      (gallMerger schedule allowed).guide a = (gallMerger schedule allowed).guide b ∧
      differing active ((gallMerger schedule allowed).record a)
        ((gallMerger schedule allowed).record b) = gallCoverage schedule q ∩ active := by
  obtain ⟨a,b,hab,ha,hb,h⟩ := gall_swap q.val
  refine ⟨⟨a,by rw [ha]; exact q.property⟩,⟨b,by rw [hb]; exact q.property⟩,
    fun eq => hab (congrArg Subtype.val eq),rfl,?_⟩
  ext i
  simp only [gallMerger,differing,gallCoverage,mem_filter,mem_univ,mem_inter,h]
  tauto

theorem gall_distance {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (d : ℕ)
    (lower : ∀ q : Required L allowed, d ≤ (gallCoverage schedule q ∩ active).card)
    (attains : ∃ q : Required L allowed, (gallCoverage schedule q ∩ active).card = d) :
    (∀ a b : Candidates L allowed, a ≠ b →
      d ≤ (differing active ((gallMerger schedule allowed).record a)
        ((gallMerger schedule allowed).record b)).card) ∧
      ∃ a b : Candidates L allowed, a ≠ b ∧
        (differing active ((gallMerger schedule allowed).record a)
          ((gallMerger schedule allowed).record b)).card = d := by
  obtain ⟨h,a,b,hab,_,eq⟩ := exact_minimum_hamming active (gallCoverage schedule)
    (gallMerger schedule allowed).record (gallMerger schedule allowed).guide d lower attains
    (gall_separation schedule allowed active) (gall_witness schedule allowed active)
  exact ⟨fun m n hmn => h m n hmn rfl, a,b,hab,eq⟩

lemma gall_reserve {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (w : I → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (noSplit : ∀ q : Required L allowed, ¬ ∃ side ⊆ gallCoverage schedule q ∩ active,
      weightOn w side ≤ B ∧ weightOn w ((gallCoverage schedule q ∩ active) \ side) ≤ B) :
    (gallMerger schedule allowed).reserves active w B := by
  intro n r _
  left
  obtain ⟨q,he⟩ := triple_at n.val.hybrid
  let t : Required L allowed := ⟨q,by rw [he]; exact n.property⟩
  have sub : gallCoverage schedule t ∩ active ⊆
      (gallMerger schedule allowed).support n r ∩ active := by
    intro i hi
    obtain ⟨hc,ha⟩ := mem_inter.mp hi
    have hs : q.labels ⊆ schedule i := (mem_filter.mp hc).2
    simp only [Triple.labels,insert_subset_iff,singleton_subset_iff] at hs
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he ▸ hs.1,
      q.x,hs.2.1,fun h => q.hx (he.trans h.symm)⟩,ha⟩
  have h := weights_mono nonnegative sub
  refine lt_of_not_ge fun hn => noSplit t ?_
  exact ⟨∅,empty_subset _,(weights_mono nonnegative (empty_subset _)).trans hn,
    (weights_mono nonnegative sdiff_subset).trans (h.trans hn)⟩

theorem gall_uniform {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (w : I → ℝ) (score : Candidates L allowed → ℝ)
    (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    (gallMerger schedule allowed).uniform active w score B ↔
      ∀ q : Required L allowed, ¬ ∃ side ⊆ gallCoverage schedule q ∩ active,
        weightOn w side ≤ B ∧ weightOn w ((gallCoverage schedule q ∩ active) \ side) ≤ B := by
  rw [uniform_repair _ _ _ _ _ nonnegative]
  constructor
  · rintro ⟨_,sep⟩ q ⟨J,hJ,h1,h2⟩
    obtain ⟨a,b,hab,hg,h⟩ := gall_witness schedule allowed active q
    apply sep a b hab hg
    rw [h]
    exact ⟨J,hJ,h1,h2⟩
  · intro ns
    refine ⟨gall_reserve schedule allowed active w B nonnegative ns,?_⟩
    rintro a b hab hg ⟨J,_,ha,hb⟩
    obtain ⟨q,h⟩ := gall_separation schedule allowed active a b hab hg
    obtain ⟨ea,eb⟩ := mixed_cost nonnegative ha hb
    exact ns q (split_of_conflict nonnegative h ea eb)

theorem gall_repair {I L : Type*} [Fintype I] [DecidableEq I] [LinearOrder L]
    [Nonempty (Triple L)] (schedule : I → Finset L) (allowed : L → Prop)
    (active : Finset I) (w : I → ℝ) (score : Candidates L allowed → ℝ)
    (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (noSplit : ∀ q : Required L allowed, ¬ ∃ side ⊆ gallCoverage schedule q ∩ active,
      weightOn w side ≤ B ∧ weightOn w ((gallCoverage schedule q ∩ active) \ side) ≤ B)
    (truth : Candidates L allowed) (observed : I → GallRecord L)
    (errors : errorCost active w ((gallMerger schedule allowed).record truth) observed ≤ B) :
    ∀ m : Candidates L allowed,
      ((gallMerger schedule allowed).winner active w score observed () m ↔ m = truth) ∧
      ((∀ q, weightOn w (gallCoverage schedule q ∩ active) <
        2 * voteMass active (gallCoverage schedule) (fun i t => gallProject i (observed i) t)
          w q (gallTrinet m q)) ↔ m = truth ∧ ∀ i, m.val.view (schedule i) =
            truth.val.view (schedule i)) := by
  have uniform := (gall_uniform schedule allowed active w score B nonnegative).mpr noSplit
  have votes := weighted_repair active (gallCoverage schedule) (gallMerger schedule allowed).record
    gallTrinet gallProject (gallMerger schedule allowed).guide (gall_compatible schedule allowed)
    (fun a b _ => gall_encoding allowed a b) truth observed w B nonnegative errors noSplit
  intro m
  exact ⟨uniform truth observed (fun _ => trivial) errors m,
    fun h => (votes m).mp ⟨rfl,h⟩,fun h => ((votes m).mpr h).2⟩

end SubnetworkRepairProof
