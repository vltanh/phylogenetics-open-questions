module
public import BackboneSplits.ProfileDefs
public import BackboneSplits.Score
public import BackboneSplits.Sources

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {V C S f d : Finset α} {a b x : α}
variable {B T : SplitFamily α} {P : Finset (Source α)} {p : Source α}

lemma edge_test_iff (hB : Binary C a B) (hS : S ⊆ C) (hx : x ∉ C) (hb : b ∈ S)
    (hcard : 3 ≤ S.card) (hd : d ∈ BackboneSplits.restrict C S b B) (hf : f ∈ B) :
    edgeTest C S b B f d ↔ f ∈ preimage C S a b x B d := by
  classical
  have ht := rotated_binary hB hS hb hcard
  simp only [BackboneSplits.preimage,mem_filter,hf,true_and]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := binary_nonempty ht hd
    exact (projection_criterion hB hS hx hb hz (binary_sub ht hd hz) (binary_no ht hd) hf).mpr
      (h z hz)
  exact fun h _ hz =>
    (projection_criterion hB hS hx hb hz (binary_sub ht hd hz) (binary_no ht hd) hf).mp h

lemma choices_connected (hB : Binary C a B) (hx : x ∉ C) (P : Finset (Source α))
    (hcon : ∀ (S : Finset α), S ⊆ C → 3 ≤ S.card → ∀ b ∈ S,
      ∀ d ∈ BackboneSplits.restrict C S b B, EdgeConnected B (preimage C S a b x B d)) :
    EdgeConnected B (profileChoices C B P x) := by
  intro e he h
  rcases h with h|⟨f,hf,g,hg,hfe,hge⟩
  · exact h
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨he,?_⟩
  intro q hq hxq hc b hb d hd ha
  have eqn := fun {u : Finset α} (hu : u ∈ B) =>
    edge_test_iff hB inter_subset_left hx hb hc hd hu
  exact (eqn he).mpr (hcon _ inter_subset_left hc b hb d hd e he (.inr
    ⟨_,(eqn hf).mp (hf' q hq hxq hc _ hb _ hd ha),
     _,(eqn hg).mp (hg' q hq hxq hc _ hb _ hd ha),hfe,hge⟩))

lemma attachment_survives (hT : Binary V a T)
    (hat : Attaches T C x f) :
    Attaches (BackboneSplits.restrict V (insert x C) a T) C x f := by
  rw [trace_binary hT]
  obtain ⟨hn,s,hs,t,ht,rfl,he,hxs,hxt⟩ := hat
  have hsub : C ⊆ insert x C := subset_insert x C
  have hc' (u : Finset α) : (u ∩ insert x C) ∩ C = u ∩ C := by
    rw [inter_assoc,inter_eq_right.mpr hsub]
  have hne : (t ∩ C).Nonempty := he.symm ▸ hn
  refine ⟨hn,_,trace_mem.mpr ⟨hn.mono (inter_subset_inter Subset.rfl hsub),s,hs,rfl⟩,
    _,trace_mem.mpr ⟨hne.mono (inter_subset_inter Subset.rfl hsub),t,ht,rfl⟩,hc' s,
    (hc' t).trans he,mem_inter.mpr ⟨hxs,mem_insert_self _ _⟩,fun h => hxt (mem_inter.mp h).1⟩

lemma displayed_choices (hp : ValidProfile V P) (hmem : p ∈ P)
    (ht : Binary V p.anchor T) (hd : Displays V P T) :
    Admissible V p.leaves p.anchor p.tree (profileChoices p.leaves p.tree P) T := by
  obtain ⟨hc,hB⟩ := hp _ hmem
  have htc := hd _ hmem
  refine ⟨ht,htc,?_⟩
  intro x hx
  obtain ⟨hxv,hxc⟩ := mem_sdiff.mp hx
  obtain ⟨f,hf⟩ := attach_exists ht hc hB.1 hB.2.1 hx
  have hfB : f ∈ p.tree := by rw [← htc,trace_binary ht]; exact attach_trace hf
  let U := BackboneSplits.restrict V (insert x p.leaves) p.anchor T
  have hsub := insert_subset hxv hc
  have ha : p.anchor ∈ insert x p.leaves := mem_insert_of_mem hB.1
  have hu : Binary (insert x p.leaves) p.anchor U :=
    rotated_binary ht hsub ha (hB.2.1.trans (card_le_card (subset_insert _ _)))
  have hr : BackboneSplits.restrict (insert x p.leaves) p.leaves p.anchor U = p.tree :=
    (restrict_composes hsub (subset_insert _ _) hB.1 _ _).trans htc
  refine ⟨f,mem_filter.mpr ⟨hfB,?_⟩,hf⟩
  intro q hq hxq hcard b hb d hd' hat
  have hbx : b ∈ insert x (p.leaves ∩ q.leaves) := mem_insert_of_mem hb
  have heq : BackboneSplits.restrict (insert x p.leaves) (insert x (p.leaves ∩ q.leaves)) b U =
      BackboneSplits.restrict q.leaves (insert x (p.leaves ∩ q.leaves)) b q.tree := by
    rw [← hd q hq,restrict_composes (hp _ hq).1 (insert_subset hxq inter_subset_right) hbx]
    exact restrict_composes hsub (insert_subset_insert x inter_subset_left) hbx _ _
  apply (edge_test_iff hB inter_subset_left hxc hb hcard hd' hfB).mpr
  classical
  refine mem_filter.mpr ⟨hfB,U,hu,hr,attachment_survives ht hf,?_⟩
  rwa [heq]

end BackboneSplitsProof
