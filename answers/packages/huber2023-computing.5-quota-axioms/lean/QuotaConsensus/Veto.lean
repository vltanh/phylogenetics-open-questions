module

public import QuotaConsensus.Anonymous
public import QuotaConsensus.Intersections

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable {W : Families ι} {R : Rule α ι}

theorem Compatible.inter {F G : System α} (hf : Compatible F) (hg : Compatible G) :
    Compatible (F ∩ G) where
  valid a ha := hf.valid a (mem_inter.mp ha).1
  root := mem_inter.mpr ⟨hf.root, hg.root⟩
  tips x := mem_inter.mpr ⟨hf.tips x, hg.tips x⟩
  stems a ha hn := mem_inter.mpr
    ⟨hf.stems a (mem_inter.mp ha).1 hn, hg.stems a (mem_inter.mp ha).2 hn⟩
  pairs _ ha _ hb := hf.pairs _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1
  triples _ ha _ hb _ hc :=
    hf.triples _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1 _ (mem_inter.mp hc).1

omit [Fintype α] in
theorem votes_meet (P Q : Profile α ι) (a : SP α) :
    votes (meet P Q) a = votes P a ∩ votes Q a := by
  ext i
  simp [mem_votes, meet]

theorem from_veto {S T : Finset ι} (hs : S.Nonempty) (sub : S ⊆ T) :
    Admissible (veto S T) := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨subset_univ _, fun _ _ ha hb => ⟨i, ha hi, hb hi⟩,
    fun _ _ _ ha hb hc => ⟨i, ha (sub hi), hb (sub hi), hc (sub hi)⟩,
    fun _ _ ha h => sub.trans (Subset.trans ha h)⟩

theorem veto_commutes {S T : Finset ι} (rep : Represents R (veto S T)) : Commuting R := by
  intro P Q hp hq
  ext a
  rw [rep (meet P Q) (fun i => (hp i).inter (hq i)), mem_inter, rep P hp, rep Q hq, votes_meet]
  simp only [veto, subset_inter_iff]
  tauto

theorem meet_law (size : 3 ≤ Fintype.card α) (rep : Represents R W) (h : Commuting R)
    (b : Bool) (A B : Finset ι) : W b (A ∩ B) ↔ W b A ∧ W b B := by
  obtain ⟨a, va, hk, any⟩ := Tests.realise (ι := ι) size b
  obtain ⟨P, hp, hv⟩ := any A
  obtain ⟨Q, hq, hw⟩ := any B
  have eq : a ∈ R (meet P Q) ↔ a ∈ R P ∧ a ∈ R Q := by rw [h _ _ hp hq, mem_inter]
  rw [rep (meet P Q) (fun i => (hp i).inter (hq i)), rep P hp, rep Q hq,
    votes_meet, hk, hv, hw] at eq
  simpa only [and_iff_right va] using eq

theorem veto_set (hw : Admissible W) (b : Bool)
    (h : ∀ A B, W b (A ∩ B) ↔ W b A ∧ W b B) :
    ∃ S : Finset ι, S.Nonempty ∧ W b S ∧ ∀ A, W b A ↔ S ⊆ A := by
  let U := univ.filter (W b)
  have ex : U.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, hw.whole b⟩⟩
  obtain ⟨S, hs, minS⟩ := exists_min_image U card ex
  have win := (mem_filter.mp hs).2
  obtain ⟨i, hi, _⟩ := hw.meet win win
  refine ⟨S, ⟨i, hi⟩, win, fun A => ⟨fun ha => ?_, fun sub => ?_⟩⟩
  · have h' := (h S A).mpr ⟨win, ha⟩
    have le := minS (S ∩ A) (mem_filter.mpr ⟨mem_univ _, h'⟩)
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left le)
  · exact ((h S A).mp (by rwa [inter_eq_left.mpr sub])).2

theorem veto_characterization (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ∧ Commuting R ↔
      ∃ S T : Finset ι, S.Nonempty ∧ S ⊆ T ∧ Represents R (veto S T) := by
  constructor
  · rintro ⟨h, comm⟩
    obtain ⟨U, ⟨hu, rep⟩, _⟩ := (representation size R).mp h
    obtain ⟨S, hs, _, hS⟩ := veto_set hu false (meet_law size rep comm false)
    obtain ⟨T, _, ht, hT⟩ := veto_set hu true (meet_law size rep comm true)
    have eq : U = veto S T := by
      funext b A
      cases b
      · exact propext (hS A)
      · exact propext (hT A)
    exact ⟨S, T, hs, (hS T).mp (hu.ordinary ht), eq ▸ rep⟩
  · rintro ⟨S, T, hs, sub, rep⟩
    exact ⟨sufficient rep (from_veto hs sub), veto_commutes rep⟩

theorem veto_whole {S T : Finset ι} (hs : S.Nonempty) (sub : S ⊆ T)
    (sym : SymmetricVotes (veto S T)) : S = univ ∧ T = univ := by
  obtain ⟨i, hi⟩ := hs
  have hsu : S = univ := by
    refine eq_univ_of_forall fun j => ?_
    by_contra hj
    let A := insert j (S.erase i)
    have hcard : S.card = A.card := by
      have hje : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
      rw [show A = insert j (S.erase i) by rfl, card_insert_of_notMem hje,
        card_erase_of_mem hi, Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)]
    have hA : S ⊆ A := sym false S A hcard (Subset.refl _)
    have hn : i ≠ j := fun eq => hj (eq ▸ hi)
    exact (notMem_erase i S) ((mem_insert.mp (hA hi)).resolve_left hn)
  exact ⟨hsu, Subset.antisymm (subset_univ _) (hsu ▸ sub)⟩

theorem strict_of_veto (rep : Represents R (veto univ univ)) [Nonempty ι] : Strict R := by
  intro P hp a
  rw [rep P hp a]
  simp only [veto, ite_self]
  constructor
  · exact fun h i => (mem_votes _ _ _).mp (h.2 (mem_univ i))
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(hp i).valid _ (h i), fun j _ => (mem_votes _ _ _).mpr (h j)⟩

theorem represents_strict [Nonempty ι] (h : Strict R) : Represents R (veto univ univ) := by
  intro P hp a
  rw [h P hp a]
  simp only [veto, ite_self]
  constructor
  · intro hall
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(hp i).valid _ (hall i), fun j _ => (mem_votes _ _ _).mpr (hall j)⟩
  · exact fun h i => (mem_votes _ _ _).mp (h.2 (mem_univ i))

theorem strict_characterization [Nonempty ι] (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ∧ Anonymous R ∧ Commuting R ↔ Strict R := by
  constructor
  · rintro ⟨hp, h, hc⟩
    obtain ⟨S, T, hs, sub, rep⟩ := (veto_characterization size R).mp ⟨hp, hc⟩
    obtain ⟨rfl, rfl⟩ := veto_whole hs sub ((anonymity_iff size rep).mp h)
    exact strict_of_veto rep
  · intro h
    have hp := (veto_characterization size R).mpr
      ⟨univ, univ, univ_nonempty, Subset.refl _, represents_strict h⟩
    refine ⟨hp.1, ?_, hp.2⟩
    intro P hP σ
    ext a
    rw [h P hP, h (P ∘ σ) (fun i => hP (σ i))]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

end QuotaConsensus
