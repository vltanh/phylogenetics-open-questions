module

public import LongEdgeParsimony.Forced

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {M q b : ℕ}

def residue (P : Padding M q) (d : ℕ) (i : Fin q) : Fin q :=
  ⟨((i.val+2)*d)%q, Nat.mod_lt _ P.qPositive⟩

def track (P : Padding M q) (d : ℕ) : List (Signed M) :=
  List.ofFn fun i => (P.marker (residue P d i), true)

theorem pad_word (P : Padding M q) (d : ℕ) :
    PadWord P d = ((P.left,true) :: track P d) ++ [(P.right,true)] := rfl

structure GoodPad (P : Padding M q) : Prop where
  injective : Function.Injective P.marker
  distinct : P.left ≠ P.right
  left_ne : ∀ i, P.left ≠ P.marker i
  right_ne : ∀ i, P.right ≠ P.marker i

theorem pad_nodup (P : Padding M q) (d : ℕ)
    (h : ((PadWord P d).map Prod.fst).Nodup) :
    GoodPad P ∧ Function.Surjective (residue P d) := by
  rw [pad_word, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at h
  have hf : Function.Injective (P.marker ∘ residue P d) := by
    simpa [track, List.nodup_ofFn, Function.comp_def] using h.1.2
  have hs := Finite.surjective_of_injective hf.of_comp
  refine ⟨⟨hf.of_comp_right hs, ?_, ?_, ?_⟩, hs⟩
  · exact h.2.2 _ (by simp) _ (by simp)
  · intro i
    obtain ⟨j, rfl⟩ := hs i
    intro he
    apply h.1.1
    simp only [track, List.map_ofFn, List.mem_ofFn]
    exact ⟨j, he.symm⟩
  · intro i
    obtain ⟨j, rfl⟩ := hs i
    refine Ne.symm (h.2.2 _ (List.mem_cons.mpr (.inr ?_)) _ (by simp))
    simp only [track, List.map_ofFn, List.mem_ofFn]
    exact ⟨j, rfl⟩

theorem pad_card (P : Padding M q) (h : GoodPad P) :
    (PadEnds P).card = 2 * (q+1) := by
  have hi : Function.Injective (fun p : Fin q × Bool => (P.marker p.1, p.2)) := by
    rintro ⟨i,a⟩ ⟨j,c⟩ he
    simp [h.injective.eq_iff] at he
    simp [he]
  have hd : Disjoint
      ((univ : Finset (Fin q × Bool)).image fun p => (P.marker p.1, p.2))
      {(P.left,false), (P.right,true)} := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hm with he | he
    · exact h.left_ne _ (congrArg Prod.fst he.symm)
    · exact h.right_ne _ (congrArg Prod.fst (mem_singleton.mp he).symm)
  rw [PadEnds, card_union_of_disjoint hd, card_image_of_injective _ hi]
  simp
  omega

theorem chain_first {M : ℕ} (p : List (Signed M)) (a b : Signed M) (s : List (Signed M)) :
    Joint a b ∈ chain (p ++ a :: b :: s) :=
  chain_mono_right _ _ (by simp [chain])

theorem chain_out {M : ℕ} (p : List (Signed M)) (a b : Signed M) (ha : a ∈ p) :
    ∃ f ∈ chain (p ++ [b]), (a.1,!a.2) ∈ f := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  rw [List.append_assoc, List.cons_append]
  cases v with
  | nil => exact ⟨_, chain_first u a b [], by simp [Joint]⟩
  | cons c t => exact ⟨_, chain_first u a c (t++[b]), by simp [Joint]⟩

theorem chain_in {M : ℕ} (p : List (Signed M)) (a b : Signed M) (ha : a ∈ p) :
    ∃ f ∈ chain (b :: p), (a.1,a.2) ∈ f := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  clear ha
  induction u generalizing b with
  | nil => exact ⟨Joint b a, by simp [chain], by simp [Joint]⟩
  | cons c u ih =>
    obtain ⟨f,hf,ha⟩ := ih c
    exact ⟨f, by rw [List.cons_append,chain]; exact mem_insert_of_mem hf, ha⟩

theorem in_track (P : Padding M q) (d : ℕ)
    (hs : Function.Surjective (residue P d)) (i : Fin q) :
    (P.marker i, true) ∈ track P d := by
  obtain ⟨j, rfl⟩ := hs i
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem pad_covers (P : Padding M q) (d : ℕ)
    (hs : Function.Surjective (residue P d)) (e : Extremity M) (he : e ∈ PadEnds P) :
    ∃ f ∈ chain (PadWord P d), e ∈ f := by
  rw [pad_word]
  rcases mem_union.mp he with h | h
  · obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp h
    cases a with
    | false =>
      exact chain_out _ (P.marker i,true) _ (List.mem_cons_of_mem _ (in_track P d hs i))
    | true =>
      rw [List.cons_append]
      exact chain_in _ (P.marker i,true) _ (List.mem_append_left _ (in_track P d hs i))
  · rcases mem_insert.mp h with h | h
    · subst e
      exact chain_out _ (P.left,true) _ List.mem_cons_self
    · rw [mem_singleton.mp h,List.cons_append]
      exact chain_in _ (P.right,true) _ (by simp)

theorem pad_chain (P : Padding M q) (d : ℕ) (g : Genome M) (s : List (Signed M))
    (hg : g.val = s ++ PadWord P d) (f : Adjacency M) (hf : f ∈ Adj g)
    (he : (PadEnds P ∩ f).Nonempty) :
    f ∈ chain (PadWord P d) := by
  have h := g.property.1
  rw [hg,List.map_append, List.nodup_append] at h
  obtain ⟨e,he⟩ := he
  obtain ⟨he,hf'⟩ := mem_inter.mp he
  obtain ⟨j,hj,hej⟩ := pad_covers P d (pad_nodup P d h.2.1).2 e he
  have hj' : j ∈ Adj g := by
    rw [adj_circle,hg,circle]
    exact mem_union_left _ (chain_mono_right _ _ hj)
  rwa [adjacent_unique g hf hj' hf' hej]

end LongEdgeParsimonyProof
