module
public import InsertionRadius.Cert
@[expose] public noncomputable section
namespace InsertionRadius
open Finset
variable {α β γ : Type} [DecidableEq α] [DecidableEq β]
omit [DecidableEq β] in
theorem bound_union (B : Finset β) (S : β → Finset α) (d : ℕ)
    (h : ∀ b ∈ B, (S b).card ≤ d) : (B.biUnion S).card ≤ B.card*d :=
  card_biUnion_le.trans ((sum_le_card_nsmul B _ d h).trans_eq (smul_eq_mul ..))

theorem sample_bucket (K : α → Finset β) (b d : ℕ) (F : Finset α)
    (bound : ∀ t ∈ F, (K t).card ≤ b) :
    ∃ S ⊆ F, S.card ≤ treeBound b d ∧ represents K d F S := by
  induction d generalizing F with
  | zero =>
    rcases F.eq_empty_or_nonempty with e|⟨a,ha⟩
    · exact ⟨∅,empty_subset _,by simp [e,represents]⟩
    refine ⟨{a},singleton_subset_iff.mpr ha,by simp [treeBound],?_⟩
    intro t _ q h
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact ⟨a,mem_singleton_self _,by simp [eq]⟩
  | succ d ih =>
    rcases F.eq_empty_or_nonempty with e|⟨a,ha⟩
    · exact ⟨∅,empty_subset _,by simp [e,represents]⟩
    let R := fun x => F.filter fun v => x ∉ K v
    choose S sub len hit using fun x => ih (R x) (fun t h => bound t (mem_filter.mp h).1)
    refine ⟨insert a ((K a).biUnion S),insert_subset ha ?_,?_,?_⟩
    · intro t ht
      obtain ⟨x,_,h⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp (sub x h)).1
    · have w := (bound_union (K a) S _ (fun x _ => len x)).trans
        (Nat.mul_le_mul_right _ (bound _ ha))
      rw [tree_step]
      exact (card_insert_le ..).trans (by omega)
    intro t ht q hq
    by_cases ok : K a ∩ q ⊆ K t
    · exact ⟨a,mem_insert_self ..,ok⟩
    obtain ⟨x,h,miss⟩ := not_subset.mp ok
    obtain ⟨xa,xq⟩ := mem_inter.mp h
    have small : (q.erase x).card ≤ d := by rw [card_erase_of_mem xq];omega
    obtain ⟨v,hv,p⟩ := hit x t (mem_filter.mpr ⟨ht,miss⟩) _ small
    refine ⟨v,mem_insert_of_mem (mem_biUnion.mpr ⟨x,xa,hv⟩),?_⟩
    intro y hy
    obtain ⟨m,n⟩ := mem_inter.mp hy
    have ne : y ≠ x := fun e => (mem_filter.mp (sub x hv)).2 (e ▸ m)
    exact p (mem_inter.mpr ⟨m,mem_erase.mpr ⟨ne,n⟩⟩)

theorem representative (F : Finset α) {δ : Type} [DecidableEq δ] (profile : α → δ)
    (K : α → Finset β) (q : γ → Finset β) (accept : α → γ → Prop) (b d : ℕ)
    (bk : ∀ t ∈ F, (K t).card ≤ b) (dq : ∀ x, (q x).card ≤ d)
    (transfer : ∀ x, ∀ s ∈ F, ∀ t ∈ F, profile s = profile t →
      K s ∩ q x ⊆ K t → accept s x → accept t x) :
    ∃ S ⊆ F, S.card ≤ (F.image profile).card * treeBound b d ∧ sufficient F S accept := by
  let R := fun c => F.filter fun a => profile a = c
  choose S sub size hit using fun c => sample_bucket K b d (R c)
    (fun t h => bk t (mem_filter.mp h).1)
  have incl : (F.image profile).biUnion S ⊆ F := by
    intro a ha
    obtain ⟨c,_,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp (sub c h)).1
  refine ⟨_,incl,bound_union _ S _ (fun c _ => size c),fun x => ⟨?_,fun h a ha => h a (incl ha)⟩⟩
  intro h t ht
  obtain ⟨s,hs,p⟩ := hit (profile t) t (mem_filter.mpr ⟨ht,rfl⟩) (q x) (dq x)
  obtain ⟨m,e⟩ := mem_filter.mp (sub _ hs)
  exact transfer x s m t ht e p (h s (mem_biUnion.mpr ⟨_,mem_image_of_mem _ ht,hs⟩))

end InsertionRadius
