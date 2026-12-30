module
public import CrossingDeletion.Stretch
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


theorem cheaper {z : Pair → ℕ} (coord : ∀ p, z (proj K p) = src K (z p)) :
    (missing s (F.image (proj K)) z).card ≤ (missing (expand s M K) F z).card := by
  apply card_le_card_of_injOn (fun i => pack K i 0)
  · intro i hi
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr (expand_mem.mpr ?_),?_⟩
    · rw [zero_src,(run_code i (K := K) (j := 0) (by omega)).2]
      exact ⟨List.mem_toFinset.mp ha,width_pos ..⟩
    intro h
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    exact hn (mem_image.mpr ⟨_,mem_image_of_mem _ hp,by rw [coord,e,zero_src]⟩)
  intro x _ y _ e
  simpa only [zero_src] using congrArg (src K) e

theorem survives {z : Pair → ℕ} (h : (missing (expand s M K) F z).card ≤ K)
    (hi : i ∈ s.pos) (hm : tag M i ≠ none) (coord : ∀ p, z (proj K p) = src K (z p)) :
    i ∈ (F.image (proj K)).image z := by
  by_contra bad
  have pick : ∀ x ∈ range (K+1), pack K i x ∈ missing (expand s M K) F z := by
    intro x hx
    obtain ⟨a,b⟩ := run_code i (mem_range.mp hx)
    refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr (expand_mem.mpr ?_),?_⟩
    · rw [a,b]
      have w : (tag M i).isSome = true := by cases e : tag M i <;> simp_all
      simpa [hi,width,w] using mem_range.mp hx
    intro h
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    exact bad (mem_image.mpr ⟨_,mem_image_of_mem _ hp,by rw [coord,e,a]⟩)
  have sz : (range (K+1)).card ≤ (missing (expand s M K) F z).card := by
    apply card_le_card_of_injOn (pack K i)
    · exact fun _ h => pick _ h
    intro x _ y _ e
    exact Nat.add_left_cancel e
  rw [card_range] at sz
  omega

theorem proj_chain (h : Realizes (expand s M K) (expand t N K) F ka kb)
    (inj : ∀ i j z, tag M i = some z → tag M j = some z → i = j)
    (back : ∀ i j z, tag N i = some z → tag N j = some z → i = j) :
    Chain (F.image (proj K)) := by
  have eq {p q} (hp : p ∈ F) (hq : q ∈ F) :
      src K p.1 = src K q.1 ↔ src K p.2 = src K q.2 := by
    have a := expand_letter.mp (h.letters _ hp)
    have b := expand_letter.mp (h.letters _ hq)
    rcases a with ⟨a,c,_⟩|⟨z,a,c⟩ <;> rcases b with ⟨b,d,_⟩|⟨w,b,d⟩
    · have x := plain (h.active _ hp).1 a
      have y := plain (h.active _ hq).1 b
      have u := plain (h.active _ hp).2 c
      have v := plain (h.active _ hq).2 d
      constructor
      · intro e
        have ee : p.1 = q.1 := x.trans ((congrArg (fun i => pack K i 0) e).trans y.symm)
        rw [h.order.inj hp hq (.inl ee)]
      intro e
      have ee : p.2 = q.2 := u.trans ((congrArg (fun i => pack K i 0) e).trans v.symm)
      rw [h.order.inj hp hq (.inr ee)]
    · grind
    · grind
    constructor
    · intro e
      rw [e,b] at a
      exact back _ _ _ c (d.trans a)
    intro e
    rw [e,d] at c
    exact inj _ _ _ a (b.trans c)
  intro u hu v hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  exact ⟨fun e => lt_of_le_of_ne
    (Nat.div_le_div_right ((h.order _ hp _ hq).mp (earlier_src e)).le)
    (mt (eq hp hq).mpr e.ne),fun e => lt_of_le_of_ne
    (Nat.div_le_div_right ((h.order _ hp _ hq).mpr (earlier_src e)).le)
    (mt (eq hp hq).mp e.ne)⟩

end CrossingDeletion
