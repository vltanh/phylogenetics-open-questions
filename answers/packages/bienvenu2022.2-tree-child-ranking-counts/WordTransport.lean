module
public import BlowupShape
public import ModularRecovery

@[expose] public noncomputable section
namespace NetworkRankings
open Finset
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
private theorem lift_word (e : A→B) (l : List B) (h : ∀y∈l,∃ x,e x=y) :
    ∃ k : List A,k.map e=l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons y l ih =>
    obtain ⟨x,rfl⟩ := h y (by simp)
    obtain ⟨k,rfl⟩ := ih (fun u hu => h u (by simp [hu]))
    exact ⟨x::k,rfl⟩

theorem word_count_map (D : B→B→Prop) (e : A→B) (inj : Function.Injective e) (S : Finset A) :
    (words D (S.image e)).card = (words (fun x y=>D (e x) (e y)) S).card := by
  let U := words (fun x y=>D (e x) (e y)) S
  have each (w : List A) : w.map e ∈ words D (S.image e) ↔ w∈U := by
    simp only [U,mem_words,List.pairwise_map,List.nodup_map_iff inj,List.mem_map,mem_image]
    constructor
    · rintro ⟨nd,hm,pair⟩
      refine ⟨nd,fun a => ?_,pair⟩
      specialize hm (e a)
      simpa only [inj.eq_iff,exists_eq_right] using hm
    · rintro ⟨nd,hm,pair⟩
      refine ⟨nd,fun a => ?_,pair⟩
      simp only [hm]
  have eq : words D (S.image e)=U.image (List.map e) := by
    ext l
    constructor
    · intro hl
      obtain ⟨w,rfl⟩ := lift_word e l (fun y hy => by
        obtain ⟨x,_,eq⟩ := mem_image.mp (((mem_words.mp hl).2.1 y).mp hy)
        exact ⟨x,eq⟩)
      exact mem_image.mpr ⟨w,(each w).mp hl,rfl⟩
    · rintro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact (each w).mpr hw
  rw [eq,card_image_of_injective _ (List.map_injective_iff.mpr inj)]

variable [Fintype A]

theorem image_positions (p : ℕ) : (univ.image (position (V:=A) (p:=p))) = chains (full univ p) := by
  ext ⟨i,t⟩
  simp only [mem_image,mem_univ,true_and,mem_chains,full,ite_true]
  constructor
  · rintro ⟨⟨j,k⟩,eq⟩
    have h := (Prod.mk.inj eq).2
    change k.val+1=t at h
    have := k.isLt; omega
  · rintro ⟨pos,le⟩
    exact ⟨(i,⟨t-1,by omega⟩),Prod.ext rfl (by change t-1+1=t; omega)⟩

theorem coded_congruence (p : ℕ) (prime : p.Prime) (large : Fintype.card A≤p)
    (R : A→A→Prop) (irr : ∀i,¬R i i) (label : A≃Fin (Fintype.card A)) :
    (words (codedArc p R label) univ).card ≡ (words R univ).card [MOD p] := by
  have small (i j : A) : codePort R label i j≤p := by
    unfold codePort; split <;> have := (label j).isLt <;> omega
  have h := blowup_congruence p prime (codePort R label) small (by simp [codePort,irr]) univ
  have rel : live (codePort R label)=R := by funext i j; exact propext (code_live _ _ i j)
  rw [rel,←image_positions,word_count_map _ _ position_inj] at h
  exact h

theorem words_bound (R : A→A→Prop) : (words R univ).card ≤ (Fintype.card A).factorial := by
  unfold words
  calc
    _ ≤ _ := card_filter_le _ _
    _ ≤ _ := List.toFinset_card_le _
    _ = _ := by simp [List.length_permutations]

/-- Exact recovery of the unrestricted input count using only linear extensions
of the bounded-degree DAGs over the polynomial prime interval. -/
theorem recover_from_coded (R : A→A→Prop) (irr : ∀i,¬R i i) (label : A≃Fin (Fintype.card A)) :
    reconstruct (Fintype.card A) (fun p => (words (codedArc p R label) univ).card) =
      (words R univ).card := by
  apply reconstruct_correct (words_bound R)
  intro p hp
  obtain ⟨lower,_,prime⟩ := mem_moduli.mp hp
  exact (coded_congruence p prime (by omega) R irr label).symm

end NetworkRankings
