module
public import OrderlySplits.Span
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

abbrev OnPairs (Q : Finset α) := ↥(powersetCard 2 Q)

def embedPair (Q : Finset α) (e : OnPairs Q) : Edges α :=
  ⟨e.val,mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp e.property).2⟩⟩

def localCol (Q : Finset α) (T : System α) (e : OnPairs Q) : ℝ :=
  let f := embedPair Q e
  if ∃ S ∈ T, ¬(fstEnd f ∈ S ↔ sndEnd f ∈ S) then 1 else 0

theorem on_pairs (Q : Finset α) (S : Finset α) :
    (fun e => vector S (embedPair Q e)) = localCol Q {S ∩ Q,Q \ S} := by
  funext e
  have h : (embedPair Q e).val ⊆ Q := (mem_powersetCard.mp e.property).1
  rw [ends_eq] at h
  have u := h (mem_insert_self ..)
  have v := h (mem_insert_of_mem (mem_singleton_self _))
  simp [vector,cut,localCol,u,v,not_iff_not]

theorem restriction_rank (F : System α) (hb : basis F) (Q : Finset α) :
    Nat.choose Q.card 2 ≤ (restrictedTypes F Q).card := by
  let G := (restrictedTypes F Q).image (localCol Q)
  let M := Submodule.span ℝ (G : Set (OnPairs Q → ℝ))
  have g (S : Finset α) (m : S ∈ F) : (fun e => vector S (embedPair Q e)) ∈ M := by
    rw [on_pairs]
    by_cases d : (S ∩ Q).Nonempty ∧ (Q \ S).Nonempty
    · exact Submodule.subset_span (s := (G : Set (OnPairs Q → ℝ)))
        (mem_image.mpr ⟨_,mem_image.mpr ⟨S,mem_filter.mpr ⟨m,d⟩,rfl⟩,rfl⟩)
    have z : localCol Q {S ∩ Q,Q \ S} = 0 := by
      funext e
      have h : (embedPair Q e).val ⊆ Q := (mem_powersetCard.mp e.property).1
      rw [ends_eq] at h
      have u := h (mem_insert_self ..)
      have v := h (mem_insert_of_mem (mem_singleton_self _))
      have w : fstEnd (embedPair Q e) ∈ S ↔ sndEnd (embedPair Q e) ∈ S := by
        constructor
        · intro a
          by_contra b
          exact d ⟨⟨_,mem_inter.mpr ⟨a,u⟩⟩,⟨_,mem_sdiff.mpr ⟨v,b⟩⟩⟩
        intro a
        by_contra b
        exact d ⟨⟨_,mem_inter.mpr ⟨a,v⟩⟩,⟨_,mem_sdiff.mpr ⟨u,b⟩⟩⟩
      simp [localCol,u,v,w]
    rw [z];exact M.zero_mem
  have e : M = ⊤ := by
    apply top_unique
    intro f _
    have j : Function.Injective (embedPair Q) := fun _ _ k => Subtype.ext (congrArg (fun i : Edges α => i.val) k)
    let k := Function.extend (embedPair Q) f (fun _ => 0)
    have t := hb.2.1.edges.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_coe,Module.finrank_pi,edge_count,hb.2.2])
    have v : k ∈ Submodule.span ℝ (Set.range (fun i : F => vector i.val)) := by
      rw [t];trivial
    obtain ⟨w,r⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp v
    have l : f = ∑ i : F, w i • (fun e => vector i.val (embedPair Q e)) := by
      funext e
      have := congrFun r (embedPair Q e)
      simpa only [point,Pi.smul_apply,k,j.extend_apply] using this.symm
    rw [l]
    exact M.sum_mem fun i _ => M.smul_mem _ (g i.val i.property)
  have t : Module.finrank ℝ M ≤ G.card := finrank_span_finset_le_card G
  rw [e,finrank_top,Module.finrank_pi,Fintype.card_coe,card_powersetCard] at t
  exact t.trans card_image_le

theorem quartet_span (F : System α) (hb : basis F) (Q : Finset α) (q : Q.card = 4) :
    6 ≤ (restrictedTypes F Q).card := by
  have := restriction_rank F hb Q
  rw [q] at this
  exact this

end OrderlySplits
