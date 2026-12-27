module
public import CrossingDeletion.Erase
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


def tagsAgree (M N : List Pair) (E : Finset Pair) :=
  ∀ p ∈ E, tag M p.1 = tag N p.2

def stripe (K : ℕ) (E : Finset Pair) (M : List Pair) : Finset Pair :=
  E.biUnion fun p => (range (width M K p.1)).image fun j => (pack K p.1 j,pack K p.2 j)

theorem stripe_mem {x : Pair} :
    x ∈ stripe K E M ↔ proj K x ∈ E ∧ off K x.1 = off K x.2 ∧ off K x.1 < width M K (src K x.1) := by
  constructor
  · intro hx
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have v := mem_range.mp hj
    have b := v.trans_le (width_le ..)
    simpa only [proj,(run_code p.1 b).1,(run_code p.1 b).2,(run_code p.2 b).1,
      (run_code p.2 b).2,Prod.mk.eta,true_and,eq_self] using And.intro hp v
  rintro ⟨hp,e,z⟩
  refine mem_biUnion.mpr ⟨_,hp,mem_image.mpr ⟨_,mem_range.mpr z,?_⟩⟩
  exact Prod.ext (unroll K x.1) (by simp only [proj,e,unroll])

theorem stripe_chain (h : Chain E) (M K) : Chain (stripe K E M) := by
  intro x hx y hy
  obtain ⟨a,e,_⟩ := stripe_mem.mp hx
  obtain ⟨b,d,_⟩ := stripe_mem.mp hy
  rcases lt_trichotomy (src K x.1) (src K y.1) with lt|eq|gt
  · exact iff_of_true (earlier_src lt) (earlier_src ((h _ a _ b).mp lt))
  · have eq' : src K x.2 = src K y.2 := congrArg Prod.snd (h.inj a b (.inl eq))
    have aux (i j : ℕ) (z : src K i = src K j) : i < j ↔ off K i < off K j := by
      have x := unroll K i
      have y := unroll K j
      unfold pack at *
      rw [z] at x
      omega
    rw [aux _ _ eq,aux _ _ eq',e,d]
  exact iff_of_false (not_lt_of_ge (earlier_src gt).le)
    (not_lt_of_ge (earlier_src ((h _ b _ a).mp gt)).le)

theorem loss_bound {z : Pair → ℕ}
    (hs : Valid s) (act : ∀ p ∈ E, z p ∈ s.pos) (inj : Set.InjOn z (E : Set Pair))
    (h : (missing s E z).card ≤ ka) : s.pos.length ≤ E.card + ka := by
  rw [missing_card hs act inj] at h
  omega

theorem stripe_loss {z : Pair → ℕ}
    (ht : ∀ p ∈ E, tag M p.1 = tag N (z p))
    (pins : ∀ i, tag N i ≠ none → i ∈ E.image z)
    (coord : ∀ p j, z (pack K p.1 j,pack K p.2 j) = pack K (z p) j) :
    (missing (expand s N K) (stripe K E M) z).card ≤ (missing s E z).card := by
  have sub : missing (expand s N K) (stripe K E M) z ⊆
      (missing s E z).image (fun i => pack K i 0) := by
    intro x hx
    obtain ⟨ha,ne⟩ := mem_sdiff.mp hx
    have ax := List.mem_toFinset.mp ha
    obtain ⟨act,r⟩ := expand_mem.mp ax
    have no : src K x ∉ E.image z := by
      intro he
      obtain ⟨p,hp,g⟩ := mem_image.mp he
      have sz : off K x < width M K p.1 := by
        unfold width at *
        rw [ht p hp,g]
        exact r
      apply ne
      refine mem_image.mpr ⟨_,mem_biUnion.mpr ⟨p,hp,
        mem_image.mpr ⟨_,mem_range.mpr sz,rfl⟩⟩,?_⟩
      rw [coord,g,unroll]
    have e : tag N (src K x) = none := by_contra fun h => no (pins _ h)
    exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨List.mem_toFinset.mpr act,no⟩,(plain ax e).symm⟩
  exact (card_le_card sub).trans card_image_le

theorem Realizes.stretch (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (agree : tagsAgree M N E) (left : ∀ i, tag M i ≠ none → i ∈ E.image Prod.fst)
    (right : ∀ i, tag N i ≠ none → i ∈ E.image Prod.snd) (K : ℕ) :
    Realizes (expand s M K) (expand t N K) (stripe K E M) ka kb := by
  have order := stripe_chain h.order M K
  have act (x) (hx : x ∈ stripe K E M) :
      x.1 ∈ (expand s M K).pos ∧ x.2 ∈ (expand t N K).pos := by
    obtain ⟨a,e,w⟩ := stripe_mem.mp hx
    obtain ⟨l,r⟩ := h.active _ a
    have eq : tag M (src K x.1) = tag N (src K x.2) := agree _ a
    unfold width at w
    rw [eq,e] at w
    exact ⟨expand_mem.mpr ⟨l,(stripe_mem.mp hx).2.2⟩,expand_mem.mpr ⟨r,w⟩⟩
  obtain ⟨l,r⟩ := h.lost hs ht
  refine ⟨act,order,loss_bound (hs.expand _ _) (fun x a => (act _ a).1) order.first
    ((stripe_loss (fun _ _ => rfl) left (by intros; rfl)).trans l),
    loss_bound (ht.expand _ _) (fun x a => (act _ a).2) order.second
    ((stripe_loss agree right (by intros; rfl)).trans r),?_,?_⟩
  · intro x hx
    apply expand_letter.mpr
    have a := (stripe_mem.mp hx).1
    have eq : tag M (src K x.1) = tag N (src K x.2) := agree _ a
    cases e : tag M (src K x.1) with
    | none => exact .inl ⟨rfl,eq.symm.trans e,h.letters _ a⟩
    | some j => exact .inr ⟨_,rfl,eq.symm.trans e⟩
  intro x hx y hy
  have a := (stripe_mem.mp hx).1
  have b := (stripe_mem.mp hy).1
  simp only [expand_arc,← show tag M (src K x.1) = tag N (src K x.2) from agree _ a,
    ← show tag M (src K y.1) = tag N (src K y.2) from agree _ b]
  exact and_congr_right fun _ => and_congr_right fun _ => h.arcs _ a _ b

end CrossingDeletion
