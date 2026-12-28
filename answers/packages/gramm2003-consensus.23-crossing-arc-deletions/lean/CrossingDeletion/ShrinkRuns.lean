module
public import CrossingDeletion.Pinned
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


def offsetLeft (s : Word) (pss : List (Pair × Choice)) (K : ℕ) :=
  expand (kept s pss) (pins pss) K

def offsetRight (t : Word) (pss : List (Pair × Choice)) (K : ℕ) :=
  expand (rest t pss) (diagonal (pins pss)) K

theorem regular_tags {x : Pair} (h : tagsAgree M (diagonal M) E)
    (e : x ∈ E) (hp : x ∉ M) : tag M x.1 = none ∧ tag (diagonal M) x.2 = none := by
  have key := h _ e
  rw [← key,and_self]
  cases eq : tag M x.1 with
  | none => rfl
  | some j =>
    have z := (tag_diag.mp (key.symm.trans eq)).1
    exact False.elim (hp (by have := tag_some eq; rw [← z] at this; exact this))

theorem Realizes.collapse (hs : Valid s) (ht : Valid t)
    (hc : Cover t (pss.map Prod.fst)) (sp : Specification s t ka kb pss)
    (hon : Chain (pins pss).toFinset) (h : Realizes
      (offsetLeft s pss (ka+kb)) (offsetRight t pss (ka+kb)) F ka (kb-(dropped pss).length))
    (bud : (dropped pss).length ≤ kb) :
    Realizes s t (F.image (proj (ka+kb))) ka kb := by
  let E := F.image (proj (ka+kb))
  have va := hs.without (keptArcs pss)
  have vb := ht.rest pss
  have h' : Realizes (expand (kept s pss) (pins pss) (ka+kb))
      (expand (rest t pss) (diagonal (pins pss)) (ka+kb)) F ka (kb-(dropped pss).length) := h
  have ord : Chain E := proj_chain h' (tag_inj hon) (tag_inj (diag_chain _))
  have act (p) (hp : p ∈ E) : p.1 ∈ s.pos ∧ p.2 ∈ (rest t pss).pos := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨(expand_mem.mp (h'.active _ hx).1).1,(expand_mem.mp (h'.active _ hx).2).1⟩
  have act' (p) (hp : p ∈ E) := And.intro (act p hp).1 ((rest_mem ht).mp (act p hp).2).1
  obtain ⟨l,r⟩ := h'.lost (va.expand _ _) (vb.expand _ _)
  have all (p) (hp : p ∈ pins pss) : p ∈ E := by
    have e := tag_pinned hon hp
    have a := active_pin hc sp hp
    have m : p.1 ∈ E.image Prod.fst := survives (l.trans (Nat.le_add_right _ kb))
      a (by rw [e]; simp) (fun _ => rfl)
    obtain ⟨_,hmem,g⟩ := mem_image.mp m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    change src (ka+kb) x.1 = p.1 at g
    have rel := expand_letter.mp (h'.letters _ hx)
    rw [g,e] at rel
    rcases rel with ⟨ne,_⟩ | ⟨z,b,c⟩
    · contradiction
    have eq : proj (ka+kb) x = p :=
      Prod.ext g ((tag_diag.mp c).1.trans (Option.some.inj b).symm)
    exact eq ▸ mem_image_of_mem _ hx
  have agree := tag_agree ord all
  have non (x) (hx : x ∈ E) (e : x ∉ pins pss) := regular_tags agree hx e
  have len := rest_length ht hc
  have a : s.pos.length ≤ E.card + ka :=
    loss_bound hs (fun _ e => (act _ e).1) ord.first
      ((cheaper (s := kept s pss) (fun _ => rfl)).trans l)
  have b := loss_bound vb (fun _ e => (act _ e).2) ord.second
    ((cheaper (fun _ => rfl)).trans r)
  change (rest t pss).pos.length ≤ E.card + _ at b
  change Realizes s t E ka kb
  refine ⟨act',ord,a,by omega,?_,?_⟩
  · intro p hp
    by_cases e : p ∈ pins pss
    · exact (guarantee hc sp e).1
    obtain ⟨z,_⟩ := non p hp e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    change tag _ (src _ x.1) = none at z
    have w := expand_letter.mp (h'.letters _ hx)
    rw [z] at w
    have letter : (rest t pss).letter = t.letter := letter_after _ _
    rw [letter] at w
    exact (w.resolve_right (by simp)).2.2
  intro p hp q hq
  apply (restore_rule hc sp ord act ht all hp hq).mpr
  by_cases ep : p ∈ pins pss
  · have k := isolated_pin hs ht hc sp ep (act' q hq)
    exact iff_of_false k.1 k.2.2.1
  by_cases eq : q ∈ pins pss
  · have k := isolated_pin hs ht hc sp eq (act' p hp)
    exact iff_of_false k.2.1 k.2.2.2
  obtain ⟨a,b⟩ := non p hp ep
  obtain ⟨c,d⟩ := non q hq eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  simp only [proj] at a b c d ⊢
  simpa only [expand_arc,a,b,c,d,true_and] using h'.arcs x hx y hy

end CrossingDeletion
