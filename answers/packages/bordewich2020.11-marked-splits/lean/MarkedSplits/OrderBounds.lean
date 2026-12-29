module

public import MarkedSplits.Schedules
public import MarkedSplits.Closure

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}
variable {D : Instructions} {L : Position}

theorem pairing_budget (X Y : Finset V) (f : X ≃ Y) :
    X.attach.image (fun x => (x.val,(f x).val)) ∈ pairings X Y ∧
      (pairings X Y).card ≤ X.card.factorial := by
  refine ⟨mem_image.mpr ⟨f,mem_univ _,rfl⟩,card_image_le.trans ?_⟩
  rw [card_univ,Fintype.card_equiv f,Fintype.card_coe]

theorem width_pairing_budget (A B : Finset Arc) (X Y : Finset V) (w : ℕ) :
    (widthPairings A B X Y w).card ≤ (max 1 w)^(X.card+Y.card) := by
  refine card_image_le.trans ?_
  rw [card_product,pow_add]
  exact Nat.mul_le_mul (width_enumeration_bound _ _ _ _) (width_enumeration_bound _ _ _ _)

private theorem width_frontier {A : Finset Arc} {S : Finset V} {w : ℕ} (h : width A S w) :
    (frontier (before A) S).card ≤ w := by
  apply h _ (filter_subset _ _)
  intro x hx y hy hne hp
  have h' := (mem_filter.mp hy).2 x (mem_filter.mp hx).1
  simp [before,hne,hp] at h'

theorem global_schedule {P : Profile} {H : Coloured} (hc : compact P H) (S : Finset V) :
    ∃ l : List V, l.toFinset = S ∧ l.length = S.card ∧
      ∀ (f : V ≃ V) (A : Finset Arc) (w : ℕ),
      (∀ a b, reaches A (f a) (f b) → reaches H.G.arcs a b) →
      width A (S.image f) w → l.map f ∈ schedules A (S.image f) w := by
  obtain ⟨t,ht⟩ := hc.acyclic
  have exists_order (R : Finset V) :
      ∃ l : List V, l.toFinset = R ∧ l.length = R.card ∧
        ∀ (f : V ≃ V) (A : Finset Arc) (w : ℕ),
        (∀ a b, reaches A (f a) (f b) → reaches H.G.arcs a b) →
        width A (R.image f) w → AvailableOrder (before A) w (R.image f) (l.map f) := by
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      by_cases hn : R.Nonempty
      · obtain ⟨v,hv,hmin⟩ := R.exists_min_image t hn
        obtain ⟨l,hl,hlen,hord⟩ := ih _ (erase_ssubset hv)
        refine ⟨v :: l,by simp [hl,insert_erase hv],
          by rw [List.length_cons,hlen,card_erase_add_one hv],?_⟩
        intro f A w hf hw
        rw [List.map_cons]
        refine .next ?_ (width_frontier hw) ?_
        · refine mem_filter.mpr ⟨mem_image_of_mem _ hv,?_⟩
          intro u hu
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
          unfold before
          apply decide_eq_false
          rintro ⟨hne,hp⟩
          have hpath := hf x v hp
          obtain ⟨a,ha,he⟩ := hpath.incoming (fun he => hne (congrArg f he.symm))
          exact (ht _ he).not_ge ((hmin x hx).trans (ha.le ht))
        have herase : (R.image f).erase (f v) = (R.erase v).image f := by
          ext x
          obtain ⟨z,rfl⟩ := f.surjective x
          simp
        rw [herase]
        exact hord f A w hf fun U hu =>
          hw U (hu.trans (image_mono _ (erase_subset _ _)))
      rw [not_nonempty_iff_eq_empty.mp hn]
      refine ⟨[],by simp,by simp,?_⟩
      intro f A w _ _
      simp only [image_empty,List.map_nil]
      exact .empty
  obtain ⟨l,hl,hlen,hord⟩ := exists_order S
  refine ⟨l,hl,hlen,?_⟩
  intro f A w hf hw
  exact available_order_enumerated _ _ _ _ _ (hord f A w hf hw)
    (by simp [hlen,card_image_of_injective _ f.injective])

private theorem zip_image (l : List V) (f g : V ≃ V) :
    ((l.map f).zip (l.map g)).toFinset = l.toFinset.image (fun x => (f x,g x)) := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]

theorem width_pairing_complete {P : Profile} {H : Coloured}
    {i j : Fin 4} (hc : compact P H) (L : Position) (S : Finset V) (w : ℕ)
    (hi : width (wires H (fun a => L a) i) (S.image (L i)) w)
    (hj : width (wires H (fun a => L a) j) (S.image (L j)) w) :
    S.image (fun x => (L i x,L j x)) ∈ widthPairings
      (wires H (fun a => L a) i) (wires H (fun a => L a) j)
      (S.image (L i)) (S.image (L j)) w := by
  obtain ⟨l,hl,_,horder⟩ := global_schedule hc S
  have back (k : Fin 4) (x y : V) (hp : reaches (wires H (fun a => L a) k) (L k x) (L k y)) :
      reaches H.G.arcs x y := by
    have hm (a b : V) (he : (a,b) ∈ wires H (fun z => L z) k) :
        reaches H.G.arcs ((L k).symm a) ((L k).symm b) := by
      obtain ⟨u,v,h,he⟩ := mem_wires.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa only [Equiv.symm_apply_apply] using reaches.one (hc.sub k h)
    simpa only [Equiv.symm_apply_apply] using hp.map (L k).symm hm
  refine mem_image.mpr ⟨(l.map (L i),l.map (L j)),mem_product.mpr
    ⟨horder _ _ _ (back i) hi,horder _ _ _ (back j) hj⟩,?_⟩
  exact (zip_image _ _ _).trans (by rw [hl])

end MarkedSplits
