module

public import ExplicitCover.Defs
public import ExplicitCover.Catalogue

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Raw

variable {α : Type} {N M : Network} {F : Finset α} {f g : α → Network}
    {m n : α → Bool} {t u : Bool} {k : ℕ}

/-- `lem:limit` A certificate uses no more rows than requests, with lengths
bounded by the number of reference arcs. -/
theorem Proof.certificate {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) (h : N.Entries F f m t k) :
    ∃ C : Finset (List Pick), C.card ≤ min k F.card ∧
      (∀ S ∈ C, N.SequenceOK t S ∧ S.length ≤ N.arcs.card) ∧ N.serves F f m C := by
  classical
  obtain ⟨D,d,w,a⟩ := h
  choose! s hs good using a
  have sub : F.image s ⊆ D := by
    intro S hS
    obtain ⟨i,z,rfl⟩ := mem_image.mp hS
    exact hs _ z
  refine ⟨F.image s,le_min ((card_le_card sub).trans d) card_image_le,
    fun S hS => ⟨w _ (sub hS),?_⟩,fun i hi => ⟨_,mem_image_of_mem s hi,good i hi⟩⟩
  have l := Network.effective_len (w _ (sub hS)).1.2.1
  omega

/-- `thm:catalogue` Finite search for a listed family of graph targets. -/
theorem Proof.entry_search {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) :
    N.Entries F f m t k ↔ (N.options F f m t k).Nonempty := by
  classical
  constructor
  · intro w
    obtain ⟨C,c,e,s⟩ := Proof.certificate _ _ _ _ _ _ w
    exact ⟨C,mem_filter.mpr ⟨mem_powerset.mpr
      (fun S hS => Network.mem_candidates.mpr (e S hS).1),c,s⟩⟩
  rintro ⟨C,h⟩
  obtain ⟨a,b,d⟩ := mem_filter.mp h
  exact ⟨C,b.trans (min_le_left ..),
    fun S hS => Network.mem_candidates.mp (mem_powerset.mp a hS),d⟩

lemma translate (h : N.Entries F f m t k)
    (w : ∀ S, N.SequenceOK t S → ∃ R, M.SequenceOK u R ∧
      ∀ a ∈ F, Reduced N (f a) S (m a) → Reduced M (g a) R (n a)) :
    M.Entries F g n u k := by
  classical
  obtain ⟨C,c,p,d⟩ := h
  choose! r hr a using fun S hS => w S (p S hS)
  refine ⟨C.image r,card_image_le.trans c,?_,?_⟩
  · intro R hR
    obtain ⟨S,b,rfl⟩ := mem_image.mp hR
    exact hr S b
  intro i hi
  obtain ⟨S,b,e⟩ := d i hi
  exact ⟨r S,mem_image_of_mem _ b,a _ b i hi e⟩

end ExplicitCover
