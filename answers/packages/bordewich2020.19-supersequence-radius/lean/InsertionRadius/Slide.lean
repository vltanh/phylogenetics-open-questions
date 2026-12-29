module
public import InsertionRadius.Align
@[expose] public noncomputable section
namespace InsertionRadius
open Finset

variable {n k m a b : ℕ} {u s t x y : Word}

theorem copies_append (u : Word) (a b : ℕ) :
    copies u a ++ copies u b = copies u (a+b) := by
  simp only [copies,List.replicate_add,List.flatten_append]

theorem through_powers (h : Slides u a b n s t x) :
    ∃ c i j, i+j = n ∧ Path i t (copies u (b+c)) ∧ Path j (copies u (a+c)) x := by
  induction h with
  | gap h => exact ⟨0,0,_,Nat.zero_add _,Path.refl _ _,h⟩
  | @move c n s t h =>
    simp only [Nat.zero_add]
    exact ⟨c,n,0,rfl,h.cost,Path.refl _ _⟩
  | @cat a b d e n m s t x v w y _ _ ha hb =>
    obtain ⟨p,i,j,rfl,g,h⟩ := ha
    obtain ⟨q,i',j',rfl,g',h'⟩ := hb
    have left := g.append g'
    have right := h.append h'
    rw [copies_append,show b+p+(e+q)=b+e+(p+q) by omega] at left
    rw [copies_append,show a+p+(d+q)=a+d+(p+q) by omega] at right
    exact ⟨p+q,i+i',j+j',by omega,left,right⟩

theorem slide_cost (h : Slides u a a n s t x) : Path n t x := by
  obtain ⟨_,_,_,rfl,l,r⟩ := through_powers h
  exact chainPath l r

theorem Spans.reserve (h : Spans k n s t x) : ∃ j, k+j ≤ n ∧ Path j t x := by
  induction h with
  | fixed h => exact ⟨_,by omega,h.cost⟩
  | erase h low => exact ⟨0,low _ h,Path.refl _ _⟩
  | periodic h => exact ⟨_,by omega,slide_cost h⟩
  | cat _ _ a b =>
    obtain ⟨i,_,g⟩ := a
    obtain ⟨j,_,h⟩ := b
    exact ⟨i+j,by omega,g.append h⟩

theorem transport_cost (h : transport n s t x) : Path n t x := by
  obtain ⟨k,m,y,le,g,f⟩ := h
  obtain ⟨j,l,r⟩ := f.reserve
  exact (chainPath g r).more (l.trans le)

theorem center_sample {β δ : Type} [DecidableEq β] [DecidableEq δ]
    (F : Finset Word) (w : Word) (hw : w ∈ F) (r : ℕ) (profile : Word → δ)
    (K : Word → Finset β) (q : Word → Finset β) (b d : ℕ)
    (bk : ∀ t ∈ F, (K t).card ≤ b) (dq : ∀ x, (q x).card ≤ d)
    (cuts : ∀ x, Path r w x → ∀ s ∈ F, ∀ t ∈ F, profile s = profile t →
      K s ∩ q x ⊆ K t → Path r s x → transport r s t x) :
    ∃ S ⊆ F, S.card ≤ (F.image profile).card * treeBound b d + 1 ∧ sufficient F S (Path r) := by
  obtain ⟨S,sub,h,test⟩ := representative F profile K q (fun a z => Path r w z → Path r a z)
    b d bk dq (fun z a ha t ht eq key ok p => transport_cost (cuts z p a ha t ht eq key (ok p)))
  refine ⟨insert w S,insert_subset hw sub,(card_insert_le ..).trans (by omega),fun z => ⟨?_,?_⟩⟩
  · intro all t ht
    exact (test z).mp (fun a ha _ => all a (mem_insert_of_mem ha)) t ht (all _ (mem_insert_self ..))
  exact fun h t ht => h t (insert_subset hw sub ht)

end InsertionRadius
