module
public import BinaryDegrees

@[expose] public section
namespace NetworkDistances
open SimpleGraph

instance wordFintype (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Shape × Word n))

instance markFintype (n : ℕ) : Fintype (Mark n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Option (Mark n)))

theorem word_card (n : ℕ) : Fintype.card (Word n)=4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Shape × Word n)=_
    rw [Fintype.card_prod,ih,pow_succ,show Fintype.card Shape=4 by decide,Nat.mul_comm]

theorem label_card (n : ℕ) : Fintype.card (Option (Mark n))=n+2 := by
  have card : Fintype.card (Mark n)=n+1 := by
    induction n with
    | zero => decide
    | succ n ih => change Fintype.card (Option (Mark n))=_;rw [Fintype.card_option,ih]
  rw [Fintype.card_option,card]

theorem spectrum_iso {V W:Type} {G:SimpleGraph V} {H:SimpleGraph W} (f:G≃g H) (a b:V) :
    spectrum H (f a) (f b)=spectrum G a b := by
  have maps {A B:Type} {S:SimpleGraph A} {T:SimpleGraph B} (g:S≃g T) (x y:A) :
      spectrum S x y ⊆ spectrum T (g x) (g y) := by
    intro k h;obtain ⟨w,p,rfl⟩:=mem_spectrum.mp h
    exact mem_spectrum.mpr ⟨w.map g.toHom, p.map g.injective,by simp⟩
  apply Set.Subset.antisymm _ (maps f a b)
  simpa using maps f.symm (f a) (f b)

def LabelIso (n) (w e : Word n) : Prop :=
  ∃ f : graph n w ≃g graph n e, ∀ i, f (label n i)=label n i

theorem iso_iff (n) (w e : Word n) : LabelIso n w e ↔ w=e := by
  constructor
  · rintro ⟨f,fixes⟩
    have equal (i j) : distance .low n w i j=distance .low n e i j := by
      have sp := spectrum_iso f (label n i) (label n j)
      rw [fixes,fixes] at sp
      have actual := literal_distances .low n w i j
      rw [←sp] at actual
      exact extreme_unique actual (literal_distances .low n e i j)
    exact shortest_terminal_rows n w e (fun i => equal none (some i)) (fun i => equal (some i) _)
  · rintro rfl;exact ⟨Iso.refl,fun _=>rfl⟩

/-- An exponential family of connected binary networks of level at most two
on n+2 fixed leaf labels, with identical complete longest-distance matrices. -/
theorem longest_ambiguity (n:ℕ) :
    Fintype.card (Word n)=4^n ∧ Fintype.card (Option (Mark n))=n+2 ∧
    (∀ w, Linked (graph n w) ∧ LevelTwo (graph n w) ∧
      ∀ x, by classical exact HasDegree (graph n w) x (if ∃i,label n i=x then 1 else 3)) ∧
    (∀ w e, LabelIso n w e ↔ w=e) ∧
    (∀ w e i j, ∃ h, Extreme .high (spectrum (graph n w) (label n i) (label n j)) h ∧
      Extreme .high (spectrum (graph n e) (label n i) (label n j)) h) := by
  refine ⟨word_card n,label_card n,fun w=>⟨graph_linked n w,graph_level n w,fun x => by
    have b := binary_graph n w x
    by_cases ex : ∃i,label n i=x <;> simpa only [ex,↓reduceIte] using b⟩,
    iso_iff n,?_⟩
  intro w e i j
  exact ⟨_,literal_distances .high n w i j,(same_longest n w e i j).symm ▸ literal_distances .high n e i j⟩

end NetworkDistances
