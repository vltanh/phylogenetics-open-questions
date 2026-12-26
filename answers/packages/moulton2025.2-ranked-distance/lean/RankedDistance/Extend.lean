module
public import RankedDistance.Diamond
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {r i : ℕ}

def agreeTo (r : ℕ) (X Y : Chain n) := ∀ j ≤ r, levelAt X j = levelAt Y j

def partialChain (X : Chain n) (r : ℕ) :=
  r < n ∧ levelAt X 0 = start n ∧ (∀ j < r, Step (levelAt X j) (levelAt X (j+1))) ∧
  markers (levelAt X r) ∧ full (levelAt X r) ∧ (levelAt X r).card + r = n

theorem valid.partialChain (v : valid X) (h : r < n) : RankedDistance.partialChain X r :=
  ⟨h,v.base (by omega),fun j e => v.move (by omega),v.info h⟩

theorem partialChain.add (p : partialChain X r) (e : r+1 < n) (t : Step (levelAt X r) C) :
    partialChain (patch X (r+1) C) (r+1) := by
  obtain ⟨h,b,s,m,f,c⟩ := p
  unfold partialChain
  rw [patch_at _ _ e,ite_eq_left rfl,patch_at _ _ (show 0 < n by omega),
    ite_eq_right (show 0 ≠ r+1 by omega)]
  refine ⟨e,b,?_,m.step t,f.step t,by have := m.card_step t;omega⟩
  intro j l
  rw [patch_at _ _ (by omega),patch_at _ _ (by omega),ite_eq_right (show j ≠ r+1 by omega)]
  by_cases d : j = r
  · subst j
    simpa using t
  rw [ite_eq_right (show j+1 ≠ r+1 by omega)]
  exact s j (by omega)

theorem partialChain.finish (p : partialChain X r) (last : r+1 = n) : valid X := by
  obtain ⟨_,b,s,_,f,c⟩ := p
  refine ⟨?_,?_,?_⟩
  · intro i h
    rw [← levelAt_fin X i,h,b];rfl
  · intro i h
    rw [← levelAt_fin X i,show i.val = r by omega]
    obtain ⟨A,a⟩ := card_eq_one.mp (show (levelAt X r).card = 1 by omega)
    rw [a] at f ⊢
    have t : A = univ := eq_univ_of_forall (fun x => by
      obtain ⟨B,q,w⟩ := f x
      exact mem_singleton.mp q ▸ w)
    rw [t]
  intro i j e
  rw [← levelAt_fin X i,← levelAt_fin X j,e]
  exact s i.val (by omega)

theorem complete_chain (p : partialChain X r) : ∃ Y, valid Y ∧ agreeTo r X Y := by
  suffices ∀ k, ∀ X : Chain n, ∀ r, partialChain X r → n-r ≤ k →
      ∃ Y, valid Y ∧ agreeTo r X Y from this _ X r p le_rfl
  intro k
  induction k with
  | zero =>
    intro X r h g
    have := h.1
    omega
  | succ k ih =>
    intro X r h g
    by_cases e : r+1 = n
    · exact ⟨X,h.finish e,fun _ _ => rfl⟩
    have := h.1
    have := h.2.2.2.2.2
    have d : r+1 < n := by omega
    obtain ⟨A,a,B,b,l⟩ := one_lt_card.mp (show 1 < (levelAt X r).card by omega)
    have t := h.add d (show Step (levelAt X r) (merge (levelAt X r) A B) from
      .inl ⟨A,a,B,b,l,rfl⟩)
    obtain ⟨Y,v,q⟩ := ih _ _ t (by omega)
    refine ⟨Y,v,?_⟩
    intro j u
    rw [← q j (by omega),patch_at _ _ (by omega),ite_eq_right (show j ≠ r+1 by omega)]

theorem force_turn (v : valid X) (h : r+2 < n)
    (t : turn (levelAt X r) (levelAt X (r+1)) C) :
    ∃ Y Z, valid Y ∧ valid Z ∧ agreeTo (r+1) X Y ∧ agreeTo r X Z ∧
      levelAt Z (r+1) = C ∧ (Y = Z ∨ hamming Y Z = 1) := by
  obtain ⟨_,b,P,i,j⟩ := t
  have y := (v.partialChain (show r+1 < n by omega)).add h i
  obtain ⟨Y,w,q⟩ := complete_chain y
  have e : agreeTo (r+1) X Y := by
    intro k l
    rw [← q k (by omega),patch_at _ _ (by omega),ite_eq_right (show k ≠ r+2 by omega)]
  have g : levelAt Y (r+2) = P := by
    rw [← q _ le_rfl,patch_at _ _ h,ite_eq_left rfl]
  let Z := patch Y (r+1) C
  have u : valid Z := by
    refine ⟨?_,?_,?_⟩
    · intro a l
      simpa [Z,patch,l] using w.1 a l
    · intro a l
      simpa [Z,patch,show a.val ≠ r+1 by omega] using w.2.1 a l
    intro a d l
    by_cases f : a.val = r
    · rw [e r (by omega),← f,levelAt_fin] at b
      simpa [Z,patch,show a.val ≠ r+1 by omega,show d.val = r+1 by omega] using b
    by_cases m : a.val = r+1
    · rw [← g,← show d.val = r+2 by omega,levelAt_fin] at j
      simpa [Z,patch,m,show d.val ≠ r+1 by omega] using j
    simpa [Z,patch,m,show d.val ≠ r+1 by omega] using w.2.2 a d l
  refine ⟨Y,Z,w,u,e,?_,?_,?_⟩
  · intro k l
    rw [e k (by omega)]
    simp only [Z,patch_at _ _ (show k < n by omega),ite_eq_right (show k ≠ r+1 by omega)]
  · exact (patch_at _ _ (by omega) _).trans (ite_eq_left rfl)
  by_cases a : C = levelAt Y (r+1)
  · left
    funext i
    simp only [Z,patch]
    split
    next l => rw [a,← l,levelAt_fin]
    rfl
  exact .inr (patch_one _ _ (by omega) a)

end RankedDistance
