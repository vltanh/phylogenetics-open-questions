module
public import UniversalFive.Graft
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {A B X : Finset (Fin n)} {h : ℕ}

theorem balanced_on (h : ℕ) (X : Finset (Fin n)) (hx : X.card ≤ 2^h) :
    ∃ d : Fin n → Fin n → ℕ, (∀ a b, d a b = d b a) ∧ (∀ a b, d a b ≤ h) ∧
      ∀ ⦃a b c⦄, a ∈ X → b ∈ X → c ∈ X → a ≠ b → a ≠ c → b ≠ c →
        Tri (d a b) (d a c) (d b c) := by
  induction h generalizing X with
  | zero =>
    refine ⟨fun _ _ => 0,fun _ _ => rfl, fun _ _ => le_rfl,?_⟩
    intro a b c ha hb _ ne
    exact (ne (card_le_one.mp (by simpa using hx) _ ha _ hb)).elim
  | succ h ih =>
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (min_le_right (2^h) X.card)
    have ss := card_sdiff_add_card_eq_card sub
    rw [pow_succ] at hx
    obtain ⟨f,hf,lf,tf⟩ := ih Y (by omega)
    obtain ⟨g,hg,lg,tg⟩ := ih (X \ Y) (by omega)
    let d (a b : Fin n) := if a ∈ Y then (if b ∈ Y then f a b else h+1)
      else (if b ∈ Y then h+1 else g a b)
    refine ⟨d,?_,?_,?_⟩
    · intro a b
      by_cases i : a ∈ Y <;> by_cases j : b ∈ Y <;>
        simp only [d,i,j,↓reduceIte] <;> first | exact hf _ _ | exact hg _ _
    · intro a b
      unfold d
      split_ifs <;> first | exact le_rfl | exact (lf _ _).trans (by omega) | exact (lg _ _).trans (by omega)
    · intro a b c ha hb hc ab ac bc
      have xa := lf a b
      have xb := lf a c
      have xc := lf b c
      have ya := lg a b
      have yb := lg a c
      have yc := lg b c
      by_cases i : a ∈ Y <;> by_cases j : b ∈ Y <;> by_cases k : c ∈ Y <;>
        simp only [d,i,j,k,↓reduceIte]
      · exact tf i j k ab ac bc
      all_goals first | (unfold Tri; omega) |
        exact tg (mem_sdiff.mpr ⟨ha,i⟩) (mem_sdiff.mpr ⟨hb,j⟩) (mem_sdiff.mpr ⟨hc,k⟩) ab ac bc

theorem balanced (hn : n ≤ 2^h) :
    ∃ D : Dendro n, ∀ a b, D.d a b ≤ h := by
  obtain ⟨d,sy,le,t⟩ := balanced_on h (univ : Finset (Fin n)) (by simpa using hn)
  exact ⟨⟨d,sy,fun _ _ _ => t (mem_univ _) (mem_univ _) (mem_univ _)⟩,le⟩

def PathSet (T : Profile n) (A : Finset (Fin n)) :=
  A.card ≤ 1 ∨ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
    ∀ a ∈ A, ∀ b ∈ A, ¬ T a b x y

theorem path_comb {f : Fin n → Fin n} (hf : Apart f A)
    (m : ∀ ⦃i j k l⦄, i ∈ A → j ∈ A → k ∈ A → l ∈ A →
      T i j k l → (Dendro.comb n).tree (f i) (f j) (f k) (f l)) : PathSet T A := by
  by_cases small : A.card ≤ 1
  · exact Or.inl small
  have pos := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨x,hx,l⟩ := exists_min_image A (fun i => (f i).val) pos
  obtain ⟨y,hy,u⟩ := exists_max_image A (fun i => (f i).val) pos
  have ne : x ≠ y := by
    intro e
    subst y
    apply small
    apply card_le_one.mpr
    intro a ha b hb
    exact hf ha hb (Fin.ext (by have := l a ha; have := l b hb; have := u a ha; have := u b hb; omega))
  refine Or.inr ⟨x,hx,y,hy,ne,?_⟩
  intro a ha b hb t
  have k := (m ha hb hx hy t).2
  have s := l a ha
  have p := u a ha
  simp only [Dendro.comb,Dendro.near] at k
  omega

theorem short_path {f : Fin n → Fin n} {D : Dendro n} (ht : binary T)
    (hf : Apart f A) (hd : ∀ i j, D.d i j ≤ h) (p : PathSet T A)
    (m : ∀ ⦃i j k l⦄, i ∈ A → j ∈ A → k ∈ A → l ∈ A →
      T i j k l → D.tree (f i) (f j) (f k) (f l)) : A.card ≤ 2*h+4 := by
  rcases p with s|⟨x,hx,y,hy,xy,e⟩
  · omega
  have refl {a b} (ha : a ∈ A) (hb : b ∈ A)
      (q : D.tree (f a) (f b) (f x) (f y)) : False := by
    have r := D.binary_tree.dist q
    have r' : distinct a b x y := by unfold distinct at *; grind
    rcases ht.resolve r' with z|z|z
    · exact e a ha b hb z
    · exact D.binary_tree.thin q (m ha hx hb hy z)
    · exact D.binary_tree.thin (D.binary_tree.right q) (m ha hy hb hx z)
  let E := (A.erase x).erase y
  let c (a : Fin n) := D.d (f a) (f x)
  let d (a : Fin n) := D.d (f a) (f y)
  let g (a : Fin n) := if c a ≤ d a then c a else h+1+d a
  have cap : E.card ≤ (range (2*h+2)).card := by
    apply card_le_card_of_injOn g
    · intro a _
      apply mem_range.mpr
      have s : d a ≤ h := hd _ _
      have t : c a ≤ h := hd _ _
      unfold g
      split <;> omega
    intro a ha b hb eq
    change a ∈ E at ha
    change b ∈ E at hb
    by_contra ne
    obtain ⟨ay,ax,ha⟩ := (show a ≠ y ∧ a ≠ x ∧ a ∈ A by simpa only [E,mem_erase] using ha)
    obtain ⟨by',bx,hb⟩ := (show b ≠ y ∧ b ≠ x ∧ b ∈ A by simpa only [E,mem_erase] using hb)
    have r : distinct (f a) (f b) (f x) (f y) :=
      ⟨mt (hf ha hb) ne,mt (hf ha hx) ax,mt (hf ha hy) ay,mt (hf hb hx) bx,
        mt (hf hb hy) by',mt (hf hx hy) xy⟩
    apply refl ha hb
    refine ⟨r,Or.inl ?_⟩
    obtain ⟨ab,ax,ay,bx,by',_⟩ := r
    have tx : Tri (D.d (f a) (f b)) (c a) (c b) := D.tri ab ax bx
    have ty : Tri (D.d (f a) (f b)) (d a) (d b) := D.tri ab ay by'
    have s : c a ≤ h := hd _ _
    have t : c b ≤ h := hd _ _
    change D.d (f a) (f b) < c a ∧ D.d (f a) (f b) < d a
    unfold g at eq
    unfold Tri at tx ty
    split_ifs at eq <;> omega
  rw [card_range] at cap
  have sz := card_erase_of_mem (show y ∈ A.erase x from mem_erase.mpr ⟨xy.symm,hy⟩)
  unfold E at cap
  rw [sz,card_erase_of_mem hx] at cap
  omega

end UniversalFive
