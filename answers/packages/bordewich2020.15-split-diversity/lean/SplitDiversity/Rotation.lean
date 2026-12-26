module
public import SplitDiversity.Scan
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m : ℕ}

def turn (n a x : ℕ) := if a ≤ x then x-a else n-a+x

def rotate (p : Fin n ≃ Fin n) (a : Fin n) : Fin n ≃ Fin n :=
  let f := fun x => (⟨turn n (p a) (p x),by unfold turn;split <;> omega⟩ : Fin n)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro x y h
    apply p.injective
    apply Fin.ext
    have e := congrArg Fin.val h
    simp only [f,turn] at e
    split_ifs at e <;> omega))

theorem rotated (p : Fin n ≃ Fin n) (a : Fin n) : Starts (rotate p a) a := by
  change turn n (p a) (p a) = 0
  simp [turn]

theorem turn_between {a x y z n : ℕ}
    (l : turn n a x ≤ turn n a y) (r : turn n a y ≤ turn n a z)
    (hx : x < n) (hy : y < n) (hz : z < n) :
    (x ≤ y ∧ y ≤ z ∧ (a ≤ x ∨ z < a)) ∨
    (a ≤ x ∧ z < a ∧ (x ≤ y ∨ y ≤ z)) := by
  unfold turn at *
  split_ifs at l r <;> omega

theorem runs_iff (B : Sides n m) (a : Fin n) (p : Fin n ≃ Fin n) (i : Fin m) :
    Runs B a p i ↔ ∀ x ∈ away B a i, ∀ z ∈ away B a i, ∀ y,
      (p x).val ≤ (p y).val → (p y).val ≤ (p z).val → y ∈ away B a i := by
  constructor
  · intro h x mx z mz y l r
    have mem (v) (m : v ∈ away B a i) :
        (p v).val ∈ ((away B a i).image p).image Fin.val := mem_image_of_mem _ (mem_image_of_mem _ m)
    obtain ⟨u,mu,e⟩ := mem_image.mp (h _ (mem x mx) _ (mem z mz) _ l r)
    obtain rfl : u = p y := Fin.ext e
    obtain ⟨w,mw,e⟩ := mem_image.mp mu
    exact p.injective e ▸ mw
  intro h x mx z mz y l r
  obtain ⟨_,px,rfl⟩ := mem_image.mp mx
  obtain ⟨x,ax,rfl⟩ := mem_image.mp px
  obtain ⟨_,pz,rfl⟩ := mem_image.mp mz
  obtain ⟨z,az,rfl⟩ := mem_image.mp pz
  let v := (⟨y,by omega⟩ : Fin n)
  have my : p.symm v ∈ away B a i := h _ ax _ az _ (by simpa [v] using l) (by simpa [v] using r)
  exact mem_image.mpr ⟨_,mem_image_of_mem p my,by simp [v]⟩

theorem away_turn (B : Sides n m) (a b x : Fin n) (i : Fin m) :
    x ∈ away B a i ↔ if a ∈ away B b i then x ∉ away B b i else x ∈ away B b i := by
  by_cases e : a ∈ B i <;> by_cases f : b ∈ B i <;> simp [away,e,f]

theorem runs_rotate (B : Sides n m) (a b : Fin n) (p : Fin n ≃ Fin n) (i : Fin m)
    (h : Runs B b p i) : Runs B a (rotate p a) i := by
  rw [runs_iff] at h ⊢
  intro x mx z mz y l r
  have k := turn_between (n:=n) (a:=(p a).val) (x:=(p x).val) (y:=(p y).val)
    (z:=(p z).val) l r (p x).isLt (p y).isLt (p z).isLt
  rw [away_turn B a b] at mx mz ⊢
  by_cases c : a ∈ away B b i
  · simp only [c,ite_true] at mx mz ⊢
    intro my
    rcases k with ⟨u,v,t|t⟩|⟨u,v,t|t⟩
    · exact mx (h _ c _ my _ t u)
    · exact mz (h _ my _ c _ v t.le)
    · exact mx (h _ c _ my _ u t)
    exact mz (h _ my _ c _ t v.le)
  simp only [c,ite_false] at mx mz ⊢
  rcases k with ⟨u,v,_⟩|⟨u,v,_⟩
  · exact h _ mx _ mz _ u v
  exact (c (h _ mz _ mx _ v.le u)).elim

theorem opening_at_any_anchor (B : Sides n m) (_valid : Proper B) (a : Fin n) (D : Finset (Fin m)) :
    CircleAfter B D ↔ ∃ p : Fin n ≃ Fin n, Starts p a ∧ ∀ i, i ∉ D → Runs B a p i := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨rotate p a,rotated ..,?_⟩
    intro i hi
    obtain ⟨b,_,m⟩ := h i hi
    exact runs_rotate B a b p i m
  rintro ⟨p,s,r⟩
  exact ⟨p,fun i m => ⟨a,s,r i m⟩⟩

end SplitDiversity
