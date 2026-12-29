module
public import SplitFilter

@[expose] public section
namespace Macaron
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ordered pairs of distinct branches other than the incoming branch. -/
def otherPairs (i : I) : Finset (I × I) :=
  univ.filter (fun p => p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2)

def excess (d : I → I → ℤ) (i : I) (p : I × I) : ℤ := d i p.1 + d i p.2 - d p.1 p.2

def limb2 (d : I → I → ℤ) (i : I) (room : (otherPairs i).Nonempty) : ℤ :=
  ((otherPairs i).image (excess d i)).min' (room.image _)

theorem limb2_le (d : I → I → ℤ) (i : I) (room : (otherPairs i).Nonempty)
    {a b : I} (ai : a ≠ i) (bi : b ≠ i) (ab : a ≠ b) :
    limb2 d i room ≤ d i a + d i b - d a b := by
  apply min'_le _ (excess d i (a,b))
  exact mem_image_of_mem _ (by simp [otherPairs,ai,bi,ab])

theorem le_limb2 (d : I → I → ℤ) (i : I) (room : (otherPairs i).Nonempty) (k : ℤ)
    (h : ∀ a b, a ≠ i → b ≠ i → a ≠ b → k ≤ d i a + d i b - d a b) :
    k ≤ limb2 d i room := by
  apply le_min'
  intro t ht
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  simp only [otherPairs,mem_filter,mem_univ,true_and] at hab
  exact h a b hab.1 hab.2.1 hab.2.2

/-- The intrinsic doubled limb is at most three when two distinct nearby
ports lie within distance two and all different ports are positively separated. -/
theorem limb2_bounds (d : I → I → ℤ) (i : I) (room : (otherPairs i).Nonempty)
    (tri : ∀ a b, d a b ≤ d i a + d i b)
    (w : ∃ a b, a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ d i a ≤ 2 ∧ d i b ≤ 2 ∧ 1 ≤ d a b) :
    0 ≤ limb2 d i room ∧ limb2 d i room ≤ 3 := by
  obtain ⟨a,b,ai,bi,ab,da,db,sep⟩ := w
  exact ⟨le_limb2 d i room 0 (fun x y _ _ _ => by have := tri x y; omega),by
    have := limb2_le d i room ai bi ab; omega⟩

theorem zero_junction (i : I) (room : (otherPairs i).Nonempty) :
    limb2 (fun _ _ => 0) i room = 0 := by
  have copy := room
  obtain ⟨⟨a,b⟩,hab⟩ := copy
  simp only [otherPairs,mem_filter,mem_univ,true_and] at hab
  apply le_antisymm (limb2_le _ i room hab.1 hab.2.1 hab.2.2)
  exact le_limb2 _ i room 0 (by intros; decide)

/-- Moving the observation point on each branch adds exactly twice its incoming
arm length to the minimum three-point contrast, even for ties. -/
theorem limb_shift (D d : I → I → ℤ) (arm : I → ℤ) (i : I)
    (room : (otherPairs i).Nonempty)
    (decomp : ∀ a b, a ≠ b → D a b = arm a + d a b + arm b) :
    limb2 D i room = 2*arm i + limb2 d i room := by
  have vals : ∀ p ∈ otherPairs i, excess D i p = 2*arm i + excess d i p := by
    rintro ⟨a,b⟩ h
    simp only [otherPairs,mem_filter,mem_univ,true_and] at h
    unfold excess
    rw [decomp i a h.1.symm,decomp i b h.2.1.symm,decomp a b h.2.2]
    ring
  have atMin (f : I → I → ℤ) : ∃ p ∈ otherPairs i, excess f i p = limb2 f i room :=
    mem_image.mp (min'_mem _ _)
  obtain ⟨p,hp,ep⟩ := atMin d
  obtain ⟨q,hq,eq⟩ := atMin D
  have upper := min'_le ((otherPairs i).image (excess D i)) _ (mem_image_of_mem _ hp)
  have lower := min'_le ((otherPairs i).image (excess d i)) _ (mem_image_of_mem _ hq)
  change limb2 D i room ≤ excess D i p at upper
  change limb2 d i room ≤ excess d i q at lower
  rw [vals p hp,ep] at upper
  apply le_antisymm upper
  rw [← eq,vals q hq]
  omega

/-- A single edge has the length of one bridge plus three per diamond.
The integer parts of two endpoint limbs contribute at most two in total. -/
def internalCount (left right cross : ℤ) := (left/2 + right/2 - cross - 1)/3
def pendantCount (twice : ℤ) := (twice/2 - 1)/3

theorem internal_count {a b t l r : ℤ} (hl : 0 ≤ l ∧ l ≤ 3) (hr : 0 ≤ r ∧ r ≤ 3) :
    internalCount (2*(a+1+3*t)+l) (2*(b+1+3*t)+r) (a+1+3*t+b) = t := by
  unfold internalCount; omega

theorem pendant_count {t l : ℤ} (h : 0 ≤ l ∧ l ≤ 3) :
    pendantCount (2*(1+3*t)+l) = t := by unfold pendantCount; omega

/-- Decode one internal edge directly from the observed matrices on the two
incident stars and a cross distance. Arm decompositions hold only off diagonal. -/
theorem decode_internal {J : Type*} [Fintype J] [DecidableEq J]
    (L d : I → I → ℤ) (R e : J → J → ℤ) (a : I → ℤ) (b : J → ℤ)
    (i : I) (j : J) (ri : (otherPairs i).Nonempty) (rj : (otherPairs j).Nonempty)
    (hl : ∀ x y, x ≠ y → L x y = a x + d x y + a y)
    (hr : ∀ x y, x ≠ y → R x y = b x + e x y + b y)
    (bl : 0 ≤ limb2 d i ri ∧ limb2 d i ri ≤ 3) (br : 0 ≤ limb2 e j rj ∧ limb2 e j rj ≤ 3)
    (left right t : ℤ) (al : a i = left+1+3*t) (ar : b j = right+1+3*t) :
    internalCount (limb2 L i ri) (limb2 R j rj) (left+1+3*t+right) = t := by
  rw [limb_shift L d a i ri hl,limb_shift R e b j rj hr,al,ar]
  exact internal_count bl br

theorem decode_pendant (D d : I → I → ℤ) (arm : I → ℤ) (i : I)
    (r : (otherPairs i).Nonempty) (h : ∀ x y, x ≠ y → D x y = arm x + d x y + arm y)
    (bound : 0 ≤ limb2 d i r ∧ limb2 d i r ≤ 3) (t : ℤ) (atTip : arm i = 1+3*t) :
    pendantCount (limb2 D i r) = t := by
  rw [limb_shift D d arm i r h,atTip]; exact pendant_count bound

end Macaron
