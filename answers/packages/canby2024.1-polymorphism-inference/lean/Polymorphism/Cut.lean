module
public import Polymorphism.Names
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B C k : ℕ}

def byCount (kind : Similarity) (a b i : ℕ) : ℝ :=
  match kind with
  | .exactMatch => if i = a ∧ i = b then 1 else 0
  | .jaccard => (i : ℝ) / (a + b - (i : ℝ))
  | .independentDraw => (i : ℝ) / ((a : ℝ)*b)

lemma scoreCount {X : Type} [DecidableEq X] (kind : Similarity) (A D : Finset X) :
    score kind A D = byCount kind A.card D.card (A ∩ D).card := by
  cases kind with
  | exactMatch =>
    have eq : (A ∩ D).card = A.card ∧ (A ∩ D).card = D.card ↔ A = D := by
      constructor
      · rintro ⟨h,g⟩
        exact (eq_of_subset_of_card_le inter_subset_left h.ge).symm.trans
          (eq_of_subset_of_card_le inter_subset_right g.ge)
      rintro rfl
      simp
    simp only [score,byCount,eq]
  | jaccard =>
    have eq := card_union_add_card_inter A D
    have e : ((A ∪ D).card : ℝ) + (A ∩ D).card = (A.card : ℝ) + D.card := by
      exact_mod_cast eq
    unfold score byCount
    rw [← e, add_sub_cancel_right]
  | independentDraw => rfl

lemma countMono (kind : Similarity) (a b i j : ℕ)
    (h : i ≤ j) (ha : j ≤ a) (hb : j ≤ b) :
    0 ≤ byCount kind a b i ∧ byCount kind a b i ≤ byCount kind a b j ∧
      byCount kind a b j ≤ 1 := by
  have hi : (i : ℝ) ≤ j := by exact_mod_cast h
  have ax : (j : ℝ) ≤ a := by exact_mod_cast ha
  have bx : (j : ℝ) ≤ b := by exact_mod_cast hb
  have ni : (0:ℝ) ≤ i := by positivity
  cases kind with
  | exactMatch =>
    unfold byCount
    split_ifs <;> norm_num
    omega
  | jaccard =>
    unfold byCount
    refine ⟨div_nonneg ni (by linarith),?_,?_⟩
    · by_cases hj : j = 0
      · have : i = 0 := by omega
        simp [this,hj]
      have pos : (0:ℝ) < j := by positivity
      exact div_le_div₀ (by positivity) hi (by linarith) (by linarith)
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  | independentDraw =>
    unfold byCount
    refine ⟨by positivity,div_le_div_of_nonneg_right hi (by positivity),?_⟩
    apply div_le_one_of_le₀ _ (by positivity)
    by_cases hj : j = 0
    · rw [hj,Nat.cast_zero]; positivity
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    exact ax.trans (le_mul_of_one_le_right (by positivity) hb1)

def shared (k : ℕ) (A : Finset (Label B)) :=
  (A.filter fun z => z.val ≤ k).image Fin.val

def masked (kind : Similarity) (k : ℕ) (x y : State B) : ℝ :=
  match x,y with
  | .inl (A,_), .inl (D,_) =>
    byCount kind A.card D.card (shared k A ∩ shared k D).card
  | _, _ => 0

lemma sharedSmall (k : ℕ) (A : Finset (Label B)) : (shared k A).card ≤ A.card :=
  card_image_le.trans (card_filter_le _ _)

lemma maskMono (kind : Similarity) (k l : ℕ) (h : k ≤ l) (x y : State B) :
    0 ≤ masked kind k x y ∧ masked kind k x y ≤ masked kind l x y ∧
      masked kind l x y ≤ 1 := by
  rcases x with ⟨A,c⟩|x <;> rcases y with ⟨D,d⟩|y <;> simp [masked]
  have up (S : Finset (Label B)) : shared k S ⊆ shared l S :=
    image_mono Fin.val (fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans h⟩)
  exact countMono kind _ _ _ _ (card_le_card (inter_subset_inter (up A) (up D)))
    ((card_le_card inter_subset_left).trans (sharedSmall _ _))
    ((card_le_card inter_subset_right).trans (sharedSmall _ _))

lemma sharedImage (w : Window B k) (A : Finset (Label B)) (n : Fin (B+1))
    (h : valid w A n) :
    shared k A = (A.image (nameAt w)).filter (fun z => z ≤ k) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨m,le⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image.mpr ⟨a,m,by simp [nameAt,le]⟩,le⟩
  intro hz
  obtain ⟨hz,le⟩ := mem_filter.mp hz
  obtain ⟨a,m,rfl⟩ := mem_image.mp hz
  have low : a.val ≤ k := by
    have u := h.2 a m
    unfold nameAt at le
    unfold usable at u
    split_ifs at le <;> omega
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨m,low⟩,by simp [nameAt,low]⟩

lemma syncCut (w : Window B k) (v : Window C k) (A : Finset (Label B)) (n : Fin (B+1))
    (D : Finset (Label C)) (d : Fin (C+1))
    (link : sync w v (.inl (A,n)) (.inl (D,d))) :
    A.card = D.card ∧ shared k A = shared k D := by
  rcases link with h|⟨A',n',D',d',e,e',h,g,_,eq⟩
  · cases h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj e)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj e')
  constructor
  · rw [← card_image_iff.mpr (usable_inj w _ _ h),eq,card_image_iff.mpr (usable_inj v _ _ g)]
  rw [sharedImage _ _ _ h,sharedImage _ _ _ g,eq]

end Polymorphism
