module
public import GeodesicSharing.Glue
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z a b c v : V} {D : SplitData} {w : Nat → ℝ≥0} {i j : Nat}

@[simp] theorem mem_delta : i ∈ delta x y ↔ ¬(i ∈ x ↔ i ∈ y) := by
  simp only [delta,mem_union,mem_sdiff]
  tauto

theorem delta_ne (h : x ≠ y) : (delta x y).Nonempty := by
  by_contra k
  exact h (by ext i;simpa using (show i ∉ delta x y from fun m => k ⟨i,m⟩))

theorem delta_symm (x y : V) : delta x y = delta y x := union_comm ..

@[simp] theorem delta_self (x : V) : delta x x = ∅ := by simp [delta]

theorem delta_sub (a : x ⊆ v) (b : y ⊆ v) : delta x y ⊆ v := by
  intro i m
  have := mem_delta.mp m
  by_cases h : i ∈ x
  · exact a h
  exact b (by tauto)

theorem diff_triangle (x y z : V) : delta x z ⊆ delta x y ∪ delta y z := by
  intro i
  simp only [mem_delta,mem_union]
  tauto

theorem ham_symm (w : Nat → ℝ≥0) (x y) : hamming w x y = hamming w y x := by
  rw [hamming,hamming,delta_symm]

@[simp] theorem ham_self (w : Nat → ℝ≥0) (x) : hamming w x x = 0 := by simp [hamming]

theorem ham_tri (w : Nat → ℝ≥0) (x y z) : hamming w x z ≤ hamming w x y + hamming w y z :=
  (sum_le_sum_of_subset (f := w) (diff_triangle x y z)).trans
    (le_self_add.trans_eq (sum_union_inter ..))

theorem ham_pos (D : SplitData) (a : x ⊆ D.coords) (b : y ⊆ D.coords) (n : x ≠ y) :
    0 < hamming D.w x y := sum_pos (fun _ m => D.positive _ (delta_sub a b m)) (delta_ne n)

theorem SplitData.metric (D : SplitData) : validMetric D.X (hamming D.w) :=
  ⟨fun x i y j => ⟨fun e => by
    by_contra n
    exact (ham_pos D (D.contained _ i) (D.contained _ j) n).ne' e,
    fun e => by rw [e,ham_self]⟩,
    fun _ _ _ _ => ham_symm ..,fun _ _ _ _ _ _ => ham_tri ..⟩

theorem ham_add (w : Nat → ℝ≥0) (s : delta x y ⊆ delta x z) :
    hamming w x y + hamming w y z = hamming w x z := by
  have a : delta y z = delta x z \ delta x y := by
    ext i
    have k := @s i
    simp only [mem_sdiff,mem_delta] at *
    tauto
  unfold hamming
  rw [a,add_comm,sum_sdiff s]

@[simp] theorem mem_maj : i ∈ maj x y z ↔
    (i ∈ x ∧ i ∈ y) ∨ (i ∈ x ∧ i ∈ z) ∨ (i ∈ y ∧ i ∈ z) := by
  simp [maj]

def Coherent (D : SplitData) (v : V) :=
  v ⊆ D.coords ∧ ∀ j ∈ D.coords, ∀ k ∈ D.coords, j ≠ k →
    ∃ x ∈ D.X, (j ∈ v ↔ j ∈ x) ∧ (k ∈ v ↔ k ∈ x)

def Oct (D : SplitData) (v c : V) :=
  c ⊆ D.coords ∧ c.card = 4 ∧
    (∀ x ∈ D.X, ((delta x v) ∩ c).card = 2) ∧
    (D.X.image fun x => (delta x v) ∩ c).card = 6

theorem alive : survives D v ↔ Coherent D v ∧ ∀ c, ¬Oct D v c := by
  simp only [Coherent,survives,Oct,not_exists,and_assoc]

theorem Oct.gates (o : Oct D v c) :
    (D.X.image fun x => (delta x v) ∩ c) = c.powersetCard 2 := by
  apply eq_of_subset_of_card_le
  · intro a m
    obtain ⟨x,i,rfl⟩ := mem_image.mp m
    exact mem_powersetCard.mpr ⟨inter_subset_right,o.2.2.1 _ i⟩
  rw [card_powersetCard,o.2.1,o.2.2.2]
  decide

theorem Oct.gate (o : Oct D v c) (s : a ⊆ c) (h : a.card = 2) :
    ∃ x ∈ D.X, delta x v ∩ c = a := by
  have t := mem_powersetCard.mpr ⟨s,h⟩
  rw [← o.gates] at t
  exact mem_image.mp t

theorem median_survives (D : SplitData) (a b c : V)
    (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) : survives D (maj a b c) := by
  apply alive.mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i m
    rcases mem_maj.mp m with p|p|p
    · exact D.contained a ha p.1
    · exact D.contained a ha p.1
    exact D.contained b hb p.1
  · intro i _ j _ _
    by_cases h : (i ∈ maj a b c ↔ i ∈ a) ∧ (j ∈ maj a b c ↔ j ∈ a)
    · exact ⟨a,ha,h⟩
    by_cases k : (i ∈ maj a b c ↔ i ∈ b) ∧ (j ∈ maj a b c ↔ j ∈ b)
    · exact ⟨b,hb,k⟩
    refine ⟨c,hc,?_⟩
    simp only [mem_maj] at *
    grind
  intro s o
  let F := fun x => delta x (maj a b c) ∩ s
  have u : Disjoint (F a) (F b) := by
    rw [disjoint_left];simp only [F,mem_inter,mem_delta,mem_maj];grind
  have t : Disjoint (F a ∪ F b) (F c) := by
    rw [disjoint_left];simp only [F,mem_union,mem_inter,mem_delta,mem_maj];grind
  have l : F a ∪ F b ∪ F c ⊆ s :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have i := card_le_card l
  rw [card_union_of_disjoint t,card_union_of_disjoint u,o.2.1] at i
  have h (x) (m : x ∈ D.X) : (F x).card = 2 := o.2.2.1 _ m
  rw [h a ha,h b hb,h c hc] at i
  omega

theorem terminal_alive (h : x ∈ D.X) : survives D x := by
  simpa [maj] using median_survives D x x x h h h

end GeodesicSharing
