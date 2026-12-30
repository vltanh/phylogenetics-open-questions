module
public import GeodesicSharing.Pairing
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y z i j k : V} {Y Z : Finset V} {a : ℕ}

theorem minimal_bit (D : SplitData) (h : x ∈ D.X) (p : i ∈ D.X)
    (m : a ∈ delta x i ∩ delta x j) (n : a ∉ delta x k)
    (l : (delta x i ∩ delta x j).card ≤ (delta x i ∩ delta x k).card) :
    ∃ b ∈ D.coords, shows b x j i k := by
  have bad : ¬ delta x i ∩ delta x k ⊆ delta x i ∩ delta x j := by
    intro t
    rw [← eq_of_subset_of_card_le t l] at m
    exact n (mem_inter.mp m).2
  obtain ⟨b,u,v⟩ := not_subset.mp bad
  refine ⟨b,delta_sub (D.contained _ h) (D.contained _ p) (mem_inter.mp u).1,?_⟩
  simp only [mem_inter,mem_delta,shows] at u v ⊢
  tauto

theorem common_pair (D : SplitData) (x : V) (Y : Finset V)
    (hx : x ∈ D.X) (hy : Y ⊆ D.X) (hn : Y.Nonempty) :
    ∃ i ∈ Y, ∃ j ∈ Y, commonBits D.coords x Y = delta x i ∩ delta x j := by
  obtain ⟨⟨i,j⟩,m,w⟩ := exists_min_image (Y ×ˢ Y)
    (fun q => (delta x q.1 ∩ delta x q.2).card) (hn.product hn)
  obtain ⟨p,q⟩ := mem_product.mp m
  refine ⟨i,p,j,q,Subset.antisymm ?_ ?_⟩
  · intro a m
    exact mem_inter.mpr ⟨(mem_filter.mp m).2 _ p,(mem_filter.mp m).2 _ q⟩
  intro a m
  have r := delta_sub (D.contained _ hx) (D.contained _ (hy p)) (mem_inter.mp m).1
  refine mem_filter.mpr ⟨r,?_⟩
  intro k t
  by_contra n
  have b : (delta x j ∩ delta x i).card ≤ (delta x j ∩ delta x k).card := by
    rw [inter_comm (delta x j) (delta x i)]
    exact w (j,k) (mem_product.mpr ⟨q,t⟩)
  have e := minimal_bit D hx (hy q) (mem_inter.mpr (mem_inter.mp m).symm) n b
  have f := minimal_bit D hx (hy p) m n (w (i,k) (mem_product.mpr ⟨p,t⟩))
  apply D.weak _ hx _ (hy p) _ (hy q) _ (hy t)
  refine ⟨e,f,a,r,?_⟩
  simp only [mem_delta,mem_inter,shows] at n m ⊢
  tauto

theorem ham_shared (w : Nat → ℝ≥0) (x y z : V) :
    hamming w x y + hamming w x z =
      hamming w y z + (∑ a ∈ delta x y ∩ delta x z, w a) + ∑ a ∈ delta x y ∩ delta x z, w a := by
  have eq : delta x y ∪ delta x z = delta y z ∪ (delta x y ∩ delta x z) := by
    ext a;simp only [mem_delta,mem_union,mem_inter];tauto
  have dis : Disjoint (delta y z) (delta x y ∩ delta x z) := by
    rw [disjoint_left];intro a;simp only [mem_delta,mem_inter];tauto
  unfold hamming
  rw [← sum_union_inter,eq,sum_union dis]

theorem common_mono (s : Y ⊆ Z) : commonBits D.coords x Z ⊆ commonBits D.coords x Y :=
  fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,fun _ i => (mem_filter.mp m).2 _ (s i)⟩

theorem common_single (hx : x ∈ D.X) (hy : y ∈ D.X) :
    commonBits D.coords x {y} = delta x y := by
  ext i
  simp only [commonBits,mem_filter,mem_singleton,forall_eq,and_iff_right_iff_imp]
  exact fun a => delta_sub (D.contained _ hx) (D.contained _ hy) a

def joint (D : SplitData) (x : V) (Y : Finset V) : V := delta x (commonBits D.coords x Y)

theorem joint_delta (D : SplitData) (x : V) (Y : Finset V) :
    delta x (joint D x Y) = commonBits D.coords x Y := by
  ext a;simp only [joint,mem_delta];tauto

theorem joint_alive (hx : x ∈ D.X) (s : Y ⊆ D.X) (n : Y.Nonempty) :
    survives D (joint D x Y) := by
  obtain ⟨i,a,j,b,e⟩ := common_pair D x Y hx s n
  have k : joint D x Y = maj x i j := by
    ext u;simp only [joint,e,mem_maj,mem_inter,mem_delta];tauto
  rw [k]
  exact median_survives D _ _ _ hx (s a) (s b)

theorem joint_single (hx : x ∈ D.X) (hy : y ∈ D.X) : joint D x {y} = y := by
  ext a;simp only [joint,common_single hx hy,mem_delta];tauto

theorem tips_nonempty (t : Hierarchy) : (tips t).Nonempty := by
  induction t with
  | tip => exact singleton_nonempty _
  | join _ _ h _ => exact h.mono subset_union_left

theorem joint_path {t r : Hierarchy} (s : tips t ⊆ tips r) :
    depth D x r + hamming D.w (joint D x (tips r)) (joint D x (tips t)) = depth D x t := by
  have u : delta x (joint D x (tips r)) ⊆ delta x (joint D x (tips t)) := by
    rw [joint_delta,joint_delta];exact common_mono s
  simpa only [hamming,joint_delta,depth] using ham_add D.w u

end GeodesicSharing
