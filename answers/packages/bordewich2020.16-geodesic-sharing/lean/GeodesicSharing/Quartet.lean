module
public import GeodesicSharing.Skeleton
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {a b c e u v : V}

theorem ham_sum (D : SplitData) (i : a ⊆ D.coords) (j : b ⊆ D.coords) :
    hamming D.w a b = ∑ t ∈ D.coords, if t ∈ delta a b then D.w t else 0 := by
  rw [← sum_filter]
  have eq : D.coords.filter (· ∈ delta a b) = delta a b := by
    ext t
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => delta_sub i j h
  rw [eq]
  rfl

def quartet (D : SplitData) (a b c e : V) :=
  ∑ t ∈ D.coords, if shows t a b c e then D.w t else 0

theorem quartet_pos (h : ∃ t ∈ D.coords, shows t a b c e) : 0 < quartet D a b c e := by
  obtain ⟨t,m,k⟩ := h
  unfold quartet
  rw [← sum_filter]
  exact sum_pos (fun i j => D.positive i (mem_filter.mp j).1) ⟨t,mem_filter.mpr ⟨m,k⟩⟩

theorem quartet_zero (h : ¬∃ t ∈ D.coords, shows t a b c e) : quartet D a b c e = 0 :=
  sum_eq_zero fun t m => ite_eq_right fun a => h ⟨t,m,a⟩

theorem quartet_balance (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) (he : e ∈ D.X) :
    let d := hamming D.w
    d a b + d c e + 2 * quartet D a b c e = d a c + d b e + 2 * quartet D a c b e := by
  dsimp only
  rw [ham_sum D (D.contained _ ha) (D.contained _ hb),
    ham_sum D (D.contained _ hc) (D.contained _ he),ham_sum D (D.contained _ ha) (D.contained _ hc),
    ham_sum D (D.contained _ hb) (D.contained _ he)]
  unfold quartet
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases x : i ∈ a <;> by_cases y : i ∈ b <;>
    by_cases z : i ∈ c <;> by_cases w : i ∈ e <;> simp [shows,x,y,z,w,two_mul]

theorem no_separation (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) (he : e ∈ D.X)
    (h : max (hamming D.w a c + hamming D.w b e) (hamming D.w a e + hamming D.w b c) ≤
      hamming D.w a b + hamming D.w c e) : ¬∃ i ∈ D.coords, shows i a b c e := by
  have k {u v} (hu : u ∈ D.X) (hv : v ∈ D.X) (r : ∃ i ∈ D.coords, shows i a b u v)
      (j : hamming D.w a u + hamming D.w b v ≤ hamming D.w a b + hamming D.w u v) :
      ∃ i ∈ D.coords, shows i a u b v := by
    by_contra n
    have eq := quartet_balance ha hb hu hv
    dsimp only at eq
    rw [quartet_zero n,mul_zero,add_zero] at eq
    exact j.not_gt ((lt_add_of_pos_right _ (mul_pos (by norm_num : (0:ℝ≥0)<2)
      (quartet_pos r))).trans_eq eq)
  intro r
  obtain ⟨l,m⟩ := max_le_iff.mp h
  apply D.weak _ ha _ hb _ hc _ he
  refine ⟨r,k hc he r l,k he hc ?_ ?_⟩
  · obtain ⟨i,t,j⟩ := r
    exact ⟨i,t,j.1,j.2.1.symm,by unfold shows at j;tauto⟩
  rwa [ham_symm D.w e c]

theorem median_delta (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) (he : e ∈ D.X)
    (h : ¬∃ i ∈ D.coords, shows i a b c e) :
    let u := maj a c e
    let v := maj e a b
    hamming D.w a u + hamming D.w u v + hamming D.w v b = hamming D.w a b ∧
    hamming D.w c u + hamming D.w u v + hamming D.w v e = hamming D.w c e ∧
    hamming D.w u v = quartet D a c b e := by
  have f (i) : ¬shows i a b c e := fun s => h ⟨i,by
    by_cases k : i ∈ a
    · exact D.contained _ ha k
    apply D.contained _ hc
    unfold shows at s
    tauto,s⟩
  have ordered {x y u v} (k : delta x u ⊆ delta x y) (l : delta u v ⊆ delta u y) :
      hamming D.w x u + hamming D.w u v + hamming D.w v y = hamming D.w x y := by
    rw [add_assoc,ham_add _ l,ham_add _ k]
  refine ⟨ordered ?_ ?_,ordered ?_ ?_,?_⟩
  all_goals try
    intro i
    have q := f i
    simp only [shows,mem_delta,mem_maj] at q ⊢
    grind only
  rw [ham_sum D (median_survives D _ _ _ ha hc he).1 (median_survives D _ _ _ he ha hb).1]
  refine sum_congr rfl ?_
  intro i _
  have iff : i ∈ delta (maj a c e) (maj e a b) ↔ shows i a c b e := by
    have q := f i
    simp only [shows,mem_delta,mem_maj] at q ⊢
    grind only
  simp only [iff]

end GeodesicSharing
