module

public import QuartetBlob.WorstCase
public import QuartetBlob.Masks
public import QuartetBlob.Overlap

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob Finset

variable {n k a b cap : ℕ} [NeZero n] {P : Drawing}

lemma edge_budget (a b : ℕ) : (imageSet n {(a,b)}).card ≤ 4 := by
  let ps := options n a ×ˢ options n b
  have sub : imageSet n {(a,b)} ⊆ ps.image (fun i => key i.1 i.2) := by
    intro e h
    obtain ⟨w,u⟩ := mem_imageSet.mp h
    obtain ⟨⟨d,i,rfl⟩,_⟩ := mem_imageAt.mp u
    obtain rfl := mem_singleton.mp i
    exact mem_image.mpr ⟨(pos n (lift w a),pos n (lift w b)),mem_product.mpr
      ⟨possibilities ⟨w,rfl⟩,possibilities ⟨w,rfl⟩⟩,rfl⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  unfold ps
  rw [card_product]
  exact Nat.mul_le_mul (option_limit n a) (option_limit n b)

lemma interval_budget (hc : FullRange n cap) (v : b ≤ cap)
    (g : Region cap a b P k) : (imageSet n P).card + 4 ≤ 4*k := by
  induction g with
  | @border a b h =>
    have e : imageSet n {(a,b)} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x i
      obtain ⟨w,u⟩ := mem_imageSet.mp i
      obtain ⟨⟨d,l,rfl⟩,j⟩ := mem_imageAt.mp u
      obtain rfl := mem_singleton.mp l
      have z := border_width w h
      have s : a ≤ b := by unfold Border at h;omega
      have := (region_key _ _ (lift_mono w s) (lift_upper w hc v)).mp j
      omega
    rw [e,card_empty]
  | @join a b c L R j k l r _ ih jh =>
    have x := ih ((segment_bounds r).1.le.trans v)
    have z := jh v
    have eq := union_image (n:=n) a b (L,j) (R,k)
    simp only [merge] at eq
    rw [eq]
    have m := edge_budget (n:=n) a b
    have u := card_union_le (imageSet n {(a,b)}) (imageSet n L)
    have s := card_union_le (imageSet n {(a,b)} ∪ imageSet n L) (imageSet n R)
    omega


theorem linear_keys (hn : 4 ≤ n) (h : Polygon n P k) :
    (imageSet n P).card + 12 ≤ 4 * (n + (hybrids P).card) ∧
    (imageSet n P).card + 12 ≤ 8*n := by
  have cost := hybrid_count h
  obtain ⟨c,hc,r⟩ := h
  have le : k+1 ≤ 2*n := by
    suffices ∀ {a b Z v}, Region c a b Z v → v + a ≤ b by
      have := this r
      unfold FullRange at hc;omega
    intro a b Z v u
    induction u with
    | border w => unfold Border at w;omega
    | join _ _ _ _ _ => omega
  cases r with
  | border g => unfold FullRange at hc;unfold Border at g;omega
  | @join _ _ _ L R i j u v _ =>
    have l := interval_budget hc (segment_bounds v).1.le u
    have y := interval_budget hc le_rfl v
    have e : imageSet n {(0,c)} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z m
      obtain ⟨w,g⟩ := mem_imageSet.mp m
      obtain ⟨⟨d,p,rfl⟩,f⟩ := mem_imageAt.mp g
      obtain rfl := mem_singleton.mp p
      have a := (region_key _ _ (lift_mono w (Nat.zero_le c)) (lift_upper w hc le_rfl)).mp f
      have := lifting w 0
      have := lifting w c
      unfold FullRange at hc;omega
    have eq := union_image (n:=n) 0 c (L,i) (R,j)
    simp only [merge,e,empty_union] at eq
    rw [eq]
    have z := card_union_le (imageSet n L) (imageSet n R)
    omega


variable {Ω : Type} [Fintype Ω] {m : ℕ}

omit [NeZero n] in
lemma miss_rate (wt : Ω → ℝ) (D : Ω → Support n) (e : Key n)
    (m : ℕ) :
    (∑ sample : Fin m → Ω, if e ∈ Finset.univ.biUnion (fun j => D (sample j)) then 0
       else ∏ j, wt (sample j)) =
    (∑ x, if e ∈ D x then 0 else wt x)^m := by
  classical
  let f (_j : Fin m) (x : Ω) := if e ∉ D x then wt x else 0
  have v (sample : Fin m → Ω) :
      (if e ∈ Finset.univ.biUnion (fun j => D (sample j)) then 0
        else ∏ j, wt (sample j)) = ∏ j, f j (sample j) := by
    unfold f
    rw [Fintype.prod_ite_zero]
    simp only [mem_biUnion,mem_univ,true_and]
    split_ifs <;> grind
  simp_rw [v]
  rw [← Fintype.prod_sum f]
  simp [f,ite_not]

theorem support_upper (hn : 4 ≤ n) (h : Polygon n P k)
    (m : ℕ) (wt : Ω → ℝ) (pos : ∀ x, 0 ≤ wt x) (total : ∑ x, wt x = 1)
    (D : Ω → Support n) (ok : ∀ x, D x ⊆ imageSet n P)
    (t : ℝ) (hi : t ≤ 1)
    (prob : ∀ e ∈ imageSet n P, t ≤ ∑ x, if e ∈ D x then wt x else 0) :
    (∑ sample : Fin m → Ω, if Finset.univ.biUnion (fun j => D (sample j)) = imageSet n P then
       0 else ∏ j, wt (sample j)) ≤ 8 * (n:ℝ) * (1-t)^m := by
  classical
  let loss (e : Key n) (s : Fin m → Ω) :=
    if e ∈ Finset.univ.biUnion (fun j => D (s j)) then (0:ℝ) else ∏ j, wt (s j)
  have low (e s) : 0 ≤ loss e s := by
    unfold loss
    split
    · exact le_rfl
    exact prod_nonneg (by intros;apply pos)
  calc
    _ ≤ ∑ s : Fin m → Ω, ∑ e ∈ imageSet n P, loss e s := by
      refine sum_le_sum fun s _ => ?_
      split
      · exact sum_nonneg (fun _ _ => low _ _)
      rename_i ne
      have sub : Finset.univ.biUnion (fun j => D (s j)) ⊆ imageSet n P :=
        biUnion_subset.mpr (fun _ _ => ok _)
      obtain ⟨e,r,y⟩ := (ssubset_iff_of_subset sub).mp (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      have z := single_le_sum (f:=fun x => loss x s) (fun _ _ => low _ s) r
      simpa only [loss,ite_eq_right y] using z
    _ ≤ (imageSet n P).card • (1-t)^m := by
      rw [sum_comm]
      apply sum_le_card_nsmul
      intro e he
      unfold loss
      rw [miss_rate]
      have l : (∑ x, if e ∈ D x then 0 else wt x) +
          (∑ x, if e ∈ D x then wt x else 0) = 1 := by
        rw [←sum_add_distrib,←total]
        apply sum_congr rfl
        intro x _
        split <;> simp
      apply pow_le_pow_left₀ (sum_nonneg (by intro x _;split <;> simp [pos]))
      linarith [prob e he]
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hi) _)
      have b : (imageSet n P).card ≤ 8*n := by have := (linear_keys hn h).2;omega
      exact_mod_cast b

end QuartetBlobProof
