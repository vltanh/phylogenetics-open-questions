import CertifiedInformation.Main

noncomputable section
namespace CertifiedInformation
open Finset

def FieldJet (F : Subfield ℝ) (x : Jet) : Prop := x.1 ∈ F ∧ x.2 ∈ F

theorem fieldJet_zero (F : Subfield ℝ) : FieldJet F jzero :=
  ⟨F.zero_mem, F.zero_mem⟩

theorem fieldJet_one (F : Subfield ℝ) : FieldJet F jone :=
  ⟨F.one_mem, F.zero_mem⟩

theorem fieldJet_add {F : Subfield ℝ} {x y : Jet}
    (hx : FieldJet F x) (hy : FieldJet F y) : FieldJet F (jadd x y) :=
  ⟨F.add_mem hx.1 hy.1, F.add_mem hx.2 hy.2⟩

theorem fieldJet_mul {F : Subfield ℝ} {x y : Jet}
    (hx : FieldJet F x) (hy : FieldJet F y) : FieldJet F (jmul x y) :=
  ⟨F.mul_mem hx.1 hy.1, F.add_mem (F.mul_mem hx.2 hy.1) (F.mul_mem hx.1 hy.2)⟩

theorem fieldJet_scale {F : Subfield ℝ} {a : ℝ} {x : Jet}
    (ha : a ∈ F) (hx : FieldJet F x) : FieldJet F (jscale a x) :=
  ⟨F.mul_mem ha hx.1, F.mul_mem ha hx.2⟩

theorem fieldJet_mix {F : Subfield ℝ} {a : ℝ} {x y : Jet}
    (ha : a ∈ F) (hx : FieldJet F x) (hy : FieldJet F y) :
    FieldJet F (jmix a x y) :=
  fieldJet_add (fieldJet_scale ha hx) (fieldJet_scale (F.sub_mem F.one_mem ha) hy)

theorem fieldJet_rates {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F) (j : ℕ) :
    FieldJet F (mutation θ j) ∧ FieldJet F (coalescence θ j) := by
  have hj : (j : ℝ) ∈ F := natCast_mem F j
  have hd := F.add_mem hθ hj
  exact ⟨⟨F.div_mem hθ hd, F.div_mem hj (F.pow_mem hd 2)⟩,
    ⟨F.div_mem hj hd, F.neg_mem (F.div_mem hj (F.pow_mem hd 2))⟩⟩

theorem fieldJet_jointF {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F)
    (f d r s k : ℕ) : FieldJet F (jointF θ f d r s k) := by
  induction f generalizing d r s k with
  | zero =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs <;> first | exact fieldJet_one F | exact fieldJet_zero F
      | succ d => exact fieldJet_zero F
  | succ f ih =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs <;> first | exact fieldJet_one F | exact fieldJet_zero F
      | succ d =>
          have he : active d r ∈ F :=
            F.div_mem (natCast_mem F r) (F.add_mem (natCast_mem F d) (natCast_mem F 2))
          have hb : both d r ∈ F :=
            F.div_mem (natCast_mem F (r*(r-1))) (natCast_mem F ((d+2)*(d+1)))
          by_cases hv : r ≤ d+2 ∧ k ≤ r
          · have hc := fieldJet_mul (fieldJet_rates hθ (d+1)).2
                (fieldJet_mix hb (ih d (r-1) s k) (ih d r s k))
            cases s with
            | zero => simpa only [jointF, if_pos hv] using fieldJet_add hc (fieldJet_zero F)
            | succ s =>
                have hl : FieldJet F (match k with
                    | 0 => jzero | k+1 => jointF θ f (d+1) (r-1) s k) := by
                  cases k
                  · exact fieldJet_zero F
                  · exact ih _ _ _ _
                have hm := fieldJet_mul (fieldJet_rates hθ (d+1)).1
                  (fieldJet_mix he hl (ih (d+1) r s k))
                have hh := fieldJet_add hc hm
                cases k <;> simpa only [jointF, if_pos hv] using! hh
          · simpa only [jointF, if_neg hv] using fieldJet_zero F

theorem fieldJet_sites {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F) (d s : ℕ) :
    FieldJet F (sites θ d s) := by
  have he : jointF θ (d+s) d 0 s 0 = sites θ d s := by
    simpa only [jetSum, Nat.zero_add, sum_range_one, Prod.eta] using!
      jointF_marginal θ (d+s) d 0 s (by omega)
  rw [← he]
  exact fieldJet_jointF hθ _ _ _ _ _

theorem fisher_mem {F : Subfield ℝ} {x : Jet} (hx : FieldJet F x) : fisher x ∈ F :=
  F.div_mem (F.pow_mem hx.2 2) hx.1

/-- The finite computations are rational operations: all endpoints remain
in every subfield containing the two input parameters. -/
theorem endpoints_in_subfield {F : Subfield ℝ} {θ z : ℝ}
    (hθ : θ ∈ F) (hz : z ∈ F) (d M : ℕ) :
    partialInfo (jointRow θ d) M ∈ F ∧ partialInfo (siteRow θ d) M ∈ F ∧
    partialInfo (gainRow θ d) M ∈ F ∧ errorBound θ z d M ∈ F := by
  have hj : ∀ s, jointRow θ d s ∈ F := fun s =>
    F.sum_mem (fun k hk => fisher_mem (fieldJet_jointF hθ (d+s) d (d+1) s k))
  have hs : ∀ s, siteRow θ d s ∈ F := fun s => fisher_mem (fieldJet_sites hθ d s)
  have hd : ∀ j, den θ z (j+1) ∈ F := fun j =>
    F.add_mem (natCast_mem F (j+1)) (F.mul_mem hθ (F.sub_mem F.one_mem hz))
  have hC : C θ d ∈ F := F.sum_mem (fun j hj =>
    F.div_mem F.one_mem (F.add_mem hθ (F.add_mem (natCast_mem F j) F.one_mem)))
  have hG : G θ z d ∈ F := F.prod_mem (fun j hj =>
    F.div_mem (natCast_mem F (j+1)) (hd j))
  have hL : L θ z d ∈ F := F.sum_mem (fun j hj => F.div_mem (F.mul_mem hθ hz) (hd j))
  have hV : V θ z d ∈ F := F.sum_mem (fun j hj =>
    F.div_mem (F.mul_mem (F.mul_mem hθ hz)
      (F.add_mem hθ (F.add_mem (natCast_mem F j) F.one_mem))) (F.pow_mem (hd j) 2))
  refine ⟨F.sum_mem (fun s hs => hj s), F.sum_mem (fun s hs' => hs s),
    F.sum_mem (fun s hs' => F.sub_mem (hj s) (hs s)), ?_⟩
  exact F.div_mem
    (F.mul_mem hG (F.add_mem (F.pow_mem hC 2)
      (F.div_mem (F.add_mem (F.pow_mem hL 2) hV) (F.pow_mem hθ 2)))) (F.pow_mem hz (M+1))

theorem rational_endpoints (θ z : ℚ) (d M : ℕ) :
    (∃ q : ℚ, (q : ℝ) = partialInfo (jointRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = partialInfo (siteRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = partialInfo (gainRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = errorBound θ z d M) := by
  let F : Subfield ℝ := (Rat.castHom ℝ).fieldRange
  have hθ : (θ : ℝ) ∈ F := RingHom.mem_fieldRange_self _ θ
  have hz : (z : ℝ) ∈ F := RingHom.mem_fieldRange_self _ z
  have he := endpoints_in_subfield hθ hz d M
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩

end CertifiedInformation
