import ProfileDP.Profiles

namespace ProfileDP
noncomputable section

theorem response_mem {O I A : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (f : A → ℤ) :
    f ∈ responseFamily cost ↔ ∃ o, (fun a => low (fun i => cost o i a)) = f := by
  classical
  simp [responseFamily]

theorem response_shift {O I A : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (δ : A → ℤ) :
    responseFamily (fun o i a => cost o i a + δ a) =
      mapFamily (fun f => fun a => f a + δ a) (responseFamily cost) := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hf
    apply Finset.mem_image.mpr
    refine ⟨fun a => low (fun i => cost o i a), (response_mem _ _).mpr ⟨o, rfl⟩, ?_⟩
    funext a
    exact (low_shift (fun i => cost o i a) (δ a)).symm
  · intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hg
    apply (response_mem _ _).mpr
    refine ⟨o, ?_⟩
    funext a
    exact low_shift (fun i => cost o i a) (δ a)

theorem response_join {O O' I I' A : Type*} [Fintype O] [Fintype O']
    [Fintype I] [Nonempty I] [Fintype I'] [Nonempty I']
    (cost : O → I → A → ℤ) (cost' : O' → I' → A → ℤ) :
    responseFamily (fun (oo : O × O') (ii : I × I') a => cost oo.1 ii.1 a + cost' oo.2 ii.2 a) =
      sumFamily (responseFamily cost) (responseFamily cost') := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨⟨o, o'⟩, rfl⟩ := (response_mem _ _).mp hf
    apply Finset.mem_image.mpr
    refine ⟨(fun a => low (fun i => cost o i a), fun a => low (fun i => cost' o' i a)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨(response_mem _ _).mpr ⟨o, rfl⟩,
        (response_mem _ _).mpr ⟨o', rfl⟩⟩
    · funext a
      exact (low_product_sum (fun i => cost o i a) (fun i => cost' o' i a)).symm
  · intro hf
    obtain ⟨⟨f, g⟩, hfg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hf, hg⟩ := Finset.mem_product.mp hfg
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hf
    obtain ⟨o', rfl⟩ := (response_mem _ _).mp hg
    apply (response_mem _ _).mpr
    refine ⟨(o, o'), ?_⟩
    funext a
    exact low_product_sum (fun i => cost o i a) (fun i => cost' o' i a)

theorem response_forget_min {O I C A : Type*} [Fintype O]
    [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    (cost : O → I → C × A → ℤ) :
    responseFamily (fun o (ci : C × I) a => cost o ci.2 (ci.1, a)) =
      mapFamily (fun f => fun a => low (fun c : C => f (c, a))) (responseFamily cost) := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hf
    apply Finset.mem_image.mpr
    refine ⟨fun ca => low (fun i => cost o i ca), (response_mem _ _).mpr ⟨o, rfl⟩, ?_⟩
    funext a
    exact (low_product (fun c i => cost o i (c, a))).symm
  · intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hg
    apply (response_mem _ _).mpr
    refine ⟨o, ?_⟩
    funext a
    exact low_product (fun c i => cost o i (c, a))

theorem response_forget_max {O I C A : Type*} [Fintype O]
    [Fintype I] [Nonempty I] [Fintype C]
    (cost : C → O → I → A → ℤ) :
    responseFamily (fun (co : C × O) i a => cost co.1 co.2 i a) =
      unionFamily (fun c => responseFamily (cost c)) := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨⟨c, o⟩, rfl⟩ := (response_mem _ _).mp hf
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, (response_mem _ _).mpr ⟨o, rfl⟩⟩
  · intro hf
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hc
    exact (response_mem _ _).mpr ⟨(c, o), rfl⟩

theorem response_reindex {O I A B : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (ρ : B → A) :
    responseFamily (fun o i b => cost o i (ρ b)) =
      mapFamily (fun f => fun b => f (ρ b)) (responseFamily cost) := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hf
    exact Finset.mem_image.mpr ⟨_, (response_mem _ _).mpr ⟨o, rfl⟩, rfl⟩
  · intro hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hg
    exact (response_mem _ _).mpr ⟨o, rfl⟩

theorem constant_response_optimum {O I A : Type*} [Fintype O] [Nonempty O]
    [Fintype I] [Nonempty I] [Fintype A] [Nonempty A] (cost : O → I → ℤ) (v : ℤ) :
    Optimal (responseFamily (fun o i (_ : A) => cost o i)) v ↔
      high (fun o => low (cost o)) = v := by
  constructor
  · rintro ⟨⟨f, hf, hfv⟩, hbound⟩
    obtain ⟨o, rfl⟩ := (response_mem _ _).mp hf
    have hv : low (cost o) = v := by simpa [low_const] using hfv
    apply le_antisymm
    · apply high_le
      intro o'
      have ho' := hbound (fun _ : A => low (cost o'))
        ((response_mem _ _).mpr ⟨o', rfl⟩)
      simpa [low_const] using ho'
    · rw [← hv]
      exact le_high (fun o => low (cost o)) o
  · intro hh
    obtain ⟨o, ho⟩ := high_attained (fun o => low (cost o))
    refine ⟨⟨fun _ : A => low (cost o), (response_mem _ _).mpr ⟨o, rfl⟩, ?_⟩, ?_⟩
    · simpa [low_const, hh] using ho
    · intro f hf
      obtain ⟨o', rfl⟩ := (response_mem _ _).mp hf
      rw [low_const, ← hh]
      exact le_high (fun o => low (cost o)) o'

theorem root_response_optimum {O I : Type*} [Fintype O] [Nonempty O]
    [Fintype I] [Nonempty I] (cost : O → I → ℤ) (v : ℤ) :
    Optimal (responseFamily (fun o i (_ : PUnit) => cost o i)) v ↔
      high (fun o => low (cost o)) = v := by
  exact constant_response_optimum cost v

end
end ProfileDP
