module

public import RateThreshold.Zeros
public import RateThreshold.HighDefs

@[expose] public section
namespace RateThreshold

theorem row_add (p q : ExpRow) (x : ℝ) :
    rowEval (p ++ q) x = rowEval p x + rowEval q x := by
  simp [rowEval]

theorem row_mul (p q : ExpRow) (x : ℝ) :
    rowEval (convolution p q) x = rowEval p x * rowEval q x := by
  have term (t : ℝ × ℝ) :
      rowEval (q.map fun u => (t.1*u.1,t.2+u.2)) x =
        t.1 * Real.exp (t.2*x) * rowEval q x := by
    unfold rowEval
    rw [List.map_map, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply,add_mul,Real.exp_add]
    ring
  induction p with
  | nil => simp [convolution,rowEval]
  | cons t p ih =>
    rw [convolution,List.flatMap_cons,row_add,term]
    rw [convolution] at ih
    rw [ih]
    simp [rowEval,add_mul]

theorem row_sign (p : ExpRow) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → (rowEval p x < 0 ↔ rowEval p y < 0) := by
  rcases row_zeros p with h|h
  · exact ⟨∅,Set.finite_empty,fun x y _ => by rw [h x,h y]⟩
  refine ⟨_,h,?_⟩
  have cont : Continuous (rowEval p) :=
    continuous_iff_continuousAt.mpr fun x => (row_derivative p x).continuousAt
  have lock (x y : ℝ) (hs : sameRegion {r | rowEval p r = 0} x y)
      (hx : rowEval p x < 0) : rowEval p y < 0 := by
    by_contra! hy
    rcases le_total x y with a|a
    · obtain ⟨r,⟨l,u⟩,z⟩ := intermediate_value_Icc a cont.continuousOn
        (show (0:ℝ) ∈ Set.Icc (rowEval p x) (rowEval p y) from ⟨hx.le,hy⟩)
      exact hx.ne ((le_antisymm l ((hs r z).2.mpr u)) ▸ z)
    · obtain ⟨r,⟨l,u⟩,z⟩ := intermediate_value_Icc' a cont.continuousOn
        (show (0:ℝ) ∈ Set.Icc (rowEval p x) (rowEval p y) from ⟨hx.le,hy⟩)
      exact hx.ne ((le_antisymm u ((hs r z).1.mpr l)) ▸ z)
  exact fun x y hs => ⟨lock x y hs,lock y x fun r hr =>
    ⟨(hs r hr).1.symm,(hs r hr).2.symm⟩⟩

theorem piece_sign {f : ℝ → ℝ} (h : finitePieces f) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → (f x < 0 ↔ f y < 0) := by
  obtain ⟨s,P,hs,hP,agree⟩ := h
  choose Z hZ eq using row_sign
  refine ⟨s ∪ ⋃ p ∈ P, Z p, hs.union (hP.biUnion fun p _ => hZ p),?_⟩
  intro x y r
  obtain ⟨p,hp,u,v⟩ := agree x y (fun a ha => r a (.inl ha))
  rw [u,v]
  exact eq p x y (fun a ha => r a (.inr (Set.mem_biUnion hp ha)))

theorem gate_pieces {f : ℝ → ℝ} (h : ByGates f) : finitePieces f := by
  induction h with
  | exponential a b =>
    exact ⟨∅,{[(a,b)]},Set.finite_empty,Set.finite_singleton _,fun _ _ _ =>
      ⟨[(a,b)],rfl,by simp [rowEval],by simp [rowEval]⟩⟩
  | add _ _ ih jh =>
    obtain ⟨s,P,hs,hP,one⟩ := ih
    obtain ⟨t,Q,ht,hQ,two⟩ := jh
    refine ⟨s ∪ t,Set.image2 (· ++ ·) P Q,hs.union ht,Set.Finite.image2 _ hP hQ,?_⟩
    intro x y h
    obtain ⟨p,hp,a,b⟩ := one x y (fun z hz => h z (.inl hz))
    obtain ⟨q,hq,c,d⟩ := two x y (fun z hz => h z (.inr hz))
    exact ⟨p++q,⟨p,hp,q,hq,rfl⟩,by simp only [row_add,a,c],by simp only [row_add,b,d]⟩
  | mul _ _ ih jh =>
    obtain ⟨s,P,hs,hP,one⟩ := ih
    obtain ⟨t,Q,ht,hQ,two⟩ := jh
    refine ⟨s ∪ t,Set.image2 convolution P Q,hs.union ht,Set.Finite.image2 _ hP hQ,?_⟩
    intro x y h
    obtain ⟨p,hp,a,b⟩ := one x y (fun z hz => h z (.inl hz))
    obtain ⟨q,hq,c,d⟩ := two x y (fun z hz => h z (.inr hz))
    exact ⟨convolution p q,⟨p,hp,q,hq,rfl⟩,by simp only [row_mul,a,c],by simp only [row_mul,b,d]⟩
  | @pick u f g _ _ _ kh ih jh =>
    obtain ⟨s,P,hs,hP,one⟩ := ih
    obtain ⟨t,Q,ht,hQ,two⟩ := jh
    obtain ⟨w,hw,select⟩ := piece_sign kh
    refine ⟨w ∪ (s ∪ t),P ∪ Q,hw.union (hs.union ht),hP.union hQ,?_⟩
    intro x y h
    have z := select x y (fun r hr => h r (.inl hr))
    by_cases b : u x < 0
    · simp only [b,z.mp b, ↓reduceIte]
      obtain ⟨p,hp,e⟩ := one x y (fun r hr => h r (.inr (.inl hr)))
      exact ⟨p,.inl hp,e⟩
    · simp only [b,mt z.mpr b, ↓reduceIte]
      obtain ⟨q,hq,e⟩ := two x y (fun r hr => h r (.inr (.inr hr)))
      exact ⟨q,.inr hq,e⟩

theorem finite_phases {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ) (h : ∀ i, ByGates (f i)) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → ∀ i, (f i x < 0 ↔ f i y < 0) := by
  choose Z hZ eq using fun i => piece_sign (gate_pieces (h i))
  refine ⟨⋃ i, Z i, Set.finite_iUnion hZ,?_⟩
  exact fun x y e i => eq i x y fun r hr => e r (Set.mem_iUnion.mpr ⟨i,hr⟩)

theorem filter_phases {ι : Type*} [Finite ι] (W A : ι → ℝ → ℝ) (D C : ℝ → ℝ)
    (hW : ∀ i, ByGates (W i)) (hA : ∀ i, ByGates (A i))
    (hD : ByGates D) (hC : ByGates C) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ x y, sameRegion s x y → ∀ i,
      (retained (W i x) (D x) (C x) (A i x < 0) ↔
       retained (W i y) (D y) (C y) (A i y < 0)) := by
  have neg : ByGates (fun _ => -1) := by simpa using ByGates.exponential (-1) 0
  let margin (i : ι) (x : ℝ) := W i x + -1*(C x*D x)
  have hm : ∀ i, ByGates (margin i) :=
    fun i => (hW i).add (neg.mul (hC.mul hD))
  obtain ⟨s,hs,es⟩ := finite_phases A hA
  obtain ⟨t,ht,et⟩ := finite_phases margin hm
  refine ⟨s ∪ t,hs.union ht,?_⟩
  intro x y h i
  have a := es x y (fun z hz => h z (.inl hz)) i
  have e := et x y (fun z hz => h z (.inr hz)) i
  simp only [margin,neg_one_mul,← sub_eq_add_neg,sub_neg] at e
  unfold retained
  rw [a,← not_lt,← not_lt (a:=W i y)]
  exact and_congr_right fun _ => not_congr e

end RateThreshold
