module

public import GalledMinors.Frames
public import GalledMinors.CycleWidth

@[expose] public section
namespace GalledMinors

noncomputable section

theorem frame_width {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (hk : 2 ≤ k)
    (moral : Prop) (h : fanFrame t k moral) (R : Fan n → Fan n → Prop)
    (hR : ∀ x y, R x y → Undirected fanArc x y ∨
      (moral ∧ ∃ i j, x = .arm i ∧ y = .arm j)) : Width R k := by
  obtain ⟨u,hu,ht,hb,_⟩ := fan_extend hn t k hk moral h Finset.univ
  have hpair (x y : Fan n) (hxy : pairBag t x y) : pairBag u x y := by
    obtain ⟨a,ha,ha'⟩ := hxy
    exact ⟨a,ht a ha,ha'⟩
  have hs (x y : Fan n) (hxy : pairBag u x y) : pairBag u y x := by
    obtain ⟨a,ha,hx,hy⟩ := hxy
    exact ⟨a,ha,hy,hx⟩
  have ha (x y : Fan n) (hxy : fanArc x y) : pairBag u x y := by
    cases y with
    | source => exact False.elim (fan_root x hxy)
    | arm i =>
      rw [(fan_arm x i).mp hxy]
      exact hpair _ _ (h.2.2.1 i).1
    | merge =>
      obtain ⟨i,rfl⟩ := (fan_hybrid x).mp hxy
      exact hs _ _ (hpair _ _ (h.2.2.1 i).2)
    | bud j =>
      rw [(fan_bud x j).mp hxy]
      exact hb j (Finset.mem_univ j)
  refine ⟨u,hu,?_,?_⟩
  · intro v
    cases v with
    | source =>
      obtain ⟨a,h₁,h₂,_⟩ := ha .source (.arm ⟨0,by omega⟩) trivial
      exact ⟨a,h₁,h₂⟩
    | arm i =>
      obtain ⟨a,h₁,_,h₂⟩ := ha .source (.arm i) trivial
      exact ⟨a,h₁,h₂⟩
    | merge =>
      obtain ⟨a,h₁,h₂,_⟩ := ha .merge (.bud none) rfl
      exact ⟨a,h₁,h₂⟩
    | bud j =>
      obtain ⟨a,h₁,_,h₂⟩ := hb j (Finset.mem_univ j)
      exact ⟨a,h₁,h₂⟩
  · intro x y hxy
    rcases hR x y hxy with (hv|hv)|⟨hm,i,j,rfl,rfl⟩
    · exact ha _ _ hv
    · exact hs _ _ (ha _ _ hv)
    · exact hpair _ _ (h.2.2.2 hm i j)

theorem fan_upper (n : ℕ) (hn : 2 ≤ n) :
    Width (Undirected (@fanArc n)) 2 ∧ Width (Moral (@fanArc n)) n := by
  obtain ⟨t,ht⟩ := fan_underlying_frame n
  obtain ⟨u,hu⟩ := fan_moral_frame n
  refine ⟨frame_width hn t 2 le_rfl False ht _ (fun _ _ h => Or.inl h),
    frame_width hn u n hn True hu _ ?_⟩
  rintro x y ⟨hxy,h|⟨v,hx,hy⟩⟩
  · exact Or.inl h
  · have hm := (fan_multiple n hn v).mp ⟨x,y,hx,hy,hxy⟩
    subst v
    obtain ⟨i,hi⟩ := (fan_hybrid x).mp hx
    obtain ⟨j,hj⟩ := (fan_hybrid y).mp hy
    exact Or.inr ⟨trivial,i,j,hi,hj⟩

theorem fan_lower (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ treewidth (Undirected (@fanArc n)) ∧ n ≤ treewidth (Moral (@fanArc n)) := by
  constructor
  · obtain ⟨t,ht,_,he⟩ := width_attained (Undirected (@fanArc n))
    let p := Fan.arm (⟨0,by omega⟩ : Fin n)
    let q := Fan.arm (⟨1,by omega⟩ : Fin n)
    refine cycle_bag _ _ _ ht he p q .merge (Or.inl trivial) (Or.inl trivial)
      (by simp [p,q,Fin.ext_iff]) (by simp [p]) (by simp [q]) ?_
    have h₁ : off (Undirected fanArc) .merge p .source :=
      ⟨by simp [p],by simp,Or.inr trivial⟩
    have h₂ : off (Undirected fanArc) .merge .source q :=
      ⟨by simp,by simp [q],Or.inl trivial⟩
    exact (Relation.ReflTransGen.single h₁).tail h₂
  · obtain ⟨t,ht,hv,he⟩ := width_attained (Moral (@fanArc n))
    have ho (i j : Option (Fin n)) : pairBag t (support i) (support j) := by
      by_cases h : support i = support j
      · rw [h]
        obtain ⟨a,ha,hu⟩ := hv (support j)
        exact ⟨a,ha,hu,hu⟩
      · apply he
        refine ⟨h,?_⟩
        cases i <;> cases j
        · exact False.elim (h rfl)
        · exact Or.inl (Or.inr trivial)
        · exact Or.inl (Or.inl trivial)
        · exact Or.inr ⟨.merge,trivial,trivial⟩
    obtain ⟨b,hb,hb'⟩ := bag_helly t ht.join (fun i x => support i ∈ x)
      (fun i => ht.run _) ho
    let f (i : Option (Fin n)) : b := ⟨support i,hb' i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have heq : support i = support j := congrArg Subtype.val hij
      cases i <;> cases j <;> simp_all only [support,Fan.arm.injEq,reduceCtorEq]
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_option,Fintype.card_fin] at hc
    have hbound := ht.size b hb
    omega

theorem fan_widths (n : ℕ) (hn : 2 ≤ n) :
    treewidth (Undirected (@fanArc n)) = 2 ∧ treewidth (Moral (@fanArc n)) = n := by
  obtain ⟨hu,hm⟩ := fan_upper n hn
  obtain ⟨h₁,h₂⟩ := fan_lower n hn
  exact ⟨le_antisymm (width_min _ _ hu) h₁,le_antisymm (width_min _ _ hm) h₂⟩

end

end GalledMinors
