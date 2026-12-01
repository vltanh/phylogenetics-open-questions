import ChordalLassos.Core

namespace ChordalLassos

universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

/-- Every missing xw has one of the two required quartet orientations. -/
theorem parent_quartets (B : BinaryBranchSystem X I) {S : Finset X}
    {v : I} {x y z : X} (hs : SingletonBranch B.branch S v x)
    (cxy : B.branch v x ≠ B.branch v y)
    (cxz : B.branch v x ≠ B.branch v z)
    (cyz : B.branch v y ≠ B.branch v z) :
    ∀ w ∈ S.erase x, w ≠ y → w ≠ z →
      Quartet B x y w z ∨ Quartet B x z w y := by
  intro w hw hwy hwz
  have hwx := (Finset.mem_erase.mp hw).1
  have hwS := (Finset.mem_erase.mp hw).2
  have hxy : x ≠ y := fun h => cxy (congrArg (B.branch v) h)
  have hxz : x ≠ z := fun h => cxz (congrArg (B.branch v) h)
  have hyz : y ≠ z := fun h => cyz (congrArg (B.branch v) h)
  rcases fin3_exhaust (B.branch v x) (B.branch v y) (B.branch v z)
      (B.branch v w) cxy cxz cyz with hwc | hwc | hwc
  · exact False.elim (hwx (hs w hwS hwc))
  · right
    refine ⟨hxz, Ne.symm hwx, hxy, Ne.symm hwz, Ne.symm hyz, hwy,
      v, cxz, hwc, ?_, ?_⟩
    · simpa [hwc] using cxy
    · simpa [hwc] using Ne.symm cyz
  · left
    refine ⟨hxy, Ne.symm hwx, hxz, Ne.symm hwy, hyz, hwz,
      v, cxy, hwc, ?_, ?_⟩
    · simpa [hwc] using cxz
    · simpa [hwc] using cyz

lemma derivable_mono {Q : X → X → X → X → Prop} {E F : X → X → Prop}
    (hEF : ∀ a b, E a b → F a b) {a b : X}
    (h : Derivable Q E a b) : Derivable Q F a b := by
  induction h with
  | observed h => exact Derivable.observed (hEF _ _ h)
  | flip _ ih => exact Derivable.flip ih
  | quartet hq _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      exact Derivable.quartet hq ih1 ih2 ih3 ih4 ih5

lemma cordRel_mono {H K : Finset (X × X)} (hsub : H ⊆ K)
    {a b : X} (h : CordRel H a b) : CordRel K a b := by
  rcases h with h | h
  · exact Or.inl (hsub h)
  · exact Or.inr (hsub h)

lemma subset_fresh (H : Finset (X × X)) (x y z : X) :
    H ⊆ FreshExtension H x y z := by
  intro p hp
  simp only [FreshExtension, Finset.mem_insert]
  exact Or.inr (Or.inr hp)

theorem closure_extension {Q : X → X → X → X → Prop}
    {H : Finset (X × X)} {S : Finset X} {x y z : X}
    (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z)
    (hc : CompleteClosure Q (CordRel H) S)
    (hq : ∀ w ∈ S, w ≠ y → w ≠ z → Q x y w z ∨ Q x z w y) :
    CompleteClosure Q (CordRel (FreshExtension H x y z)) (insert x S) := by
  have old : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Derivable Q (CordRel (FreshExtension H x y z)) a b := by
    intro a ha b hb hab
    exact derivable_mono (fun _ _ h => cordRel_mono (subset_fresh H x y z) h)
      (hc a ha b hb hab)
  have hxy : Derivable Q (CordRel (FreshExtension H x y z)) x y :=
    Derivable.observed (Or.inl (by simp [FreshExtension]))
  have hxz : Derivable Q (CordRel (FreshExtension H x y z)) x z :=
    Derivable.observed (Or.inl (by simp [FreshExtension]))
  have xw : ∀ w ∈ S, Derivable Q (CordRel (FreshExtension H x y z)) x w := by
    intro w hw
    by_cases hwy : w = y
    · subst w; exact hxy
    by_cases hwz : w = z
    · subst w; exact hxz
    rcases hq w hw hwy hwz with hq | hq
    · exact Derivable.quartet hq hxy (old w hw z hz hwz) hxz
        (old y hy w hw (Ne.symm hwy)) (old y hy z hz hyz)
    · exact Derivable.quartet hq hxz (old w hw y hy hwy) hxy
        (old z hz w hw (Ne.symm hwz)) (old z hz y hy (Ne.symm hyz))
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with haEq | haS
  · subst a
    rcases Finset.mem_insert.mp hb with hbEq | hbS
    · exact False.elim (hab hbEq.symm)
    · exact xw b hbS
  · rcases Finset.mem_insert.mp hb with hbEq | hbS
    · subst b
      exact Derivable.flip (xw a haS)
    · exact old a haS b hbS hab

theorem fresh_card {H : Finset (X × X)} {S : Finset X} {x y z : X}
    (hOn : EdgesOn H S) (hx : x ∉ S) (hyz : y ≠ z) :
    (FreshExtension H x y z).card = H.card + 2 := by
  have hxy : (x, y) ∉ H := fun h => hx ((hOn (x, y) h).1)
  have hxz : (x, z) ∉ H := fun h => hx ((hOn (x, z) h).1)
  have hne : (x, y) ≠ (x, z) := fun h => hyz (congrArg Prod.snd h)
  simp [FreshExtension, hxy, hxz, hne, Nat.add_assoc]

lemma fresh_edgesOn {H : Finset (X × X)} {S : Finset X} {x y z : X}
    (hOn : EdgesOn H S) (hx : x ∉ S) (hy : y ∈ S) (hz : z ∈ S) :
    EdgesOn (FreshExtension H x y z) (insert x S) := by
  intro p hp
  simp only [FreshExtension, Finset.mem_insert] at hp
  rcases hp with rfl | rfl | hp
  · refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hy, ?_⟩
    intro h
    change x = y at h
    exact hx (h.symm ▸ hy)
  · refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hz, ?_⟩
    intro h
    change x = z at h
    exact hx (h.symm ▸ hz)
  · obtain ⟨ha, hb, hab⟩ := hOn p hp
    exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hab⟩

lemma fresh_edgesIn {H : Finset (X × X)} {G : CordGraph X} {x y z : X}
    (hIn : EdgesIn H G) (hxy : G.edge x y) (hxz : G.edge x z) :
    EdgesIn (FreshExtension H x y z) G := by
  intro p hp
  simp only [FreshExtension, Finset.mem_insert] at hp
  rcases hp with rfl | rfl | hp
  · exact hxy
  · exact hxz
  · exact hIn p hp

lemma fresh_noReverse {H : Finset (X × X)} {S : Finset X} {x y z : X}
    (hOn : EdgesOn H S) (hNo : NoReverse H) (hx : x ∉ S)
    (hy : y ∈ S) (hz : z ∈ S) : NoReverse (FreshExtension H x y z) := by
  intro a b hab hba
  have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
  have hxz : x ≠ z := fun h => hx (h.symm ▸ hz)
  simp only [FreshExtension, Finset.mem_insert, Prod.mk.injEq] at hab hba
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | hab
  · subst a
    subst b
    rcases hba with ⟨h, _⟩ | ⟨h, _⟩ | hba
    · exact hxy h.symm
    · exact hxy h.symm
    · exact hx ((hOn (y, x) hba).2.1)
  · subst a
    subst b
    rcases hba with ⟨h, _⟩ | ⟨h, _⟩ | hba
    · exact hxz h.symm
    · exact hxz h.symm
    · exact hx ((hOn (z, x) hba).2.1)
  · rcases hba with ⟨h, _⟩ | ⟨h, _⟩ | hba
    · exact hx (h ▸ (hOn (a, b) hab).2.1)
    · exact hx (h ▸ (hOn (a, b) hab).2.1)
    · exact hNo a b hab hba

lemma triple_complete (Q : X → X → X → X → Prop) (x y z : X) :
    CompleteClosure Q (CordRel {(x, y), (x, z), (y, z)}) {x, y, z} := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl
  all_goals rcases hb with rfl | rfl | rfl
  all_goals first
    | exact False.elim (hab rfl)
    | exact Derivable.observed (by simp [CordRel])

/-- A tight observed subset is extracted, with a complete finite shelling.
NoReverse makes its cardinality the number of unordered cords. -/
theorem tight_shelling (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hsize : 3 ≤ S.card) (hch : ChordalOn G S)
    (hc : Covers B G S) :
    ∃ H : Finset (X × X), EdgesOn H S ∧ EdgesIn H G ∧ NoReverse H ∧
      H.card = 2 * S.card - 3 ∧ CompleteClosure (Quartet B) (CordRel H) S := by
  classical
  have aux : ∀ n : ℕ, ∀ S : Finset X, S.card = n → 3 ≤ S.card →
      ChordalOn G S → Covers B G S →
      ∃ H : Finset (X × X), EdgesOn H S ∧ EdgesIn H G ∧ NoReverse H ∧
        H.card = 2 * S.card - 3 ∧ CompleteClosure (Quartet B) (CordRel H) S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hn hsize hch hc
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, hsi⟩ := hch S (by intro q hq; exact hq) hne
      obtain ⟨v, hv, hs⟩ := B.parent_exists S x hx hsize
      obtain ⟨y, hy, z, hz, exy, exz, cxy, cxz, cyz⟩ := parent_pair B G hc hv hs
      have hxy : x ≠ y := fun h => cxy (congrArg (B.branch v) h)
      have hxz : x ≠ z := fun h => cxz (congrArg (B.branch v) h)
      have hyz : y ≠ z := fun h => cyz (congrArg (B.branch v) h)
      have eyz := hsi y hy z hz hyz exy exz
      by_cases hthree : S.card = 3
      · have hsub : ({x, y, z} : Finset X) ⊆ S := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hx
          · exact hy
          · exact hz
        have hcard3 : ({x, y, z} : Finset X).card = 3 := by
          simp [hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
        have hset : S = {x, y, z} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        refine ⟨{(x, y), (x, z), (y, z)}, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨hx, hy, hxy⟩
          · exact ⟨hx, hz, hxz⟩
          · exact ⟨hy, hz, hyz⟩
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact exy
          · exact exz
          · exact eyz
        · intro a b hab hba
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hba
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals simp_all
        · simp [hthree, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
        · simpa [hset] using triple_complete (Quartet B) x y z
      · have hcard := Finset.card_erase_of_mem hx
        have hsmall : (S.erase x).card < n := by omega
        have hsize' : 3 ≤ (S.erase x).card := by omega
        obtain ⟨H, hOn, hIn, hNo, hHcard, hClosure⟩ :=
          ih (S.erase x).card hsmall (S.erase x) rfl hsize'
            (chordal_mono G (Finset.erase_subset x S) hch)
            (cover_erase B G hx hc hv hs hsi)
        have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
        have hz' : z ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxz, hz⟩
        have hx' : x ∉ S.erase x := by simp
        refine ⟨FreshExtension H x y z, ?_, fresh_edgesIn hIn exy exz,
          fresh_noReverse hOn hNo hx' hy' hz', ?_, ?_⟩
        · simpa [Finset.insert_erase hx] using fresh_edgesOn hOn hx' hy' hz'
        · have hnew := fresh_card hOn hx' hyz
          omega
        · simpa [Finset.insert_erase hx] using closure_extension hy' hz' hyz hClosure
            (parent_quartets B hs cxy cxz cyz)
  exact aux S.card S rfl hsize hch hc

end ChordalLassos
