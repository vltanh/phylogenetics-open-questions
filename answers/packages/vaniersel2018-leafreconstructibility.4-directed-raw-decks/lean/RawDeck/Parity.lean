module

public import RawDeck.ParityDefs

@[expose] public section

namespace RawDeck

variable {n : ℕ}

theorem toggle_accepts (i : Fin n) (w : Finset (Fin n)) (p : Bool) :
    accepts (!p) (toggle i w) ↔ accepts p w := by
  by_cases hi : i ∈ w
  · have h := Finset.card_pos.mpr ⟨i,hi⟩
    cases p <;> simp [accepts, toggle, hi, Finset.card_erase_of_mem] <;> omega
  · cases p <;> simp [accepts, toggle, hi] <;> omega

theorem toggle_bit (i j : Fin n) (w : Finset (Fin n)) :
    bitAt (toggle i w) j = if j = i then !(bitAt w j) else bitAt w j := by
  by_cases hj : j = i <;> by_cases hi : i ∈ w <;> simp [toggle, bitAt, hi, hj]

private theorem toggle_involution (i : Fin n) (w : Finset (Fin n)) :
    toggle i (toggle i w) = w := by
  by_cases h : i ∈ w <;> simp [toggle, h]

private theorem other_indices (h : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  let A := (Finset.univ : Finset (Fin n)).erase i
  have ha : A.card = n - 1 := by simp [A]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have h2 : 0 < (A.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp h2
  exact ⟨j,k,(Finset.mem_erase.mp hj).1,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,(Finset.mem_erase.mp hk).1.symm⟩

theorem word_pair (h : 3 ≤ n) (i : Fin n) (b p : Bool) :
    ∃ w z : Finset (Fin n), w ≠ z ∧ accepts p w ∧ accepts p z ∧
      bitAt w i = b ∧ bitAt z i = b := by
  obtain ⟨j,k,hj,hk,hjk⟩ := other_indices h i
  let a : Finset (Fin n) := if b then {i} else ∅
  have ha : bitAt a i = b := by cases b <;> simp [a, bitAt]
  have start : ∃ w : Finset (Fin n), accepts p w ∧ bitAt w i = b := by
    by_cases hp : accepts p a
    · exact ⟨a,hp,ha⟩
    · have hc : accepts (!p) a := by
        cases p <;> simp [accepts] at hp ⊢ <;> omega
      refine ⟨toggle j a,?_,by simp [toggle_bit,hj.symm,ha]⟩
      simpa using (toggle_accepts j a (!p)).mpr hc
  obtain ⟨w,hw,hb⟩ := start
  refine ⟨w,toggle k (toggle j w),?_,hw,?_,hb,by simp [toggle_bit,hk.symm,hj.symm,hb]⟩
  · intro heq
    have contra := congrArg (fun t => bitAt t j) heq
    simp [toggle_bit,hjk] at contra
  · simpa using (toggle_accepts k (toggle j w) (!p)).mpr ((toggle_accepts j w p).mpr hw)

private theorem root_branches (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool) :
    ∃ u v, u ≠ v ∧ link d p .root u ∧ link d p .root v := by
  obtain ⟨w,z,hne,hw,hz,_⟩ := word_pair h ⟨0, by omega⟩ false p
  exact ⟨.word w, .word z, by simpa using hne, hw, hz⟩

private theorem port_parents (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool)
    (i : Fin n) (b : Bool) :
    ∃ u v, u ≠ v ∧ link d p u (.port i b) ∧ link d p v (.port i b) := by
  obtain ⟨w,z,hne,hw,hz,hw',hz'⟩ := word_pair h i b p
  exact ⟨.word w,.word z,by simpa using hne,⟨hw,hw'⟩,⟨hz,hz'⟩⟩

theorem layered_reduced (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool)
    (obs : Site d → Fin n → Prop) :
    Reduced {layered d p with taxon := obs} := by
  intro v hv pred succ
  obtain ⟨u,hu,unique⟩ := pred
  cases v with
  | root => cases u <;> contradiction
  | word w =>
    let i : Fin n := ⟨0,by omega⟩
    obtain ⟨j,_,hj,_⟩ := other_indices h i
    obtain ⟨c,_,only⟩ := succ
    have hi := only (.inl (.port i (bitAt w i))) ⟨hv,rfl⟩
    have hj' := only (.inl (.port j (bitAt w j))) ⟨hv,rfl⟩
    have eq := hj'.trans hi.symm
    simp [hj] at eq
  | port i b =>
    obtain ⟨a,c,hne,ha,hc⟩ := port_parents h d p i b
    exact hne ((unique a ha).trans (unique c hc).symm)
  | joint j =>
    obtain ⟨i,_,hi,_⟩ := other_indices h j.1
    have eq := (unique (.port i false) (Or.inl hi)).trans (unique (.port i true) (Or.inl hi)).symm
    simp at eq

private def depth {d : Fin n → ℕ} : Site d → ℕ
  | .root => 0
  | .word .. => 1
  | .port .. => 2
  | .joint .. => 3

private theorem outgoing_joint (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) (i : Fin n) :
    ∃ j, 0 < d j ∧ feeds d i j := by
  by_cases hc : Plural d
  · obtain ⟨a,b,hab,ha,hb⟩ := hc
    by_cases he : i = a
    · exact ⟨b,hb,Or.inl (he.symm ▸ hab)⟩
    · exact ⟨a,ha,Or.inl he⟩
  · obtain ⟨a,ha⟩ := hd
    exact ⟨a,ha,Or.inr hc⟩

theorem layered_admissible (h : 3 ≤ n) (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) (p : Bool) :
    Admissible (layered d p) := by
  refine ⟨inferInstance,?_,?_,⟨depth,?_⟩,⟨trivial,?_⟩,?_,root_branches h d p,
    ?_,?_,layered_reduced h d p (observes d)⟩
  · intro u v he
    cases u <;> cases v <;> simp [layered,link,present] at he ⊢
    · exact he
    · exact he.1
  · intro u i he
    cases u <;> simp [layered,present,observes] at he ⊢
  · intro u v he
    cases u <;> cases v <;> simp [layered,link,depth] at he ⊢
  · intro u
    cases u <;> simp [layered,link]
  · intro v hv hn
    cases v with
    | root => exact (hn rfl).elim
    | word w => exact ⟨.root,hv⟩
    | port i b =>
      obtain ⟨u,_,_,hu,_⟩ := port_parents h d p i b
      exact ⟨u,hu⟩
    | joint j =>
      obtain ⟨i,_,hi,_⟩ := other_indices h j.1
      exact ⟨.port i false,Or.inl hi⟩
  · intro i
    exact ⟨.port i false,rfl,rfl⟩
  · intro v hv
    cases v with
    | root =>
      obtain ⟨u,_,_,hu,_⟩ := root_branches h d p
      exact ⟨.inl u,hu⟩
    | word w =>
      let i : Fin n := ⟨0,by omega⟩
      exact ⟨.inl (.port i (bitAt w i)),hv,rfl⟩
    | port i b =>
      obtain ⟨j,hj,hf⟩ := outgoing_joint d hd i
      exact ⟨.inl (.joint ⟨j,⟨0,hj⟩⟩),hf⟩
    | joint j => exact ⟨.inr j.1,rfl⟩

theorem layered_profile (d : Fin n → ℕ) (p : Bool) :
    Profile (layered d p) d := by
  intro i
  refine ⟨.port i false,fun k => .joint ⟨i,k⟩,?_,?_,?_⟩
  · intro x y he
    simpa using he
  · intro k
    simp
  · intro u
    cases u with
    | root | word | port => simp [layered,observes]
    | joint j =>
      obtain ⟨a,b⟩ := j
      constructor
      · intro hj
        change a = i at hj
        subst a
        exact Or.inr ⟨b,rfl⟩
      · rintro (he | ⟨k,he⟩)
        · contradiction
        · exact (congrArg Sigma.fst (Site.joint.inj he)).symm

private theorem swap_twice {d : Fin n → ℕ} (k : Fin n) (u : Site d) :
    swapAt k (swapAt k u) = u := by
  cases u with
  | root | joint => rfl
  | word w => simp [swapAt,toggle_involution]
  | port i b => by_cases hi : i = k <;> simp [swapAt,hi]

theorem swap_active (d : Fin n → ℕ) (k : Fin n) (u : Site d) :
    present d false u ↔ present d true (swapAt k u) := by
  cases u with
  | root | port | joint => rfl
  | word w => exact (toggle_accepts k w false).symm

theorem swap_edges (d : Fin n → ℕ) (k : Fin n) (u v : Site d) :
    link d false u v ↔ link d true (swapAt k u) (swapAt k v) := by
  cases u <;> cases v <;> simp only [swapAt,link]
  · exact (toggle_accepts k _ false).symm
  · rename_i w i b
    have ht : accepts true (toggle k w) ↔ accepts false w := toggle_accepts k w false
    rw [ht,toggle_bit]
    by_cases hi : i = k <;> simp [hi]

theorem swap_taxa (d : Fin n → ℕ) (k : Fin n) (u : Site d) (i : Fin n)
    (hi : i ≠ k) :
    observes d u i ↔ observes d (swapAt k u) i := by
  cases u with
  | root | joint | word => rfl
  | port j b =>
    by_cases he : j = i
    · simp [observes,swapAt,he,hi]
    · simp [observes,swapAt,he]

theorem layered_restrictions (h : 3 ≤ n) (d : Fin n → ℕ) :
    SameRestrictions (layered d false) (layered d true) := by
  intro S hs
  obtain ⟨k,hk⟩ : ∃ k : Fin n, k ∉ S := by
    by_contra! full
    exact hs (Finset.eq_univ_of_forall full)
  let e : Equiv.Perm (Site d) := ⟨swapAt k,swapAt k,swap_twice k,swap_twice k⟩
  refine ⟨layered_reduced h d false _,layered_reduced h d true _,
    e,rfl,swap_active d k,swap_edges d k,?_⟩
  intro u i
  by_cases hi : i ∈ S
  · have hne : i ≠ k := by intro he; exact hk (he ▸ hi)
    exact and_congr (swap_taxa d k u i hne) Iff.rfl
  · simp [restrictTaxa,hi]

private theorem target_word (d : Fin n → ℕ) (v : Site d) (h : link d true .root v) :
    ∃ w : Finset (Fin n), v = .word w ∧ accepts true w := by
  cases v with
  | word w => exact ⟨w,rfl,h⟩
  | root | port | joint => contradiction

private theorem missing_bit (d : Fin n → ℕ) (w : Finset (Fin n))
    (u : Site d) (i : Fin n) (he : link d true (.word w) u) (hl : observes d u i) :
    i ∉ w := by
  cases u with
  | root | word | joint => contradiction
  | port j b =>
    obtain ⟨rfl,rfl⟩ := hl
    simpa [bitAt] using he.2

theorem no_forward (d : Fin n → ℕ) (g : Site d → Site d) :
    ¬ Forward (layered d false) (layered d true) g := by
  rintro ⟨hroot,hedge,hleaf⟩
  have h0 := hedge .root (.word ∅) (by rfl)
  rw [hroot] at h0
  obtain ⟨w,hw,odd⟩ := target_word d _ h0
  have hempty : w = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i
    have h1 := hedge (.word ∅) (.port i false) ⟨rfl,by simp [bitAt]⟩
    rw [hw] at h1
    exact missing_bit d w _ i h1 (hleaf (.port i false) i ⟨rfl,rfl⟩)
  simp [hempty, accepts] at odd

theorem separate_paths (h : 3 ≤ n) (d : Fin n → ℕ) (p : Bool) :
    Separate (layered d p) := by
  intro i j hij
  obtain ⟨w,_,_,hw,_,hi,_⟩ := word_pair h i false p
  obtain ⟨a,b,hab,ha,hb,hja,hjb⟩ := word_pair h j false p
  obtain ⟨z,hz,hj,hne⟩ : ∃ z, accepts p z ∧ bitAt z j = false ∧ w ≠ z := by
    by_cases hwa : w = a
    · exact ⟨b,hb,hjb,by rw [hwa]; exact hab⟩
    · exact ⟨a,ha,hja,hwa⟩
  exact ⟨.word w,.port i false,.word z,.port j false,by simp [hne],by simp,
    by simp,by simp [hij],hw,⟨hw,hi⟩,⟨rfl,rfl⟩,hz,⟨hz,hj⟩,⟨rfl,rfl⟩⟩

private theorem unit_step (d : Fin n → ℕ) (p : Bool) (u v : Site d) (he : link d p u v) :
    depth v = depth u + 1 := by
  cases u <;> cases v <;> simp [link,depth] at he ⊢

private theorem climbs (d : Fin n → ℕ) (p : Bool) {u v : Site d}
    (path : Relation.TransGen (link d p) u v) : depth u < depth v := by
  induction path with
  | single he => rw [unit_step d p _ _ he]; omega
  | tail _ he ih => rw [unit_step d p _ _ he]; omega

private theorem terminal_depth (d : Fin n → ℕ) (i : Fin n) (u : Site d)
    (ht : observes d u i) : 2 ≤ depth u ∧ depth u ≤ 3 := by
  cases u <;> simp [depth,observes] at ht ⊢

theorem layered_shortcuts (d : Fin n → ℕ) (many : Plural d) (p : Bool) :
    ShortcutFree (layered d p) := by
  constructor
  · intro u v w huw huv path
    have h1 := unit_step d p u w huw
    have h2 := unit_step d p u v huv
    have h3 := climbs d p path
    omega
  · intro u v i hu path hv
    have lo := (terminal_depth d i u hu).1
    have hi := (terminal_depth d i v hv).2
    cases path with
    | single he =>
      cases u <;> cases v <;> simp [layered,link,observes] at he hu hv
      exact (he.resolve_right (not_not.mpr many)) (hu.1.trans hv.symm)
    | tail path he =>
      have h1 := climbs d p path
      have h2 := unit_step d p _ _ he
      omega

theorem prescribed_failure (h : 3 ≤ n) (d : Fin n → ℕ) (hd : ∃ i, 0 < d i) :
    ∃ G H : Digraph d, Admissible G ∧ Admissible H ∧ Profile G d ∧ Profile H d ∧
      Separate G ∧ Separate H ∧ (Plural d → ShortcutFree G ∧ ShortcutFree H) ∧
      SameRestrictions G H ∧ ¬ WideIso G H := by
  refine ⟨layered d false,layered d true,layered_admissible h d hd false,
    layered_admissible h d hd true,layered_profile d false,layered_profile d true,
    separate_paths h d false,separate_paths h d true,
    fun many => ⟨layered_shortcuts d many false,layered_shortcuts d many true⟩,
    layered_restrictions h d,?_⟩
  rintro ⟨e,hr,_,he,hl⟩
  exact no_forward d e ⟨hr,fun u v => (he u v).mp,fun u i => (hl u i).mp⟩

end RawDeck
