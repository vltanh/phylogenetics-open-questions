module

public import GalledMinors.Attachment
public import GalledMinors.FanStructure

@[expose] public section
namespace GalledMinors

noncomputable section

theorem append_ready {V : Type} (t : Bags V) (k : ℕ) (h : Ready t k)
    (a b : Finset V) (ha : occurs t a) (hs : b.card ≤ k+1)
    (hc : ∀ x, x ∈ b → hit t (fun z => x ∈ z) → x ∈ a) :
    Ready (.splice t (.tip b) a b) k := by
  have hb : Ready (.tip b) k := by
    refine ⟨trivial,fun _ => trivial,?_⟩
    intro z hz
    change b = z at hz
    exact hz ▸ hs
  refine splice_ready t _ a b k h hb ha rfl ?_
  rintro x hx ⟨z,hz,hz'⟩
  change b = z at hz
  subst z
  exact ⟨hc x hz' hx,hz'⟩

theorem arm_bags (n : ℕ) (S : Finset (Fin n)) :
    ∃ t : Bags (Fan n), Ready t 2 ∧ occurs t {.source,.merge} ∧
    (∀ i ∈ S, occurs t {.source,.merge,.arm i}) ∧
    (∀ i ∉ S, ¬hit t (fun b => Fan.arm i ∈ b)) ∧
    ∀ j b, occurs t b → Fan.bud j ∉ b := by
  let a : Finset (Fan n) := {.source,.merge}
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨.tip a,⟨trivial,fun _ => trivial,?_⟩,rfl,by simp,?_,?_⟩
    · intro b hb
      change a = b at hb
      subst b
      simp [a]
    · intro i _
      simp [hit,occurs,a]
    · simp [occurs,a]
  | @insert i S hi ih =>
    obtain ⟨t,h,ha,hb,hf,hg⟩ := ih
    let b : Finset (Fan n) := {.source,.merge,.arm i}
    have hh : Ready (.splice t (.tip b) a b) 2 := by
      apply append_ready _ _ h _ _ ha (by simp [b])
      intro x hx hx'
      simp only [b,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · simp
      · simp
      · exact False.elim (hf i hi hx')
    refine ⟨_,hh,Or.inl ha,?_,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact Or.inr rfl
      · exact Or.inl (hb j h')
    · intro j hj hu
      simp only [Finset.mem_insert,not_or] at hj
      rcases (hit_splice _ _ _ _ _).mp hu with hu|hu
      · exact hf _ hj.2 hu
      · simp [hit,occurs,b,hj.1] at hu
    · intro j z hz
      rcases hz with hz|hz
      · exact hg _ _ hz
      · change b = z at hz
        subst z
        simp [b]

theorem fan_underlying_frame (n : ℕ) :
    ∃ t : Bags (Fan n), fanFrame t 2 False := by
  obtain ⟨t,h,_,hb,_,hg⟩ := arm_bags n Finset.univ
  refine ⟨t,h,hg,?_,fun hf => False.elim hf⟩
  intro i
  exact ⟨⟨_,hb i (Finset.mem_univ i),by simp,by simp⟩,
    ⟨_,hb i (Finset.mem_univ i),by simp,by simp⟩⟩

theorem fan_moral_frame (n : ℕ) :
    ∃ t : Bags (Fan n), fanFrame t n True := by
  let a := insert Fan.source (fanParents n)
  let b := insert Fan.merge (fanParents n)
  have hs : a.card ≤ n+1 := by
    simpa only [(fan_parent_count n).2] using Finset.card_insert_le Fan.source (fanParents n)
  have ht : b.card ≤ n+1 := by
    simpa only [(fan_parent_count n).2] using Finset.card_insert_le Fan.merge (fanParents n)
  have h : Ready (.tip a) n := by
    refine ⟨trivial,fun _ => trivial,?_⟩
    intro z hz
    change a = z at hz
    exact hz ▸ hs
  have h' := append_ready _ _ h a b rfl ht (by
    rintro x _ ⟨z,hz,hx⟩
    change a = z at hz
    exact hz.symm ▸ hx)
  have hi (i : Fin n) : Fan.arm i ∈ fanParents n := by simp [fanParents]
  refine ⟨_,h',?_,?_,?_⟩
  · intro j z hz
    rcases hz with hz|hz
    · change a = z at hz
      subst z
      simp [a,fanParents]
    · change b = z at hz
      subst z
      simp [b,fanParents]
  · intro i
    exact ⟨⟨a,Or.inl rfl,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (hi i)⟩,
      ⟨b,Or.inr rfl,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (hi i)⟩⟩
  · exact fun _ i j => ⟨a,Or.inl rfl,Finset.mem_insert_of_mem (hi i),Finset.mem_insert_of_mem (hi j)⟩

theorem fan_support {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (moral : Prop)
    (h : fanFrame t k moral) (j : Option (Fin n)) : hit t (fun b => support j ∈ b) := by
  cases j with
  | none =>
    obtain ⟨b,hb,hm,_⟩ := (h.2.2.1 ⟨0,by omega⟩).2
    exact ⟨b,hb,hm⟩
  | some i =>
    obtain ⟨b,hb,_,hi⟩ := (h.2.2.1 i).1
    exact ⟨b,hb,hi⟩

theorem fan_extend {n : ℕ} (hn : 2 ≤ n) (t : Bags (Fan n)) (k : ℕ) (hk : 2 ≤ k)
    (moral : Prop) (h : fanFrame t k moral) (S : Finset (Option (Fin n))) :
    ∃ u, Ready u k ∧ (∀ b, occurs t b → occurs u b) ∧
      (∀ j ∈ S, pairBag u (support j) (.bud j)) ∧
      ∀ j ∉ S, ¬hit u (fun b => Fan.bud j ∈ b) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨t,h.1,fun _ hb => hb,by simp,?_⟩
    rintro j _ ⟨b,hb,hb'⟩
    exact h.2.1 j b hb hb'
  | @insert i S hi ih =>
    obtain ⟨u,hu,ht,hp,hf⟩ := ih
    obtain ⟨a,ha,hs⟩ := fan_support hn t k moral h i
    let b : Finset (Fan n) := {support i,.bud i}
    have hsize : b.card ≤ k+1 := by
      have hle := Finset.card_insert_le (support i) ({.bud i} : Finset (Fan n))
      rw [Finset.card_singleton] at hle
      exact hle.trans (by omega)
    have hr := append_ready _ _ hu a b (ht a ha) hsize (by
      intro v hv hx
      simp only [b,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact hs
      · exact False.elim (hf i hi hx))
    refine ⟨_,hr,fun z hz => Or.inl (ht z hz),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨b,Or.inr rfl,by simp [b],by simp [b]⟩
      · obtain ⟨z,hz,hz'⟩ := hp j hj
        exact ⟨z,Or.inl hz,hz'⟩
    · intro j hj hx
      simp only [Finset.mem_insert,not_or] at hj
      rcases (hit_splice _ _ _ _ _).mp hx with hx|hx
      · exact hf _ hj.2 hx
      · cases i <;> simp [hit,occurs,b,support,hj.1] at hx

end

end GalledMinors
