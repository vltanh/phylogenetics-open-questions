module

public import GallCoverage.Model

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X : Type*} [DecidableEq X]

@[simp] lemma in_chosen (Y : Finset X) (xs : List X) (x : X) :
    x ∈ chosen Y xs ↔ x ∈ xs ∧ x ∈ Y := by simp [chosen]

lemma list_from_pairs (l r : List X)
    (nd : l.Nodup) (nr : r.Nodup) (same : ∀ x, x ∈ l ↔ x ∈ r)
    (pair : ∀ x ∈ l, ∀ y ∈ r, x ≠ y →
      ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y l = chosen Y r) :
    l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons a t => simpa using (same a).mpr (by simp)
  | cons a t ih =>
    cases r with
    | nil => simpa using (same a).mp (by simp)
    | cons b u =>
      have hab : a = b := by
        by_contra h
        obtain ⟨Y,ha,hb,eq⟩ := pair a (by simp) b (by simp) h
        exact h (List.cons.inj
          (show a :: chosen Y t = b :: chosen Y u by simpa [chosen,ha,hb] using eq)).1
      subst b
      have ht := (List.nodup_cons.mp nd).1
      have hu := (List.nodup_cons.mp nr).1
      congr 1
      refine ih u nd.of_cons nr.of_cons ?_ ?_
      · intro x
        by_cases ha : x = a
        · simp [ha,ht,hu]
        · simpa [ha] using same x
      · intro x hx y hy hne
        obtain ⟨Y,hxY,hyY,eq⟩ := pair x (by simp [hx]) y (by simp [hy]) hne
        refine ⟨Y,hxY,hyY,?_⟩
        by_cases ha : a ∈ Y <;> simpa [chosen,ha] using eq

omit [DecidableEq X] in
lemma arms_cases {a b c d : List X} (h : arms a b = arms c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ arms c d := by rw [← h]; simp [arms]
  simp [arms] at ha
  rcases ha with rfl|rfl
  · exact .inl ⟨rfl,(Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right _).mp h)⟩
  · rw [arms,arms, Multiset.cons_swap c a] at h
    exact .inr ⟨rfl,(Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right _).mp h)⟩

omit [DecidableEq X] in
lemma arm_switch (a b : List X) : arms a b = arms b a := Multiset.cons_swap ..

lemma filtered_pivot {a b c d : List X} {Y : Finset X}
    (h : arms (chosen Y a) (chosen Y b) = arms (chosen Y c) (chosen Y d))
    (nd : (c++d).Nodup) (x : X) (hx : x ∈ a) (hc : x ∈ c) (hY : x ∈ Y) :
    chosen Y a = chosen Y c ∧ chosen Y b = chosen Y d := by
  rcases arms_cases h with he|⟨he,_⟩
  · exact he
  have hd : x ∈ chosen Y d := by rw [← he]; simp [hx,hY]
  exact (List.nodup_append.mp nd).2.2 _ hc _ ((in_chosen ..).mp hd).1 rfl |>.elim

lemma filtered_list_eq {a b c d : List X}
    (nd : (a++b).Nodup) (nr : (c++d).Nodup) (same : ∀ x, x ∈ a ↔ x ∈ c)
    (eq : ∀ x ∈ a, ∀ y ∈ c, x ≠ y → ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧
      arms (chosen Y a) (chosen Y b) = arms (chosen Y c) (chosen Y d)) :
    a = c := by
  refine list_from_pairs _ _ (List.nodup_append.mp nd).1 (List.nodup_append.mp nr).1 same ?_
  intro x hx y hy hxy
  obtain ⟨Y,hxY,hyY,he⟩ := eq x hx y hy hxy
  exact ⟨Y,hxY,hyY,(filtered_pivot he nr x hx ((same x).mp hx) hxY).1⟩

lemma arms_with_pivot {a b c d : List X}
    (nd : (a++b).Nodup) (nr : (c++d).Nodup)
    (same : ∀ x, x ∈ a++b ↔ x ∈ c++d)
    (eq : ∀ x ∈ a++b, ∀ y ∈ c++d, ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧
      arms (chosen Y a) (chosen Y b) = arms (chosen Y c) (chosen Y d))
    (x : X) (hx : x ∈ a) (hc : x ∈ c) : arms a b = arms c d := by
  have transfer (y : X) (hy : y ∈ c++d) : (y ∈ a ↔ y ∈ c) ∧ (y ∈ b ↔ y ∈ d) := by
    obtain ⟨Y,hxY,hyY,he⟩ := eq x (by simp [hx]) y hy
    obtain ⟨h1,h2⟩ := filtered_pivot he nr x hx hc hxY
    simpa only [in_chosen,hyY,and_true] using
      And.intro (show y ∈ chosen Y a ↔ y ∈ chosen Y c by rw [h1])
        (show y ∈ chosen Y b ↔ y ∈ chosen Y d by rw [h2])
  have membership (y : X) : (y ∈ a ↔ y ∈ c) ∧ (y ∈ b ↔ y ∈ d) := by
    by_cases hy : y ∈ c++d
    · exact transfer y hy
    have hz := mt (same y).mp hy
    simp only [List.mem_append,not_or] at hy hz
    simp [hy,hz]
  have h₁ : a = c := by
    refine filtered_list_eq nd nr (fun y => (membership y).1) ?_
    intro u hu v hv _
    exact eq u (by simp [hu]) v (by simp [hv])
  have h₂ : b = d := by
    refine filtered_list_eq (b := a) (d := c) (by rw [List.nodup_append_comm]; exact nd)
      (by rw [List.nodup_append_comm]; exact nr) (fun y => (membership y).2) ?_
    intro u hu v hv _
    obtain ⟨Y,huY,hvY,h⟩ := eq u (by simp [hu]) v (by simp [hv])
    exact ⟨Y,huY,hvY,by rw [arm_switch, h, arm_switch]⟩
  rw [h₁,h₂]

lemma arms_from_pairs (a b c d : List X)
    (nd : (a++b).Nodup) (nr : (c++d).Nodup)
    (same : ∀ x, x ∈ a++b ↔ x ∈ c++d)
    (eq : ∀ x ∈ a++b, ∀ y ∈ c++d, ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧
      arms (chosen Y a) (chosen Y b) = arms (chosen Y c) (chosen Y d))
    (x : X) (hx : x ∈ a++b) : arms a b = arms c d := by
  have hc := (same x).mp hx
  have hs : ∀ y, y ∈ b++a ↔ y ∈ c++d := fun y => by
    simpa only [List.mem_append, or_comm] using same y
  have hs' : ∀ y, y ∈ a++b ↔ y ∈ d++c := fun y => by
    simpa only [List.mem_append, or_comm] using same y
  have ns : (b++a).Nodup := by rw [List.nodup_append_comm]; exact nd
  have nt : (d++c).Nodup := by rw [List.nodup_append_comm]; exact nr
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hc with hc|hc
  · exact arms_with_pivot nd nr same eq x hx hc
  · rw [arm_switch c d]
    refine arms_with_pivot nd nt hs' ?_ x hx hc
    intro u hu v hv
    obtain ⟨Y,h1,h2,h⟩ := eq u hu v (by simpa only [List.mem_append,or_comm] using hv)
    exact ⟨Y,h1,h2,by rw [h,arm_switch]⟩
  · rw [arm_switch a b]
    refine arms_with_pivot ns nr hs ?_ x hx hc
    intro u hu v hv
    obtain ⟨Y,h1,h2,h⟩ := eq u (by simpa only [List.mem_append,or_comm] using hu) v hv
    exact ⟨Y,h1,h2,by rw [arm_switch,h]⟩
  · rw [arm_switch a b,arm_switch c d]
    refine arms_with_pivot ns nt (fun y => by simpa only [List.mem_append,or_comm] using hs y) ?_ x hx hc
    intro u hu v hv
    obtain ⟨Y,h1,h2,h⟩ := eq u (by simpa only [List.mem_append,or_comm] using hu)
      v (by simpa only [List.mem_append,or_comm] using hv)
    exact ⟨Y,h1,h2,by rw [arm_switch,h,arm_switch]⟩

end GallCoverageProof
