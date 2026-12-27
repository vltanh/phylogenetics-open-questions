module
public import SmallDuplication.Defs

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}

lemma SimplePath.prefix {R : Fin v → Fin v → Prop} {l r : List (Fin v)}
    (h : SimplePath R a b (l ++ x :: r)) : SimplePath R a x (l ++ [x]) := by
  have e : l ++ x :: r = (l ++ [x]) ++ r := by simp
  rw [e] at h
  exact ⟨by cases l <;> simpa [SimplePath] using h.1, by simp,
    h.2.2.1.left_of_append,(List.nodup_append.mp h.2.2.2).1⟩

lemma SimplePath.chain {R : Fin v → Fin v → Prop} {l : List (Fin v)}
    (h : SimplePath R a b l) (P : Fin v → Prop)
    (init : P a) (step : ∀ i j, R i j → P i → P j) : P b := by
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp h.1
  induction w generalizing a with
  | nil =>
    have e : a = b := Option.some.inj h.2.1
    exact e ▸ init
  | cons c w ih =>
    have t := List.isChain_cons.mp h.2.2.1
    exact ih (a:=c) (step a c (t.1 _ rfl) init) ⟨rfl, by simpa [List.getLast?_cons] using h.2.1,
      t.2,(List.nodup_cons.mp h.2.2.2).2⟩

lemma SimplePath.extend {R : Fin v → Fin v → Prop} {l : List (Fin v)}
    (h : SimplePath R a b l) (k : R b x) : ∃ t, SimplePath R a x t := by
  by_cases hx : x ∈ l
  · obtain ⟨i,j,rfl⟩ := List.append_of_mem hx
    exact ⟨_,h.prefix⟩
  · refine ⟨l ++ [x],?_,by simp,h.2.2.1.append (by simp) ?_,?_⟩
    · simp [List.head?_append,h.1]
    · simpa [h.2.1] using k
    · simp only [List.nodup_append, h.2.2.2,List.nodup_singleton,List.mem_singleton]
      exact ⟨trivial,trivial,fun i hi j hj e => hx (by rwa [← hj,← e])⟩

lemma side_self (G : GeneTree v n) (a b : Fin v) : Side G a b a :=
  ⟨[a],rfl,rfl,by simp,by simp⟩

lemma Side.step (h : Side G a b x) (e : G.adjacent x y)
    (k : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) : Side G a b y := by
  obtain ⟨_,p⟩ := h
  exact p.extend ⟨e,k⟩

lemma IsBinaryTree.rev (g : IsBinaryTree G) (e : G.adjacent a b) : G.adjacent b a :=
  (g.1 a b).mp e

lemma IsBinaryTree.ne (g : IsBinaryTree G) (e : G.adjacent a b) : a ≠ b :=
  fun h => g.2.1 a (h.symm ▸ e)

lemma Side.normal {l : List (Fin v)}
    (h : SimplePath (fun x y => G.adjacent x y ∧
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) a u l) :
    SimplePath G.adjacent a u l :=
  ⟨h.1,h.2.1,h.2.2.1.imp (fun _ _ k => k.1),h.2.2.2⟩

lemma IsBinaryTree.away (g : IsBinaryTree G) (e : G.adjacent a b) :
    ¬Side G a b b := by
  rintro ⟨l,h⟩
  have eq : l = [a,b] := (g.2.2.1 a b).unique (Side.normal h)
    ⟨rfl,rfl,by simp [e],by simp [g.ne e]⟩
  subst l
  simpa using h.2.2.1

lemma IsBinaryTree.cover (g : IsBinaryTree G) (_e : G.adjacent a b) (x : Fin v) :
    Side G a b x ∨ Side G b a x := by
  obtain ⟨l,h,_⟩ := g.2.2.1 a x
  apply h.chain _ (.inl (side_self G a b))
  intro i j ij k
  by_cases z : j = a
  · exact .inl (z.symm ▸ side_self G a b)
  by_cases w : j = b
  · exact .inr (w.symm ▸ side_self G b a)
  exact k.imp (fun p => p.step ij (by tauto)) (fun p => p.step ij (by tauto))

lemma IsBinaryTree.excl (g : IsBinaryTree G) (e : G.adjacent a b)
    (h : Side G a b x) (k : Side G b a x) : False := by
  obtain ⟨_,p⟩ := h
  obtain ⟨pathB,q⟩ := k
  have ha : a ∉ pathB := by
    intro h
    obtain ⟨l,r,eq⟩ := List.append_of_mem h
    subst pathB
    exact g.away (g.rev e) ⟨_,q.prefix⟩
  have path : SimplePath G.adjacent a x (a :: pathB) :=
    ⟨rfl,by simp [List.getLast?_cons,q.2.1],
      List.isChain_cons.mpr ⟨by simpa [q.1] using e,(Side.normal q).2.2.1⟩,
      List.nodup_cons.mpr ⟨ha,q.2.2.2⟩⟩
  have eq := (g.2.2.1 a x).unique (Side.normal p) path
  rw [eq] at p
  have s := (List.isChain_cons.mp p.2.2.1).1 b q.1
  exact s.2 (.inl ⟨rfl,rfl⟩)

lemma IsBinaryTree.flip (g : IsBinaryTree G) (e : G.adjacent a b) (h : ¬Side G a b x) :
    Side G b a x := (g.cover e x).resolve_left h

/-- If neither near endpoint lies across the other cut, the far sides are disjoint. -/
lemma IsBinaryTree.nested (g : IsBinaryTree G) (e : G.adjacent a b)
    (_k : G.adjacent u p) (hu : Side G b a u) (ha : Side G p u a)
    (hx : Side G a b x) : Side G p u x := by
  obtain ⟨l,h⟩ := hx
  suffices r : Side G a b x ∧ Side G p u x from r.2
  refine h.chain (fun i => Side G a b i ∧ Side G p u i) ⟨side_self G a b,ha⟩ ?_
  intro i j ij z
  have q := z.1.step ij.1 ij.2
  refine ⟨q,z.2.step ij.1 ?_⟩
  rintro (⟨_,rfl⟩|⟨rfl,_⟩)
  · exact g.excl e q hu
  · exact g.excl e z.1 hu

end SmallDuplication
