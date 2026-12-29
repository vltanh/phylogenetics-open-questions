import PPMSubset.CyclicDefs

open scoped BigOperators
open Classical

namespace PPMSubset.Cyclic
noncomputable section

attribute [local instance] Classical.propDecidable

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {a : Option α → Finset α → Prop}
variable {S T : Finset α} {p f g : α → Option α}

theorem reaches_some_iff (x : α) : Reaches p (some x) ↔ Reaches p (p x) := by
  constructor
  · intro h
    cases h with
    | step _ h => exact h
  · exact Reaches.step x

theorem reaches_transfer (hc : Closed T p)
    (he : ∀ x ∈ T, f x = p x) :
    ∀ z, Reaches p z → (∀ x, z = some x → x ∈ T) → Reaches f z := by
  intro z hr
  induction hr with
  | root =>
      intro _
      exact Reaches.root
  | step x hr ih =>
      intro hz
      have hx := hz x rfl
      apply Reaches.step
      rw [he x hx]
      apply ih
      intro y hy
      exact hc x hx y hy

theorem closed_no_root_unreachable (hc : Closed T p)
    (hn : ∀ x ∈ T, p x ≠ none) :
    ∀ z, Reaches p z → ∀ x, z = some x → x ∈ T → False := by
  intro z hr
  induction hr with
  | root =>
      intro x hx
      cases hx
  | step x hr ih =>
      intro y hxy hy
      have hxy' : x = y := Option.some.inj hxy
      subst y
      obtain ⟨v, hp⟩ : ∃ v, p x = some v := by
        cases hp : p x with
        | none => exact False.elim (hn x hy hp)
        | some v => exact ⟨v, rfl⟩
      exact ih v hp (hc x hy v hp)

@[simp] theorem mem_component (x : α) :
    x ∈ Component S p ↔ x ∈ S ∧ Reaches p (some x) := by
  classical
  simp [Component]

theorem component_subset : Component S p ⊆ S := by
  intro x hx
  exact ((mem_component x).mp hx).1

theorem component_closed (hc : Closed S p) : Closed (Component S p) p := by
  intro x hx y hp
  obtain ⟨hxS, hxR⟩ := (mem_component x).mp hx
  apply (mem_component y).mpr
  refine ⟨hc x hxS y hp, ?_⟩
  simpa [hp] using (reaches_some_iff x).mp hxR

theorem complement_closed (hc : Closed S p) : Closed (S \ Component S p) p := by
  intro x hx y hp
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
  apply Finset.mem_sdiff.mpr
  refine ⟨hc x hxS y hp, ?_⟩
  intro hyT
  apply hxT
  apply (mem_component x).mpr
  refine ⟨hxS, ?_⟩
  apply (reaches_some_iff x).mpr
  simpa [hp] using ((mem_component y).mp hyT).2

theorem complement_no_root :
    ∀ x ∈ S \ Component S p, p x ≠ none := by
  intro x hx hp
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
  apply hxT
  apply (mem_component x).mpr
  refine ⟨hxS, ?_⟩
  apply (reaches_some_iff x).mpr
  rw [hp]
  exact Reaches.root

theorem restrict_closed (hc : Closed T p) : Closed T (Restrict T p) := by
  intro x hx y hy
  exact hc x hx y (by simpa [Restrict, hx] using hy)

theorem restrict_normalized : Normalized T (Restrict T p) := by
  intro x hx
  simp [Restrict, hx]

theorem restrict_children (hTS : T ⊆ S) (v : Option α)
    (hinto : ∀ x ∈ S, p x = v → x ∈ T) :
    Children T (Restrict T p) v = Children S p v := by
  ext x
  simp only [Children, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hTS hx, by simpa [Restrict, hx] using hp⟩
  · rintro ⟨hx, hp⟩
    have hxT := hinto x hx hp
    exact ⟨hxT, by simpa [Restrict, hxT] using hp⟩

theorem restrict_component_tree (h : BValid a S p) :
    TreeValid a (Component S p) (Restrict (Component S p) p) := by
  have hc := component_closed h.closed
  refine ⟨⟨restrict_closed hc, restrict_normalized, ?_, ?_⟩, ?_⟩
  · intro v hv
    have he : Children (Component S p) (Restrict (Component S p) p) (some v) =
        Children S p (some v) := by
      apply restrict_children component_subset
      intro x hx hp
      apply (mem_component x).mpr
      refine ⟨hx, ?_⟩
      apply (reaches_some_iff x).mpr
      simpa [hp] using ((mem_component v).mp hv).2
    rw [he]
    exact h.admissible v (component_subset hv)
  · have he : Children (Component S p) (Restrict (Component S p) p) none =
        Children S p none := by
      apply restrict_children component_subset
      intro x hx hp
      apply (mem_component x).mpr
      refine ⟨hx, ?_⟩
      apply (reaches_some_iff x).mpr
      rw [hp]
      exact Reaches.root
    rw [he]
    exact h.root_admissible
  · intro x hx
    apply reaches_transfer hc (fun y hy => by simp [Restrict, hy])
      (some x) ((mem_component x).mp hx).2
    intro y hy
    have hxy := Option.some.inj hy
    simpa [← hxy] using hx

theorem restrict_complement_maps (h : BValid a S p) :
    AValid a (S \ Component S p) (Restrict (S \ Component S p) p) := by
  refine ⟨restrict_closed (complement_closed h.closed), restrict_normalized, ?_, ?_⟩
  · intro v hv
    have he : Children (S \ Component S p) (Restrict (S \ Component S p) p) (some v) =
        Children S p (some v) := by
      apply restrict_children Finset.sdiff_subset
      intro x hx hp
      apply Finset.mem_sdiff.mpr
      refine ⟨hx, ?_⟩
      intro hxT
      exact (Finset.mem_sdiff.mp hv).2 (component_closed h.closed x hxT v hp)
    rw [he]
    exact h.admissible v (Finset.mem_sdiff.mp hv).1
  · intro x hx
    simpa [Restrict, hx] using complement_no_root x hx

theorem glue_closed (hTS : T ⊆ S) (hf : Closed T f)
    (hg : Closed (S \ T) g) : Closed S (Glue T f g) := by
  intro x hx y hy
  by_cases hxT : x ∈ T
  · exact hTS (hf x hxT y (by simpa [Glue, hxT] using hy))
  · exact (Finset.mem_sdiff.mp
      (hg x (Finset.mem_sdiff.mpr ⟨hx, hxT⟩) y (by simpa [Glue, hxT] using hy))).1

theorem glue_normalized (hTS : T ⊆ S) (hg : Normalized (S \ T) g) :
    Normalized S (Glue T f g) := by
  intro x hx
  have hxT : x ∉ T := fun ht => hx (hTS ht)
  have hxU : x ∉ S \ T := fun hu => hx (Finset.mem_sdiff.mp hu).1
  simpa [Glue, hxT] using hg x hxU

theorem glue_children_left (hTS : T ⊆ S) (hg : AValid a (S \ T) g)
    (v : Option α) (hv : ∀ y, v = some y → y ∈ T) :
    Children S (Glue T f g) v = Children T f v := by
  ext x
  simp only [Children, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩
    by_cases hxT : x ∈ T
    · exact ⟨hxT, by simpa [Glue, hxT] using hp⟩
    · have hxU := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
      have hpx : g x = v := by simpa [Glue, hxT] using hp
      cases v with
      | none => exact False.elim (hg.no_root x hxU hpx)
      | some y =>
          have hyU := hg.closed x hxU y hpx
          exact False.elim ((Finset.mem_sdiff.mp hyU).2 (hv y rfl))
  · rintro ⟨hx, hp⟩
    exact ⟨hTS hx, by simpa [Glue, hx] using hp⟩

theorem glue_children_right (hf : Closed T f) (v : α) (hv : v ∈ S \ T) :
    Children S (Glue T f g) (some v) = Children (S \ T) g (some v) := by
  ext x
  simp only [Children, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩
    by_cases hxT : x ∈ T
    · have hvT := hf x hxT v (by simpa [Glue, hxT] using hp)
      exact False.elim ((Finset.mem_sdiff.mp hv).2 hvT)
    · exact ⟨Finset.mem_sdiff.mpr ⟨hx, hxT⟩, by simpa [Glue, hxT] using hp⟩
  · rintro ⟨hx, hp⟩
    obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
    exact ⟨hxS, by simpa [Glue, hxT] using hp⟩

theorem glue_valid (hTS : T ⊆ S) (hf : TreeValid a T f)
    (hg : AValid a (S \ T) g) : BValid a S (Glue T f g) := by
  refine ⟨glue_closed hTS hf.base.closed hg.closed,
    glue_normalized hTS hg.normalized, ?_, ?_⟩
  · intro v hv
    by_cases hvT : v ∈ T
    · rw [glue_children_left hTS hg (some v) (by
        intro y hy
        have hvy := Option.some.inj hy
        simpa [← hvy] using hvT)]
      exact hf.base.admissible v hvT
    · have hvU := Finset.mem_sdiff.mpr ⟨hv, hvT⟩
      rw [glue_children_right hf.base.closed v hvU]
      exact hg.admissible v hvU
  · rw [glue_children_left hTS hg none (by intro y hy; cases hy)]
    exact hf.base.root_admissible

theorem glue_component (hTS : T ⊆ S) (hf : TreeValid a T f)
    (hg : AValid a (S \ T) g) : Component S (Glue T f g) = T := by
  ext x
  rw [mem_component]
  constructor
  · rintro ⟨hxS, hxR⟩
    by_contra hxT
    have hc : Closed (S \ T) (Glue T f g) := by
      intro y hy z hz
      have hyT := (Finset.mem_sdiff.mp hy).2
      exact hg.closed y hy z (by simpa [Glue, hyT] using hz)
    have hn : ∀ y ∈ S \ T, Glue T f g y ≠ none := by
      intro y hy
      simpa [Glue, (Finset.mem_sdiff.mp hy).2] using hg.no_root y hy
    exact closed_no_root_unreachable hc hn (some x) hxR x rfl
      (Finset.mem_sdiff.mpr ⟨hxS, hxT⟩)
  · intro hxT
    refine ⟨hTS hxT, ?_⟩
    apply reaches_transfer hf.base.closed (fun y hy => by simp [Glue, hy])
      (some x) (hf.reaches x hxT)
    intro y hy
    have hxy := Option.some.inj hy
    simpa [← hxy] using hxT

theorem restrict_glue_left (hf : Normalized T f) :
    Restrict T (Glue T f g) = f := by
  funext x
  by_cases hx : x ∈ T
  · simp [Restrict, Glue, hx]
  · simp [Restrict, hx, hf x hx]

theorem restrict_glue_right (hg : Normalized (S \ T) g) :
    Restrict (S \ T) (Glue T f g) = g := by
  funext x
  by_cases hx : x ∈ S \ T
  · simp [Restrict, Glue, hx, (Finset.mem_sdiff.mp hx).2]
  · simp [Restrict, hx, hg x hx]

theorem glue_restrict (hTS : T ⊆ S) (hp : Normalized S p) :
    Glue T (Restrict T p) (Restrict (S \ T) p) = p := by
  funext x
  by_cases hxT : x ∈ T
  · simp [Glue, Restrict, hxT]
  · by_cases hxS : x ∈ S
    · have hxU : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
      simp [Glue, Restrict, hxT, hxU]
    · have hxU : x ∉ S \ T := fun h => hxS (Finset.mem_sdiff.mp h).1
      simp [Glue, Restrict, hxT, hxU, hp x hxS]

def split (p : BMaps a S) : Pieces a S :=
  ⟨⟨Component S p.val, component_subset⟩,
   ⟨⟨Restrict (Component S p.val) p.val, restrict_component_tree p.property⟩,
    ⟨Restrict (S \ Component S p.val) p.val, restrict_complement_maps p.property⟩⟩⟩

def join (d : Pieces a S) : BMaps a S :=
  ⟨Glue d.fst.val d.snd.fst.val d.snd.snd.val,
   glue_valid d.fst.property d.snd.fst.property d.snd.snd.property⟩

theorem join_split (p : BMaps a S) : join (split p) = p := by
  apply Subtype.ext
  exact glue_restrict component_subset p.property.normalized

theorem split_join (d : Pieces a S) : split (join d) = d := by
  rcases d with ⟨⟨T, hTS⟩, ⟨⟨f, hf⟩, ⟨g, hg⟩⟩⟩
  have hc := glue_component hTS hf hg
  have hl := restrict_glue_left (g := g) hf.base.normalized
  have hr := restrict_glue_right (f := f) hg.normalized
  have ext : ∀ d : Pieces a S, d.fst.val = T → d.snd.1.val = f → d.snd.2.val = g →
      d = ⟨⟨T, hTS⟩, ⟨⟨f, hf⟩, ⟨g, hg⟩⟩⟩ := by
    rintro ⟨⟨V, hV⟩, ⟨⟨F, hF⟩, ⟨G, hG⟩⟩⟩ hv h₁ h₂
    change V = T at hv
    change F = f at h₁
    change G = g at h₂
    subst V F G
    rfl
  apply ext
  · exact hc
  · simp only [split, join, hc, hl]
  · simp only [split, join, hc, hr]

/-- The decomposition uses the actual vertices whose parent paths reach the root. -/
def componentEquiv : BMaps a S ≃ Pieces a S where
  toFun := split
  invFun := join
  left_inv := join_split
  right_inv := split_join

/-- Exact root-component convolution, with no acyclicity assumption. -/
theorem root_component_count :
    Fintype.card (BMaps a S) =
      ∑ T : {T : Finset α // T ⊆ S},
        Fintype.card (Trees a T.val) * Fintype.card (AMaps a (S \ T.val)) := by
  classical
  rw [Fintype.card_congr (componentEquiv (a := a) (S := S))]
  simp [Pieces, Fintype.card_sigma, Fintype.card_prod]

/-- There is one empty root-free parent map, independently of the predicates. -/
def emptyAMapsEquiv : AMaps a (∅ : Finset α) ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨fun _ => none, {
    closed := by intro x hx; simp at hx
    normalized := by intro x _; rfl
    admissible := by intro v hv; simp at hv
    no_root := by intro x hx; simp at hx }⟩
  left_inv := by
    intro p
    apply Subtype.ext
    funext x
    exact (p.property.normalized x (by simp)).symm
  right_inv := by intro u; cases u; rfl

theorem empty_A_count : Fintype.card (AMaps a (∅ : Finset α)) = 1 := by
  rw [Fintype.card_congr (emptyAMapsEquiv (a := a))]
  simp

theorem count_split : BCount a S = TreeCount a S + ProperCount a S := by
  let I := {T : Finset α // T ⊆ S}
  let full : I := ⟨S, fun _ h => h⟩
  have heq : ∀ T : I, T.val = S ↔ T = full := by
    intro T
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  have hs : (∑ T : I, if T.val = S then TreeCount a S else 0) = TreeCount a S := by
    simp only [heq]
    simp
  have ht : ∀ T : I,
      TreeCount a T.val * ACount a (S \ T.val) =
        (if T.val = S then TreeCount a S else 0) +
        (if T.val = S then 0 else TreeCount a T.val * ACount a (S \ T.val)) := by
    intro T
    by_cases h : T.val = S
    · simp [h, ACount, empty_A_count]
    · simp [h]
  change Fintype.card (BMaps a S) = _
  rw [root_component_count]
  change (∑ T : I, TreeCount a T.val * ACount a (S \ T.val)) = _
  calc
    (∑ T : I, TreeCount a T.val * ACount a (S \ T.val)) =
        ∑ T : I, ((if T.val = S then TreeCount a S else 0) +
          (if T.val = S then 0 else TreeCount a T.val * ACount a (S \ T.val))) := by
      apply Finset.sum_congr rfl
      intro T _
      exact ht T
    _ = TreeCount a S + ProperCount a S := by
      rw [Finset.sum_add_distrib, hs]
      rfl

/-- Proper subsets are already available when the recurrence is evaluated by size. -/
theorem tree_count_recurrence :
    TreeCount a S = BCount a S - ProperCount a S := by
  have h := count_split (a := a) (S := S)
  omega

end
end PPMSubset.Cyclic
