module
public import RankToll
@[expose] public section
namespace MultisetReconstruction
variable {E X : Type*} [DecidableEq E]

def shared : List E → List E → List E
  | x::xs,y::ys => if x=y then x::shared xs ys else []
  | _,_ => []

theorem shared_prefix (p q : List E) : (shared p q <+: p) ∧ (shared p q <+: q) := by
  induction p generalizing q with
  | nil => simp [shared]
  | cons x xs ih =>
    cases q with
    | nil => simp [shared]
    | cons y ys =>
      by_cases eq : x=y
      · subst y
        obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih ys
        exact ⟨⟨a,by simp [shared,ha]⟩,⟨b,by simp [shared,hb]⟩⟩
      · simp [shared,eq]

def depth (cost : E → ℕ) (p : List E) := (p.map cost).sum

omit [DecidableEq E] in
theorem depth_prefix (cost : E → ℕ) {p q : List E} (h : p <+: q) : depth cost p ≤ depth cost q := by
  obtain ⟨s,rfl⟩ := h
  simp [depth]

def treeDistance (cost : E → ℕ) (p q : List E) :=
  (depth cost p - depth cost (shared p q)) + (depth cost q - depth cost (shared p q))

theorem meet_formula (cost : E → ℕ) (p q : List E) :
    (depth cost p + depth cost q - treeDistance cost p q)/2 = depth cost (shared p q) := by
  obtain ⟨a,b⟩ := shared_prefix p q
  have h := depth_prefix cost a
  have k := depth_prefix cost b
  unfold treeDistance
  omega

def levels (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | w::ws => a::levels (a+w) ws

theorem mem_levels (a n : ℕ) (w : List ℕ) :
    n∈levels a w ↔ ∃ p, p <+: w ∧ a+p.sum=n := by
  induction w generalizing a with
  | nil =>
    simp [levels]
    omega
  | cons x xs ih =>
    rw [levels,List.mem_cons]
    constructor
    · rintro (rfl|h)
      · exact ⟨[],List.nil_prefix,by simp⟩
      · obtain ⟨p,⟨q,hq⟩,eq⟩ := (ih _).mp h
        exact ⟨x::p,⟨q,by simp [hq]⟩,by simp only [List.sum_cons];omega⟩
    · rintro ⟨p,⟨q,hq⟩,eq⟩
      cases p with
      | nil => left;simpa using eq.symm
      | cons y ys =>
        simp only [List.cons_append,List.cons.injEq] at hq
        rcases hq with ⟨rfl,hq⟩
        right
        apply (ih _).mpr
        exact ⟨ys,⟨q,hq⟩,by simp [List.sum_cons,Nat.add_assoc] at eq ⊢;omega⟩

theorem sorted_levels (a : ℕ) (w : List ℕ) (pos : ∀ e∈w, 0<e) : (levels a w).SortedLT := by
  induction w generalizing a with
  | nil => simp [levels,List.sortedLT_iff_pairwise]
  | cons x xs ih =>
    rw [List.sortedLT_iff_pairwise,levels]
    apply List.pairwise_cons.mpr
    constructor
    · intro v hv
      obtain ⟨p,_,eq⟩ := (mem_levels (a+x) v xs).mp hv
      have hx := pos x (by simp)
      omega
    · exact (ih _ (fun z h=>pos z (List.mem_cons_of_mem _ h))).pairwise

def gaps : List ℕ → List ℕ
  | x::y::zs => (y-x)::gaps (y::zs)
  | _ => []

theorem gaps_levels (a : ℕ) (w : List ℕ) : gaps (levels a w) = w := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [gaps,levels]
    | cons y ys =>
      change (a+x-a)::gaps (levels (a+x) (y::ys)) = x::y::ys
      simp [ih]

omit [DecidableEq E] in
private theorem prefix_lift (f : E → ℕ) (p : List ℕ) (q : List E) (h : p <+: q.map f) :
    ∃ u, u <+: q ∧ u.map f = p := by
  induction q generalizing p with
  | nil => simp at h; subst p; exact ⟨[],by simp,by simp⟩
  | cons z zs ih =>
    cases p with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons a as =>
      obtain ⟨l,eq⟩ := h
      simp only [List.cons_append,List.map_cons,List.cons.injEq] at eq
      obtain ⟨u,⟨v,hv⟩,hu⟩ := ih as ⟨l,eq.2⟩
      exact ⟨z::u,⟨v,by simp [hv]⟩,by simp [eq.1,hu]⟩

/-- Every vertex on the compacted path occurs as the meet with an observed
taxon: an off-path branch supplies one, or the vertex itself is labelled. -/
def Visible (paths : X → List E) (x : X) :=
  ∀ p, p <+: paths x → ∃ y, shared (paths x) (paths y) = p

def meetingRows [Fintype X] (rootD : X → ℕ) (D : X → X → ℕ) (x : X) : List ℕ :=
  (Finset.univ.image (fun y => (rootD x + rootD y - D x y)/2)).sort (·≤·)

theorem visible_levels [Fintype X] (paths : X → List E) (cost : E → ℕ) (x : X)
    (positive : ∀ e∈paths x, 0<cost e) (vis : Visible paths x) :
    meetingRows (fun i => depth cost (paths i)) (fun i j => treeDistance cost (paths i) (paths j)) x =
      levels 0 ((paths x).map cost) := by
  let L := levels 0 ((paths x).map cost)
  have eq : Finset.univ.image (fun y => (depth cost (paths x) + depth cost (paths y) -
      treeDistance cost (paths x) (paths y))/2) = L.toFinset := by
    ext h
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset,meet_formula]
    constructor
    · rintro ⟨y,rfl⟩
      apply (mem_levels _ _ _).mpr
      have pre := (shared_prefix (paths x) (paths y)).1
      refine ⟨(shared (paths x) (paths y)).map cost,pre.map cost,?_⟩
      simp [depth]
    · intro hit
      obtain ⟨p,hp,eq⟩ := (mem_levels _ _ _).mp hit
      obtain ⟨u,hu,pu⟩ := prefix_lift cost p (paths x) hp
      obtain ⟨y,hy⟩ := vis u hu
      exact ⟨y,by simp [hy,depth,pu] at *;omega⟩
  unfold meetingRows
  rw [eq]
  apply List.SortedLT.sort_toFinset
  apply sorted_levels
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  exact positive z hz

/-- Executable decoding of the rank and diamond multiplicity on every edge
of a visible root-to-taxon path, from the scalar distance matrix alone. -/
theorem recover_from_distances [Fintype X] (paths : X → List E) (cost : E → ℕ)
    (x : X) (positive : ∀ e∈paths x, 0<cost e) (vis : Visible paths x)
    (actual : List Run) (weights : (paths x).map cost = weighted 0 actual) :
    recoverPath 0 (gaps (meetingRows (fun i=>depth cost (paths i))
      (fun i j=>treeDistance cost (paths i) (paths j)) x)) = some actual := by
  rw [visible_levels paths cost x positive vis,gaps_levels,weights,recoverPath_weighted]

end MultisetReconstruction
