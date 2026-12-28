module

public import AnchorTrees

@[expose] public section

namespace QuartetSharp

variable {X : Type*} [DecidableEq X]

def Spine.encode : Spine X → Binary (Option X)
  | .target => .leaf none
  | .node b s => .fork (encode s) (b.map some)

omit [DecidableEq X] in
theorem Spine.focus_encode (s : Spine X) : Focus s.encode s := by
  induction s with
  | target => exact .target
  | node b s ih => exact .right b ih

def groupSpine {C : Type*} (branch : C → Binary X) : List C → Spine X
  | [] => .target
  | c :: rest => .node (branch c) (groupSpine branch rest)

theorem depth_groupSpine {C : Type*} [DecidableEq C] (rank : X → C) (branch : C → Binary X)
    (mem : ∀ i x, x ∈ (branch i).leaves ↔ rank x = i) (x : X) (l : List C) :
    depth x (groupSpine branch l) = l.idxOf (rank x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : rank x=i
    · subst i; simp [groupSpine,depth,mem]
    · simp [groupSpine,depth,mem,ih,h,Ne.symm h]

theorem count_groupSpine {C : Type*} [DecidableEq C] (rank : X → C) (branch : C → Binary X)
    (each : ∀ i x, (branch i).leaves.count x = if rank x=i then 1 else 0)
    (x : X) (l : List C) :
    (groupSpine branch l).encode.leaves.count (some x) = l.count (rank x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [groupSpine,Spine.encode,Binary.leaves,List.count_append,Binary.map_leaves,ih]
    rw [List.count_map_of_injective _ _ (Option.some_injective X)]
    by_cases h : rank x=i
    · subst i; simp [each]
    · simp [each,h,Ne.symm h]

theorem Spine.encode_one_target (s : Spine X) : s.encode.leaves.count none = 1 := by
  induction s with
  | target => rfl
  | node b s ih =>
    have z : (b.leaves.map some).count none = 0 := List.count_eq_zero.mpr (by simp)
    simp [encode,Binary.leaves,Binary.map_leaves,ih,z]

/-- Any assignment of all taxa onto the ordered attachment levels is realized by
a binary tree with the full leaf set and with exactly the prescribed quartet comparisons. -/
theorem realize_ranks [Fintype X] {m : ℕ} (rank : X → Fin m) (onto : Function.Surjective rank) :
    ∃ t : Binary (Option X), t.leaves.Perm (none :: (Finset.univ.toList.map some)) ∧
      ∀ a b, treeQuartet a b t = relative (rank a).val (rank b).val := by
  classical
  let labels (i : Fin m) := ((Finset.univ : Finset X).filter (fun x => rank x=i)).toList
  have non (i : Fin m) : labels i ≠ [] := by
    obtain ⟨x,hx⟩ := onto i
    have mem : x ∈ labels i := by simp [labels,hx]
    intro empty
    simp [empty] at mem
  choose branch hb using fun i => branch_with_leaves (labels i) (non i)
  let s := groupSpine branch (List.finRange m)
  have mem (i : Fin m) (x : X) : x ∈ (branch i).leaves ↔ rank x=i := by simp [hb,labels]
  have count (i : Fin m) (x : X) : (branch i).leaves.count x = if rank x=i then 1 else 0 := by
    have hd : (branch i).leaves.Nodup := by rw [hb]; exact Finset.nodup_toList _
    by_cases eq : rank x=i
    · exact (hd.count_of_mem ((mem _ _).mpr eq)).trans (by simp [eq])
    · simp [List.count_eq_zero.mpr (fun h => eq ((mem _ _).mp h)),eq]
  refine ⟨s.encode, List.perm_iff_count.mpr ?_, ?_⟩
  · rintro (_ | x)
    · have prob := s.encode_one_target
      simpa [List.count_eq_zero.mpr (show none ∉ ((Finset.univ : Finset X).toList.map some) by simp)] using prob
    · change (groupSpine branch (List.finRange m)).encode.leaves.count (some x) = _
      rw [count_groupSpine rank branch count]
      simp [(Finset.nodup_toList (Finset.univ : Finset X)).count_of_mem (show x ∈ Finset.univ.toList by simp),
        List.count_map_of_injective _ _ (Option.some_injective X)]
  · intro a b
    rw [tree_reads_position s.focus_encode]
    simp [position,s,depth_groupSpine rank branch mem]

end QuartetSharp
