module
public import TerminalCompression.Cluster
@[expose] public noncomputable section

namespace TerminalCompression

private theorem after_join {left right : List ℕ} {marker : ℕ} (fresh : marker ∉ left) :
    after (left ++ marker :: right) marker = right ++ left := by
  unfold after
  rw [List.idxOf_append]
  simp [fresh, List.drop_append]

/-- Joining the two lifted fan rotations deletes their joining darts and restores the rim list. -/
theorem splice_lift (headPorts tailPorts : List ℕ) (next prev : ℕ)
    (hn : next ∉ headPorts) (hp : prev ∉ tailPorts) :
    after (headPorts ++ [next]) next ++ after (tailPorts ++ [prev]) prev = headPorts ++ tailPorts := by
  rw [after_join (right := []) hn, after_join (right := []) hp]
  rfl

private theorem split_at_first (w : List ℕ) (marker : ℕ) (has : marker ∈ w) :
    ∃ a b, w = a ++ marker :: b ∧ marker ∉ a := by
  induction w with
  | nil => simp at has
  | cons x w ih =>
    by_cases h : x = marker
    · subst x; exact ⟨[],w,rfl,by simp⟩
    · have hw : marker ∈ w := (List.mem_cons.mp has).resolve_left (Ne.symm h)
      obtain ⟨a,b,rfl,ha⟩ := ih hw
      exact ⟨x :: a,b,rfl,by simp [Ne.symm h,ha]⟩

/-- Restoring a joining dart after its fan recovers the endpoint rotation up to a cyclic shift. -/
theorem lift_splice_endpoint (w : List ℕ) (marker : ℕ) (has : marker ∈ w) :
    cyclicEq w (after w marker ++ [marker]) := by
  obtain ⟨left,right,rfl,fresh⟩ := split_at_first w marker has
  refine ⟨left.length + 1, by simp, ?_⟩
  rw [after_join fresh]
  simp [List.drop_append, List.take_append, List.append_assoc,
    List.drop_eq_nil_of_le (Nat.le_succ left.length), List.take_of_length_le (Nat.le_succ left.length)]

private theorem apex_fresh {n : ℕ} (G : Net n) : apex G ∉ G.verts := by
  intro h
  have bound := Finset.le_sup (f := id) h
  simp only [id_eq] at bound
  unfold apex at bound
  omega

private theorem apex_neighbors {n : ℕ} {G : Net n} (hg : rooted G) :
    ins (augment G (apex G)).arcs (apex G) ∪ outs (augment G (apex G)).arcs (apex G) =
      insert G.root (Finset.univ.image G.leaf) := by
  have noOriginalHead {x : ℕ} (h : (x,apex G) ∈ G.arcs) : False :=
    apex_fresh G (hg.2.2.2.1 _ h).2
  have noOriginalTail {x : ℕ} (h : (apex G,x) ∈ G.arcs) : False :=
    apex_fresh G (hg.2.2.2.1 _ h).1
  have noTerminal : apex G ∉ insert G.root (Finset.univ.image G.leaf) := by
    intro h
    rcases Finset.mem_insert.mp h with eq | h
    · exact apex_fresh G (eq.symm ▸ hg.2.1)
    · rw [hg.2.2.2.2.2.2] at h
      exact apex_fresh G (Finset.mem_filter.mp h).1
  ext x
  simp only [ins, outs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, augment, Prod.exists]
  constructor
  · rintro (⟨_, _, ⟨orig | ⟨w, hw, he⟩, rfl⟩, rfl⟩ | ⟨_, _, ⟨orig | ⟨w, hw, he⟩, rfl⟩, rfl⟩)
    · exact (noOriginalHead orig).elim
    · have eq : w = _ := congrArg Prod.fst he
      simpa only [eq] using hw
    · exact (noOriginalTail orig).elim
    · have eq : w = apex G := congrArg Prod.fst he
      exact (noTerminal (eq ▸ hw)).elim
  · intro h
    exact Or.inl ⟨x, apex G, ⟨Or.inr ⟨x,h,rfl⟩,rfl⟩,rfl⟩

/-- The projection transports the full cyclic terminal list and keeps its representatives distinct. -/
theorem project_apex_order {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) :
    project G R (apex G) = (R (apex G)).map (headOf G) ∧
      (project G R (apex G)).Nodup ∧
      (project G R (apex G)).toFinset = insert (comp G).root (Finset.univ.image (comp G).leaf) := by
  classical
  have info := hr.1 (apex G) (Finset.mem_insert_self _ _)
  rw [apex_neighbors hg] at info
  have mem (x : ℕ) (hx : x ∈ R (apex G)) : x ∈ insert G.root (Finset.univ.image G.leaf) :=
    info.2 ▸ List.mem_toFinset.mpr hx
  have inG (x : ℕ) (hx : x ∈ R (apex G)) : x ∈ G.verts := by
    rcases Finset.mem_insert.mp (mem x hx) with rfl | h
    · exact hg.2.1
    · rw [hg.2.2.2.2.2.2] at h
      exact (Finset.mem_filter.mp h).1
  have eq : project G R (apex G) = (R (apex G)).map (headOf G) := by
    simp only [project, ite_true]
    apply List.map_congr_left
    intro x hx
    exact ite_eq_right (by intro h; exact apex_fresh G (h ▸ inG x hx))
  refine ⟨eq, ?_, ?_⟩
  · rw [eq]
    exact info.1.map_on (fun x hx y hy h => terminal_classes_injective hn hg (mem x hx) (mem y hy) h)
  · have image : ((R (apex G)).map (headOf G)).toFinset = (R (apex G)).toFinset.image (headOf G) := by
      ext x
      simp
    rw [eq, image, info.2, Finset.image_insert, Finset.image_image]
    rfl

end TerminalCompression
