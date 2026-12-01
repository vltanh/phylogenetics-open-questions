import ClonalMDMT.Perfect

namespace ClonalMDMT

@[simp] theorem commonPrefix_self (p : Path) : commonPrefix p p = p := by
  induction p <;> simp_all [commonPrefix]

theorem clone_image (f : α → Path) (a : α) (T : Shape) :
    lcaImage f (clone a T) = f a := by
  induction T <;> simp_all [clone, lcaImage]

theorem clone_lca_cost (f : α → Path) (a : α) (T : Shape) :
    lcaCost f (clone a T) = T.totalWeight := by
  induction T with
  | leaf => simp [clone, lcaCost, Shape.totalWeight]
  | fork w L R ihL ihR =>
      simp only [clone, lcaCost, lcaImage, clone_image, commonPrefix_self, or_self,
        if_true, ihL, ihR, Shape.totalWeight]
      omega

theorem pad_lca_lower (f : α → Path) (bs : List α) (G : Gene α) :
    lcaCost f G ≤ lcaCost f (pad bs G) := by
  induction bs with
  | nil => exact le_refl _
  | cons b bs ih => simp only [pad, lcaCost]; split_ifs <;> omega

theorem clone_labels (a x : α) (T : Shape) :
    x ∈ (clone a T).leaves ↔ x = a := by
  induction T <;> simp_all [clone, Gene.leaves]

theorem pad_labels (a x : α) (bs : List α) (T : Shape) :
    x ∈ (pad bs (clone a T)).leaves ↔ x ∈ bs ++ [a] := by
  induction bs <;> simp_all [pad, Gene.leaves, clone_labels, or_assoc]

theorem image_congr {f g : α → Path} (G : Gene α)
    (h : ∀ x ∈ G.leaves, f x = g x) : lcaImage f G = lcaImage g G := by
  revert h
  induction G with
  | leaf a => intro h; exact h a (by simp [Gene.leaves])
  | fork w L R ihL ihR =>
      intro h
      have hl := ihL (fun x hx => h x (by simp [Gene.leaves, hx]))
      have hr := ihR (fun x hx => h x (by simp [Gene.leaves, hx]))
      simp [lcaImage, hl, hr]

theorem cost_congr {f g : α → Path} (G : Gene α)
    (h : ∀ x ∈ G.leaves, f x = g x) : lcaCost f G = lcaCost g G := by
  revert h
  induction G with
  | leaf a => intro h; rfl
  | fork w L R ihL ihR =>
      intro h
      have hL : ∀ x ∈ L.leaves, f x = g x := fun x hx => h x (by simp [Gene.leaves, hx])
      have hR : ∀ x ∈ R.leaves, f x = g x := fun x hx => h x (by simp [Gene.leaves, hx])
      simp [lcaCost, ihL hL, ihR hR, image_congr L hL, image_congr R hR,
        image_congr (.fork w L R) h]

theorem prepend_image (b : Bool) (f : α → Path) (G : Gene α) :
    lcaImage (fun x => b :: f x) G = b :: lcaImage f G := by
  induction G <;> simp_all [lcaImage, commonPrefix]

theorem prepend_cost (b : Bool) (f : α → Path) (G : Gene α) :
    lcaCost (fun x => b :: f x) G = lcaCost f G := by
  induction G with
  | leaf a => rfl
  | fork w L R ihL ihR => simp [lcaCost, prepend_image, ihL, ihR]

/-- Genuine canonical species tree and its leaf locations, built recursively.
Both the leaf labels and the LCA images are verified in the statement. -/
theorem canonical_lca {bs : List α} {a : α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    ∃ f : α → Path,
      (∀ x ∈ bs ++ [a], LeafAt (caterpillar bs a) (f x) x) ∧
      lcaImage f (pad bs (clone a T)) = [] ∧
      lcaCost f (pad bs (clone a T)) = T.totalWeight := by
  classical
  revert hn
  induction bs with
  | nil =>
      intro hn
      refine ⟨fun _ => [], ?_, ?_, ?_⟩
      · intro x hx
        have he : x = a := by simpa using hx
        subst x
        exact .here a
      · simpa [pad] using clone_image (fun _ : α => ([] : Path)) a T
      · exact clone_lca_cost _ a T
  | cons b bs ih =>
      intro hn
      simp only [List.cons_append, List.nodup_cons] at hn
      obtain ⟨f, hloc, hi, hc⟩ := ih hn.2
      let g : α → Path := fun x => if x = b then [false] else true :: f x
      have hrest : ∀ x ∈ (pad bs (clone a T)).leaves, g x = true :: f x := by
        intro x hx
        have hx' := (pad_labels a x bs T).mp hx
        have hne : x ≠ b := by intro he; subst x; exact hn.1 hx'
        simp [g, hne]
      have hi' : lcaImage g (pad bs (clone a T)) = [true] := by
        rw [image_congr _ hrest, prepend_image, hi]
      have hc' : lcaCost g (pad bs (clone a T)) = T.totalWeight := by
        rw [cost_congr _ hrest, prepend_cost, hc]
      refine ⟨g, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.cons_append, List.mem_cons] at hx
        rcases hx with he | hx
        · subst x
          simpa [g, caterpillar] using
            (@LeafAt.left α (.leaf b) (caterpillar bs a) [] b (.here b))
        · have hne : x ≠ b := by intro he; subst x; exact hn.1 hx
          simpa [g, hne, caterpillar] using LeafAt.right (hloc x hx)
      · simp [pad, lcaImage, g, hi', commonPrefix]
      · simp [pad, lcaCost, lcaImage, g, hi', hc', commonPrefix]

theorem lca_exact {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    IsLeast (LCAAchievable a bs T) T.totalWeight := by
  constructor
  · obtain ⟨f, hf, _, hc⟩ := canonical_lca hn T
    exact ⟨caterpillar bs a, caterpillar_target hn, f, hf, hc⟩
  · intro c hc
    rcases hc with ⟨S, _, f, _, rfl⟩
    have hh := pad_lca_lower f bs (clone a T)
    simpa [clone_lca_cost] using hh

theorem perfect_weight (h : ℕ) : (perfect h).totalWeight = 2 ^ h - 1 := by
  induction h with
  | zero => simp [perfect, Shape.totalWeight]
  | succ h ih =>
      have hp := two_power_positive h
      simp only [perfect, Shape.totalWeight, ih, pow_succ]
      omega

theorem perfect_lca {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (h : ℕ) :
    IsLeast (LCAAchievable a bs (perfect h)) (2 ^ h - 1) := by
  simpa [perfect_weight] using lca_exact hn (perfect h)

/-- At p=h, the two exact optima are h and 2^h−1. -/
theorem exponential_separation {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (h : ℕ) (hlen : bs.length = h) :
    IsLeast (Achievable a bs (perfect h)) h ∧
      IsLeast (LCAAchievable a bs (perfect h)) (2 ^ h - 1) := by
  constructor
  · simpa [hlen] using perfect_mdmt hn h
  · exact perfect_lca hn h

end ClonalMDMT
