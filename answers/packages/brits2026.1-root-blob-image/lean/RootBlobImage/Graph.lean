import RootBlobImage.GraphDefs

namespace RootBlobImage

theorem step_into_core {a b : Vertex} (h : Step a b) (hb : InCore b) : InCore a := by
  cases a <;> cases b <;> simp_all [Step,steps,InCore]

theorem reach_into_core {a b : Vertex} (h : Reach a b) : InCore b → InCore a := by
  induction h with
  | refl a => exact id
  | step hab _ ih => exact fun hc => step_into_core hab (ih hc)

theorem only_root_edge (e : RootEdge)
    (h : Reach (ends e).1 .u ∨ Reach (ends e).2 .u) : e = .uv := by
  have hc : InCore (ends e).1 ∨ InCore (ends e).2 := by
    rcases h with h | h
    · exact Or.inl (reach_into_core h (Or.inl rfl))
    · exact Or.inr (reach_into_core h (Or.inl rfl))
  cases e <;> simp_all [ends,InCore]

theorem uv_reaches_all : RootReachable .uv := by
  intro x
  have huL : Step .u .hL := by simp [Step,steps]
  have huR : Step .u .hR := by simp [Step,steps]
  have hLl : Step .hL .left := by simp [Step,steps]
  have hRr : Step .hR .right := by simp [Step,steps]
  cases x
  · exact Or.inl (.refl .u)
  · exact Or.inr (.refl .v)
  · exact Or.inl (.step huL (.refl .hL))
  · exact Or.inl (.step huR (.refl .hR))
  · exact Or.inl (.step huL (.step hLl (.refl .left)))
  · exact Or.inl (.step huR (.step hRr (.refl .right)))
  · exact Or.inl (.step huL (.step hLl
      (.step (by simp [Step,steps]) (.refl .a))))
  · exact Or.inl (.step huL (.step hLl
      (.step (by simp [Step,steps]) (.refl .b))))
  · exact Or.inl (.step huR (.step hRr
      (.step (by simp [Step,steps]) (.refl .c))))
  · exact Or.inl (.step huR (.step hRr
      (.step (by simp [Step,steps]) (.refl .d))))

theorem root_reachability_iff (e : RootEdge) : RootReachable e ↔ e = .uv := by
  constructor
  · intro h
    exact only_root_edge e (h .u)
  · rintro rfl
    exact uv_reaches_all

end RootBlobImage
