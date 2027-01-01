module

public import EditRadius.Traversal

@[expose] public noncomputable section

namespace EditRadius

namespace Insertion

open List

variable {f : Family} {w x t : Word} {cap j : ℕ}

theorem weaken {a b : Family} (s : a ⊆ b) (c : covers b x) : covers a x :=
  fun v hv => c v (s hv)

def blocks (l : Family) (cap : ℕ) (w : Word) :=
  ∀ x : Word, x.length ≤ cap → w <+ x → ¬covers l x

theorem combine (l : Family) (h : ∀ v ∈ l, ∃ g : Family, g ⊆ f ∧
    g.length ≤ nodes f cap j v ∧ blocks g cap v) :
    ∃ g : Family, g ⊆ f ∧ g.length ≤ (l.map (nodes f cap j)).sum ∧
      ∀ v ∈ l, blocks g cap v := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons v l ih =>
    obtain ⟨a,suba,la,ba⟩ := h v (mem_cons_self ..)
    obtain ⟨b,subb,lb,bb⟩ := ih (fun w hw => h w (mem_cons_of_mem _ hw))
    refine ⟨a++b,?_,by rw [length_append,map_cons,sum_cons];omega,?_⟩
    · intro w hw
      exact (mem_append.mp hw).elim (fun m => suba m) (fun m => subb m)
    intro u hu x hx hux c
    rcases mem_cons.mp hu with rfl|m
    · exact ba x hx hux (weaken (fun _ k => mem_append.mpr (.inl k)) c)
    exact bb _ m x hx hux (weaken (fun _ k => mem_append.mpr (.inr k)) c)

theorem failure (b : w.length+j = cap) (h : visit f cap j w = none) :
    ∃ g : Family, g ⊆ f ∧ g.length ≤ nodes f cap j w ∧ blocks g cap w := by
  induction j generalizing w with
  | zero =>
    cases e : missing f w with
    | none => simp [visit,e] at h
    | some t =>
      obtain ⟨m,no⟩ := missing_spec e
      refine ⟨[t],by simp [m],by simp [nodes],?_⟩
      intro x hx sub c
      have len := sub.length_le
      have eq := sub.eq_of_length (by omega)
      exact no (eq.symm ▸ c _ (mem_singleton_self _))
  | succ j ih =>
    cases e : missing f w with
    | none => simp [visit,e] at h
    | some t =>
      obtain ⟨m,no⟩ := missing_spec e
      simp only [visit,e] at h
      have child (v) (hv : v ∈ candidates cap w t) : visit f cap j v = none := by
        cases a : visit f cap j v with
        | none => rfl
        | some y =>
          have q := (findSome?_isSome_iff (f:=visit f cap j) (l:=candidates cap w t)).mpr ⟨v,hv,by simp [a]⟩
          simp [h] at q
      obtain ⟨g,sub,len,bad⟩ := combine (j:=j) (f:=f) (cap:=cap) (candidates cap w t)
        (fun v hv => ih (by have := (candidate_insertion cap w t v hv).2;omega) (child v hv))
      refine ⟨t::g,?_,?_,?_⟩
      · intro a ha
        rcases mem_cons.mp ha with rfl|k
        · exact m
        exact sub k
      · simp only [nodes,e,length_cons];omega
      intro x hx wx c
      obtain ⟨v,hv,vx⟩ := preserve_witness cap w t x wx (c _ (mem_cons_self ..)) hx no
      exact bad v hv x hx vx (weaken (fun _ k => mem_cons_of_mem _ k) c)

/-- **Theorem A** (`ext:insert`). Exactness of the insertion search at a given cap. -/
theorem decision (f : Family) (cap : Nat) :
    (solve f cap).isSome = true ↔ feasible f cap := by
  constructor
  · intro h
    cases e : solve f cap with
    | none => simp [e] at h
    | some x => exact ⟨x,returned_witness f cap x e⟩
  rintro ⟨x,hx,c⟩
  have sub := anchor_ext c
  have le := sub.length_le.trans hx
  rw [solve]
  simp only [le.not_gt,ite_false]
  cases e : visit f cap (cap-(anchor f).length) (anchor f) with
  | some v => rfl
  | none =>
    obtain ⟨g,s,_,bad⟩ := failure (by omega) e
    exact (bad x hx sub (weaken s c)).elim

/-- **Corollary 16** (`cor:insert`). Failed insertion search has a bounded infeasible sublist. -/
theorem small_obstruction (f : Family) (cap : Nat) (hn : f ≠ [])
    (hl : (anchor f).length ≤ cap) (h : ¬ feasible f cap) :
    ∃ sub : Family, sub.Sublist f ∧ ¬ feasible sub cap ∧
      sub.length ≤ 1 + treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) := by
  have none : visit f cap (cap - (anchor f).length) (anchor f) = Option.none := by
    simpa [←decision,solve,hl.not_gt] using h
  obtain ⟨g,s,len,bad⟩ := failure (by omega) none
  let u := anchor f :: g
  let l := f.dedup.filter fun v => v ∈ u
  have same (v) : v ∈ l ↔ v ∈ u := by
    simp [l]
    intro m
    rcases mem_cons.mp m with rfl|k
    · exact anchor_mem hn
    exact s k
  refine ⟨l,filter_sublist.trans (dedup_sublist f),?_,?_⟩
  · rintro ⟨x,hx,c⟩
    have cov : covers u x := weaken (fun v m => (same v).mpr m) c
    exact bad x hx (cov _ (mem_cons_self ..)) (weaken (fun _ k => mem_cons_of_mem _ k) cov)
  have dl : l.Nodup := (nodup_dedup f).filter _
  have bl : l.length ≤ u.length := dl.length_le_of_subset (fun v m => (same v).mp m)
  have n := node_bound f cap hl
  simp only [u,length_cons] at bl
  omega

end Insertion

end EditRadius
