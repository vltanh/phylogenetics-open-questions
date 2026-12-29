module

public import BlockParsimony.Travel
public import BlockParsimony.Difference

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {b : B} {v u : V} {S : Finset V}

theorem near_mem (h : u ∈ g.near S v) : u ∈ S := by
  simp only [Net.near,Net.children,mem_union,mem_inter,mem_filter] at h
  tauto

theorem near_symm (hv : v ∈ S) (h : u ∈ g.near S v) : v ∈ g.near S u := by
  simp only [Net.near,Net.children,mem_union,mem_inter,mem_filter] at h ⊢
  tauto

theorem near_mono {W : Finset V} (he : S ⊆ W) (h : u ∈ g.near S v) : u ∈ g.near W v := by
  simp only [Net.near,Net.children,mem_union,mem_inter,mem_filter] at h ⊢
  exact h.imp (fun e => ⟨e.1,he e.2⟩) fun e => ⟨he e.1,e.2⟩

theorem near_restrict (h : u ∈ g.near S v) {W : Finset V} (hu : u ∈ W) :
    u ∈ g.near W v := by
  simp only [Net.near,Net.children,mem_union,mem_inter,mem_filter] at h ⊢
  tauto

theorem parent_near (i : Bool) (hv : g.parent v i ∈ S) :
    g.parent v i ∈ g.near S v :=
  mem_union.mpr (Or.inl (mem_inter.mpr ⟨parent_mem _ _ _,hv⟩))

theorem Net.Ordered.solve [Nonempty A] (h : g.Ordered vs) (f : V → A → A) :
    ∃ y : V → A, ∀ v ∈ vs, y v = f v (y (g.parent v false)) := by
  induction vs with
  | nil => exact ⟨fun _ => Classical.arbitrary _,by simp⟩
  | cons u l ih =>
    rw [Net.Ordered] at h
    obtain ⟨y,hy⟩ := ih h.2.2.2
    refine ⟨Function.update y u (f u (y (g.parent u false))),?_⟩
    intro v hv
    have hp : g.parent v false ≠ u := by
      rcases List.mem_cons.mp hv with rfl | he
      · rcases h.2.2.1 false with ha|ha
        · exact fun e => h.2.1 (e ▸ ha)
        · exact fun e => h.1 (e.symm.trans ha)
      · rcases h.2.2.2.incoming he false with ha|ha
        · exact fun e => h.2.1 (e ▸ ha)
        · exact fun e => h.1 (e.symm.trans ha)
    rw [Function.update_of_ne hp]
    rcases List.mem_cons.mp hv with rfl|he
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne (show v ≠ u from fun e => h.2.1 (e ▸ he)),hy _ he]

theorem Split.propagate [Nonempty A] (H : Split P g vs k) (f : B → A → A) :
    ∃ y : V → A, (∀ v ∈ vs, y v = y (P.entry (P.tag v))) ∧
      ∀ b, y (P.entry b) = f b (y (P.before g b)) := by
  let F := fun u x => if u = P.entry (P.tag u) then f (P.tag u) x else x
  obtain ⟨y,hy⟩ := H.ordered.solve F
  refine ⟨y,?_,?_⟩
  · refine H.ordered.induce (fun v => y v = y (P.entry (P.tag v))) ?_
    intro v hv ih
    by_cases he : v = P.entry (P.tag v)
    · exact congrArg y he
    obtain ⟨h₁,h₂⟩ := mem_body.mp (H.inside _ hv he false)
    rw [hy _ hv]
    simp only [F,ite_eq_right he]
    rw [ih false h₁,h₂]
  · intro b
    rw [hy _ (H.port b).1]
    simp [F,(H.port b).2,Partition.before]

theorem Split.reachable (H : Split P g vs k) :
    ∀ v ∈ vs, ∃ n, Route g (body P vs (P.tag v)) (P.entry (P.tag v)) v n := by
  refine H.ordered.induce
    (fun v => ∃ n, Route g (body P vs (P.tag v)) (P.entry (P.tag v)) v n) ?_
  intro v hv ih
  by_cases he : v = P.entry (P.tag v)
  · refine ⟨0,?_⟩
    exact Eq.rec (motive:=fun u _ =>
      Route g (body P vs (P.tag v)) (P.entry (P.tag v)) u 0) Route.source he.symm
  have hp := H.inside _ hv he false
  obtain ⟨n,hn⟩ := ih false (mem_body.mp hp).1
  rw [(mem_body.mp hp).2] at hn
  exact ⟨n+1, Route.move (mem_body.mpr ⟨hv,rfl⟩) (parent_near false hp) hn⟩

theorem Split.shortest (H : Split P g vs k) (hv : v ∈ body P vs b) :
    Route g (body P vs b) (P.entry b) v (localHeight P g vs v) := by
  obtain ⟨h₁,h₂⟩ := mem_body.mp hv
  unfold localHeight
  rw [←h₂]
  exact Nat.sInf_mem (s:={n | Route g (body P vs (P.tag v)) (P.entry (P.tag v)) v n})
    (H.reachable v h₁)

theorem route_le (hv : v ∈ body P vs b) {n : ℕ}
    (h : Route g (body P vs b) (P.entry b) v n) : localHeight P g vs v ≤ n := by
  unfold localHeight
  rw [(mem_body.mp hv).2]
  exact Nat.sInf_le h

theorem Split.portal_zero (H : Split P g vs k) (b : B) :
    localHeight P g vs (P.entry b) = 0 :=
  Nat.eq_zero_of_le_zero (route_le (g:=g) (H.root b) Route.source)

theorem Split.local_edge (H : Split P g vs k) (hv : v ∈ body P vs b)
    (he : u ∈ g.near (body P vs b) v) :
    localHeight P g vs v ≤ localHeight P g vs u + 1 :=
  route_le hv (Route.move hv he (H.shortest (near_mem he)))

theorem Split.local_prev (H : Split P g vs k) (hv : v ∈ body P vs b)
    (he : v ≠ P.entry b) :
    ∃ u ∈ g.near (body P vs b) v, localHeight P g vs u + 1 = localHeight P g vs v := by
  have hu := H.shortest hv
  generalize hh : localHeight P g vs v = n at hu
  cases hu with
  | source => contradiction
  | @move u _ m _ e h =>
    refine ⟨u,e,?_⟩
    have h₁ := route_le (near_mem e) h
    have h₂ := H.local_edge hv e
    omega

theorem Split.survey (H : Split P g vs k) : Nonempty (Survey P g vs) := by
  let F := fun b a => if P.before g b = g.sink then (0 : ℕ)
    else a + localHeight P g vs (P.before g b) + 1
  obtain ⟨y,hy,he⟩ := H.propagate F
  let d := fun v => y v + localHeight P g vs v
  have top (b) : d (P.entry b) = if P.before g b = g.sink then 0 else d (P.before g b)+1 := by
    simp [d,H.portal_zero,he b,F]
  have high (u) (hu : u ∈ vs) : d (P.entry (P.tag u)) ≤ d u := by
    simp only [d,H.portal_zero,add_zero]
    rw [hy u hu]
    omega
  have descend (u) (hu : u ∈ vs) (hn : u ≠ P.entry (P.tag u)) :
      ∃ z ∈ g.near (body P vs (P.tag u)) u, d z + 1 = d u := by
    obtain ⟨z,hz,e⟩ := H.local_prev (mem_body.mpr ⟨hu,rfl⟩) hn
    obtain ⟨hz₁,hz₂⟩ := mem_body.mp (near_mem hz)
    refine ⟨z,hz,?_⟩
    simp only [d]
    rw [hy _ hz₁,hz₂,hy u hu]
    omega
  have prior (u) : ∃ z, (u ∈ vs → d u ≠ 0 → z ∈ g.near vs.toFinset u ∧ d z + 1 = d u) ∧
      (u ∈ vs → u ≠ P.entry (P.tag u) → z ∈ body P vs (P.tag u)) := by
    by_cases hu : u ∈ vs
    · by_cases hn : u = P.entry (P.tag u)
      · refine ⟨g.parent u false,?_,fun _ h => (h hn).elim⟩
        intro _ h
        have htop := top (P.tag u)
        unfold Partition.before at htop
        rw [←hn] at htop
        split at htop
        · contradiction
        · rename_i hp
          exact ⟨parent_near false (List.mem_toFinset.mpr (pinned_parent H.ordered hu hp)),htop.symm⟩
      · obtain ⟨z,hz,e⟩ := descend _ hu hn
        exact ⟨z,fun _ _ => ⟨near_mono (filter_subset _ _) hz,e⟩,fun _ _ => near_mem hz⟩
    · exact ⟨u,by simp [hu]⟩
  choose prev h₁ h₂ using prior
  refine ⟨⟨d,prev,top,high,?_,?_,h₁,h₂⟩⟩
  · intro v hv hd
    by_contra hn
    obtain ⟨z,hz,e⟩ := descend _ hv hn
    obtain ⟨hz₁,hz₂⟩ := mem_body.mp (near_mem hz)
    have hh := high z hz₁
    rw [hz₂] at hh
    omega
  · intro v hv i hi
    by_cases hn : v = P.entry (P.tag v)
    · have htop := top (P.tag v)
      unfold Partition.before at htop
      rw [←hn] at htop
      have hs : ¬g.retic v := fun e => H.single (P.tag v) (by rw [←hn];exact e)
      rw [←parent_eq hs i,ite_eq_right hi] at htop
      omega
    · have hp := H.inside _ hv hn i
      have near := parent_near i hp
      have h₀ := H.local_edge (v:=v) (mem_body.mpr ⟨hv,rfl⟩) near
      have h₁' := H.local_edge hp (near_symm (mem_body.mpr ⟨hv,rfl⟩) near)
      simp only [d]
      rw [hy v hv,hy _ (mem_body.mp hp).1,(mem_body.mp hp).2]
      omega

end
end BlockParsimony
