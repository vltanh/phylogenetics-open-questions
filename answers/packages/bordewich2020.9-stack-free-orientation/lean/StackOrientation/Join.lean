module
public import StackOrientation.Wiring
@[expose] public noncomputable section
namespace StackOrientation

variable {C : Type} {N : ℕ} {σ : Equiv.Perm (Occ C)} {pos : Occ C → Bool}
  {idx : Pin C ≃ Fin N} {src : Mark}

theorem realize_tags (l : Hub C N → Mark) : ∃ F R K, l = tag F R K := by
  refine ⟨fun i k => if h : i < N then l (supply ⟨i,h⟩ k) else (0,false),
    fun i k => l (loopNode i k),fun j k => l (terminal j k),?_⟩
  funext a
  rcases a with ⟨i,k⟩|⟨i,k⟩|⟨j,k⟩
  · simp [tag,supply]
  · rfl
  rfl

theorem source_bound [Fintype C] (hn : 0 < N) {W : Cabling C N} {l : Hub C N → Mark}
    (h : intact W src l) : src.1 < (l (start hn)).1 := by
  obtain ⟨x,hx,lo⟩ := Finset.exists_min_image Finset.univ (fun v => (l v).1)
    ⟨start hn,Finset.mem_univ _⟩
  by_contra! bad
  have nx : (l x).1 ≤ src.1 := (lo _ (Finset.mem_univ _)).trans bad
  have w (p : Socket C N) : weight (l x) (readSocket src l x p) = 0 := by
    rcases p with _|(_|y)
    · exact ite_eq_right nx.not_gt
    · exact ite_eq_right (by simp [readSocket,tip])
    exact ite_eq_right (lo y (Finset.mem_univ _)).not_gt
  have q := count_gate (h x)
  simp [w] at q
  omega

theorem triangle_tag (F : Feed) (R : Occ C → RingData) (K : C → ClauseData) (i : Fin N) :
    (∀ a, let u := supply (C:=C) i a
          let w := fun k => readSocket src (tag F R K) u (cable σ pos idx u k)
          gate (F i.val a) (w 0) (w 1) (w 2)) ↔
    triangle (previous src F i.val) (F i.val 0) (F i.val 1) (F i.val 2)
      (R (idx.symm i).1 (if (idx.symm i).2 then 1 else 0))
      (if i.val+1 < N then F (i.val+1) 0 else tip (F i.val 2)) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  by_cases z : i.val = 0 <;> by_cases b : i.val+1 < N <;> (try simp only [z,Nat.zero_add] at b) <;>
    simp [triangle,supply,cable,plug,readSocket,tag,loopNode,previous,z,b]

theorem ring_tag (F : Feed) (R : Occ C → RingData) (K : C → ClauseData) (i : Occ C) :
    (∀ a, let u := loopNode (N:=N) i a
          let w := fun k => readSocket src (tag F R K) u (cable σ pos idx u k)
          gate (R i a) (w 0) (w 1) (w 2)) ↔
    segment (R i) (R (σ.symm i) 3) (R (σ i) 0)
      (F (idx (i,false)).val 1) (F (idx (i,true)).val 1)
      (K i.1 i.2.castSucc.castSucc) (pos i) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  cases b : pos i <;> simp [segment,cable,plug,readSocket,tag,loopNode,terminal,supply,b]

theorem terminal_tag (F : Feed) (R : Occ C → RingData) (K : C → ClauseData) (j : C) :
    (∀ a, let u := terminal (N:=N) j a
          let w := fun k => readSocket src (tag F R K) u (cable σ pos idx u k)
          gate (K j a) (w 0) (w 1) (w 2)) ↔
    connect (K j) (output (R (j,0)) (pos (j,0))) (output (R (j,1)) (pos (j,1)))
      (output (R (j,2)) (pos (j,2))) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  cases a : pos (j,0) <;> cases b : pos (j,1) <;> cases c : pos (j,2) <;>
    simp [connect,ends,cable,plug,readSocket,tag,loopNode,terminal,output,a,b,c]

theorem intact_route [Fintype C] (hn : 0 < N) (F : Feed) (R : Occ C → RingData)
    (K : C → ClauseData) :
    intact (cable σ pos idx) src (tag F R K) ↔ route σ pos N idx src F R K := by
  constructor
  · intro h
    refine ⟨⟨source_bound hn h,fun i => (triangle_tag (σ:=σ) (pos:=pos) F R K i).mp
      (fun a => h (supply i a))⟩,fun i =>
      (ring_tag (src:=src) F R K i).mp (fun a => h (loopNode i a)),fun j =>
      (terminal_tag (σ:=σ) (idx:=idx) (src:=src) F R K j).mp (fun a => h (terminal j a))⟩
  intro h x
  rcases x with ⟨i,k⟩|⟨i,k⟩|⟨j,k⟩
  · exact (triangle_tag (σ:=σ) (pos:=pos) F R K i).mpr (h.1.2 i) k
  · exact (ring_tag (src:=src) F R K i).mpr (h.2.1 i) k
  exact (terminal_tag (σ:=σ) (idx:=idx) (src:=src) F R K j).mpr (h.2.2 j) k

theorem bridge_iff [Fintype C] (hn : 0 < N) (σ : Equiv.Perm (Occ C))
    (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    sat σ pos ↔ rootedAt (cable σ pos idx) hn none := by
  constructor
  · intro h
    obtain ⟨F,R,K,a⟩ := route_complete h idx
    exact ⟨fun _ => tag F R K,fun _ => (intact_route hn F R K).mpr a⟩
  rintro ⟨L,h⟩
  obtain ⟨F,R,K,q⟩ := realize_tags (L false)
  have a : intact (cable σ pos idx) (0,false) (L false) := h false
  rw [q] at a
  exact route_sound ((intact_route hn F R K).mp a)

theorem arbitrary_iff [Fintype C] (hn : 0 < N) (σ : Equiv.Perm (Occ C))
    (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    sat σ pos ↔ ∃ site, rootedAt (cable σ pos idx) hn site := by
  constructor
  · exact fun a => ⟨none,(bridge_iff hn σ pos idx).mp a⟩
  rintro ⟨_|⟨b,x,k⟩,h⟩
  · exact (bridge_iff hn σ pos idx).mpr h
  obtain ⟨L,h⟩ := h
  obtain ⟨F,R,K,q⟩ := realize_tags (L (!b))
  have a : intact (cable σ pos idx) (L b (start hn)) (L (!b)) := h.2.1
  rw [q] at a
  exact route_sound ((intact_route hn F R K).mp a)

end StackOrientation
