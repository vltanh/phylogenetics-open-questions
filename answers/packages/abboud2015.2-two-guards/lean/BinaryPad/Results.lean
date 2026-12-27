module
public import BinaryPad.Size
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

theorem global_test (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i) (hk : 3 ≤ k)
    (l : List ℕ) (hl : 0 < l.length) (X : Fin k → List Vector) (N : ℕ)
    (size : ∀ i, (X i).length = N) :
    (beats (strings f l X N) (threshold f l N) ↔ feasible l X) ∧
    (∀ i, (strings f l X N i).length ≤ factor f i * N * maxSize k l) ∧
    (∀ i, Letter.filler ∉ strings f l X N i) := by
  have n (i : Fin k) : (choiceLists l X i).length = N := by simp [choiceLists,size]
  have p (i : Fin k) (w : Word) (h : w ∈ choiceLists l X i) :
      Clean w ∧ w.length ≤ maxSize k l := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact payload_bound _ _ _
  have c (i : Fin k) (w : Word) (h : w ∈ choiceLists l X i) :
      (floorWord k l).Sublist w := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact floor_sub _ _ _
  refine ⟨?_,linear_length f _ _ _ n (fun i w h => (p i w h).2),
    filler_free f _ _ _ _ (fun i w h => (p i w h).1)⟩
  exact (selection f t ok _ _ _ _ _ _ (by omega) le_rfl le_rfl n p (floorWord k l)
    (by simp [floorWord]) c).trans (list_test k (by omega) l hl X)

theorem equal_test {α : Type} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (hk : 3 ≤ k) (l : List ℕ) (hl : 0 < l.length) (choices : Fin k → List α)
    (sat : Fin k → α → ℕ → Prop) (N : ℕ) (size : ∀ i, (choices i).length = N) :
    let v := fun i => (choices i).map (sat i)
    let r := strings f l v N
    ∃ j, (∀ i, (equalize r (r j).length i).length = (r j).length) ∧
      (r j).length ≤ factor f j * N * maxSize k l ∧
      (beats (equalize r (r j).length) (threshold f l N) ↔ grouped l choices sat) := by
  intro v r
  obtain ⟨j,_,z⟩ := exists_max_image univ (fun i => (r i).length) ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨u,p,d⟩ := global_test f t ok hk l hl v N (fun i => by simp [v,size])
  obtain ⟨a,b⟩ := equalize_ok r j (fun i => z i (mem_univ _)) (d j) (threshold f l N)
  refine ⟨j,a,p j,b.trans (u.trans ?_)⟩
  constructor
  · rintro ⟨x,m,c⟩
    choose pick h using fun i => List.mem_map.mp (m i)
    refine ⟨pick,fun i => (h i).1,?_⟩
    intro j u
    obtain ⟨i,g⟩ := c j u
    exact ⟨i,by rw [(h i).2];exact g⟩
  rintro ⟨pick,h,c⟩
  exact ⟨fun i => sat i (pick i),fun i => List.mem_map.mpr ⟨_,h i,rfl⟩,c⟩

end BinaryPad
