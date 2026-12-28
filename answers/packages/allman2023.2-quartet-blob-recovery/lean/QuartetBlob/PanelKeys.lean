module

public import QuartetBlob.Strips

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob Finset

variable {q i n m cap k : ℕ} {P : Drawing} {b : ℕ → Bool}

variable [NeZero n] {w : Switch} {e : Key n}

lemma tip_control (i : ℕ) (w : Switch) :
    lift w (handle i) = if w (handle i) then 2*i+4 else 2*i+3 := by
  have odd : handle i % 2 = 1 := by unfold handle;omega
  simp only [lift,odd,true_and];split <;> unfold handle <;> omega

lemma gap_project (w : Switch) (a v : ℕ) (h : a = 2*v) : lift w a = v := by
  have := lifting w a;omega

lemma mark_bounds (h : Fit q n) (hi : i < q) :
    nontrivial (privateKey n i) ∧ (privateKey n i).1.val = 2*i+2 ∧
      (privateKey n i).2.val = 2*i+4 := by
  unfold Fit at h
  have a : 2*i+2 < n := by omega
  have c : 2*i+4 < n := by omega
  simp only [nontrivial,privateKey,pos,dite_eq_left a,dite_eq_left c]
  rw [Fin.lt_def]
  change (2*i+2 < 2*i+4 ∧ 1 < 2*i+4-(2*i+2) ∧ 2*i+4-(2*i+2) < n-1) ∧ _
  exact ⟨by omega,trivial,trivial⟩

lemma local_value (h : Fit q n) (hi : i < q) (w : Switch) :
    nontrivial (face n w (blade i true)) ↔ w (handle i) = true := by
  unfold Fit at h
  have g : 2*i+2 ≤ lift w (handle i) := by rw [tip_control];split <;> omega
  have j : lift w (handle i) ≤ n := by rw [tip_control];split <;> omega
  change nontrivial (key (pos n (lift w (4*i+4))) (pos n (lift w (handle i)))) ↔ _
  rw [gap_project w _ (2*i+2) (by omega),region_key _ _ g j,tip_control]
  split <;> first | (constructor <;> intro <;> omega) | grind

lemma local_key (h : Fit q n) (hi : i < q) (u : w (handle i) = true) :
    face n w (blade i true) = privateKey n i := by
  change key (pos n (lift w (4*i+4))) (pos n (lift w (handle i))) = _
  rw [gap_project w _ (2*i+2) (by omega),tip_control,ite_eq_left u]
  have y := (mark_bounds h hi).1.1
  change (pos n (2*i+2)) < pos n (2*i+4) at y
  exact Prod.ext (min_eq_left y.le) (max_eq_right y.le)

lemma center_small (h : Fit q n) (w : Switch) :
    (pos n (lift w 1)).val ≤ 1 := by
  have l := lifting w 1
  unfold Fit at h
  simp only [pos,dite_eq_left (show lift w 1 < n by omega)]
  omega

lemma radial_not_mark (h : Fit q n) (hi : i < q) (w : Switch) (m : ℕ) :
    face n w (1,m) ≠ privateKey n i := by
  intro eq
  have v := congrArg (fun x : Key n => x.1.val) eq
  have u := (mark_bounds h hi).2.1
  have l := center_small h w
  have s : (face n w (1,m)).1 ≤ pos n (lift w 1) := min_le_left ..
  unfold Gap at *
  omega


lemma frame_radial (h : Fit q n) {d : Chord} (m : d ∈ frame q n)
    (r : nontrivial (face n w d)) : d.1 = 1 := by
  have v : Polygon n (panels q n (fun _ => true)) (q+n) := panel_valid h _
  obtain ⟨cap,hc,t⟩ := v
  obtain ⟨_,l,u,_⟩ := (segment_bounds t).2 d (mem_union_left _ m)
  have a := (region_key _ _ (lift_mono w l.le) (lift_upper w hc u)).mp r
  have z : ¬ Border d.1 d.2 := fun f => by have := border_width w f;omega
  simp only [frame,mem_insert,mem_union,mem_singleton] at m
  rcases m with rfl|rfl|m|m
  · have x := lifting w 0
    have y := lifting w (2*n-2)
    change _ ∧ lift w (2*n-2) + 2 ≤ lift w 0 + n at a
    omega
  · exact (z (.inl rfl)).elim
  · exact (scaffold_shape d m).resolve_right z
  unfold pad at m
  split at m
  · contradiction
  rcases (by simpa only [mem_insert,mem_singleton] using m :
    d = (4*q+4,4*q+6) ∨ d = (1,4*q+6)) with rfl|rfl
  · exact (z (.inr ⟨by change (4*q+4)%2 = 0;omega,rfl⟩)).elim
  rfl

lemma key_bit (h : Fit q n) (hi : i < q) (w : Switch) (b : ℕ → Bool) :
    privateKey n i ∈ imageAt n w (panels q n b) ↔ b i = true ∧ w (handle i) = true := by
  rw [mem_imageAt]
  constructor
  · rintro ⟨⟨⟨u,v⟩,g,eq⟩,k⟩
    have neq := radial_not_mark h hi w v
    have p : nontrivial (face n w (u,v)) := eq.symm ▸ k
    rcases mem_union.mp g with f|g
    · have y : u = 1 := frame_radial h f p
      subst u; contradiction
    obtain ⟨j,m,e⟩ := mem_image.mp g
    rw [mem_range] at m
    have f : b j = true := by
      by_contra z
      simp [blade,z] at e
      exact neq (by rw [←e.1] at eq;exact eq)
    rw [f] at e
    rw [←e] at p eq
    have a := (local_value h m w).mp p
    rw [local_key h m a] at eq
    have ij : j = i := by
      have r := (mark_bounds h m).2.1
      rw [eq,(mark_bounds h hi).2.1] at r
      omega
    subst j;exact ⟨f,a⟩
  rintro ⟨v,r⟩
  exact ⟨⟨_,mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩),by
    rw [v];exact local_key h hi r⟩,(mark_bounds h hi).1⟩


lemma hidden_le (h : Fit q n) {c : ℕ → Bool}
    (agree : ∀ i < q, w (handle i) = true → b i = c i) :
    imageAt n w (panels q n b) ⊆ imageAt n w (panels q n c) := by
  intro e he
  rw [mem_imageAt] at he ⊢
  obtain ⟨⟨d,g,rfl⟩,p⟩ := he
  refine ⟨?_,p⟩
  rcases mem_union.mp g with f|g
  · exact ⟨_,mem_union_left _ f,rfl⟩
  obtain ⟨i,m,rfl⟩ := mem_image.mp g
  have l := mem_range.mp m
  by_cases a : w (handle i) = true
  · refine ⟨_,mem_union_right _ (mem_image.mpr ⟨i,m,rfl⟩),?_⟩
    rw [agree i l a]
  have z : ¬ b i = true := by
    intro f
    rw [f] at p
    exact a ((local_value h l w).mp p)
  have y : (1,handle i) ∈ frame q n := by simp [frame,handle_mem l]
  refine ⟨_,mem_union_left _ y,?_⟩
  unfold blade
  rw [ite_eq_right z]
  change key _ (pos n (lift w (handle i))) = key _ (pos n (lift w (4*i+6)))
  rw [tip_control,ite_eq_right a,gap_project w (4*i+6) (2*i+3) (by omega)]

end QuartetBlobProof
