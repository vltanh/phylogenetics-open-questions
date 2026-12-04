module
public import GuideQuartet.GuideMerges

@[expose] public section
namespace GuideQuartet
open Finset
open scoped BigOperators

def pieceForest (m : ℕ) (stages : ℕ → Fin 4) : Finset Tree :=
  (range m).biUnion fun g => (piecesAt (stages g)).image (piece g)

def phaseStage (s : Fin 3) (r g : ℕ) : Fin 4 :=
  if g < r then s.succ else s.castSucc

theorem piece_eq {g u : ℕ} {c d : GroupPiece} :
    piece g c = piece u d ↔ g = u ∧ c = d := by
  constructor
  · intro h
    have he : (g,c) = (u,d) := piece_injective h
    exact Prod.mk.inj he
  · rintro ⟨rfl, rfl⟩
    rfl

theorem mem_pieceForest {m : ℕ} {stages : ℕ → Fin 4} {t : Tree} :
    t ∈ pieceForest m stages ↔ ∃ g < m, ∃ c ∈ piecesAt (stages g), piece g c = t := by
  simp [pieceForest]

theorem piece_mem_pieceForest {m : ℕ} {stages : ℕ → Fin 4} {g : ℕ} {c : GroupPiece} :
    piece g c ∈ pieceForest m stages ↔ g < m ∧ c ∈ piecesAt (stages g) := by
  rw [mem_pieceForest]
  constructor
  · rintro ⟨u, hu, d, hd, he⟩
    obtain ⟨rfl, rfl⟩ := piece_eq.mp he
    exact ⟨hu, hd⟩
  · intro h
    exact ⟨_, h.1, _, h.2, rfl⟩

theorem pieceForest_congr (m : ℕ) {s t : ℕ → Fin 4}
    (h : ∀ g < m, s g = t g) : pieceForest m s = pieceForest m t := by
  ext a
  simp only [mem_pieceForest]
  constructor
  · rintro ⟨g, hg, c, hc, rfl⟩
    exact ⟨g, hg, c, h g hg ▸ hc, rfl⟩
  · rintro ⟨g, hg, c, hc, rfl⟩
    exact ⟨g, hg, c, (h g hg).symm ▸ hc, rfl⟩

private theorem phase_step_forest (m r : ℕ) (hr : r < m) (s : Fin 3) :
    pieceForest m (phaseStage s (r+1)) =
      insert (piece r (mergeResult s))
        (((pieceForest m (phaseStage s r)).erase (piece r (mergeFirst s))).erase
          (piece r (mergeSecond s))) := by
  ext t
  by_cases hx : ∃ g < m, ∃ c, piece g c = t
  · obtain ⟨g, hg, c, rfl⟩ := hx
    simp only [mem_insert, mem_erase, piece_eq, piece_mem_pieceForest, hg, true_and]
    by_cases h : r = g
    · subst g
      simp only [phaseStage, Nat.lt_succ_self, Nat.lt_irrefl, if_true, if_false, true_and]
      rw [piece_transition]
      simp [piece_eq, and_assoc, and_left_comm, and_comm, eq_comm]
    · have h' : g ≠ r := Ne.symm h
      have hg' : (g < r+1) = (g < r) := propext (by omega)
      simp [piece_eq, h, h', phaseStage, hg']
  · constructor
    · intro h
      obtain ⟨g, hg, c, _, he⟩ := mem_pieceForest.mp h
      exact (hx ⟨g, hg, c, he⟩).elim
    · intro h
      rcases mem_insert.mp h with h | h
      · exact (hx ⟨r, hr, mergeResult s, h.symm⟩).elim
      · obtain ⟨g, hg, c, _, he⟩ := mem_pieceForest.mp (mem_erase.mp (mem_erase.mp h).2).2
        exact (hx ⟨g, hg, c, he⟩).elim

private theorem phase_step_minimal (m r : ℕ) (hr : r < m)
    (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwb : w ≤ b) (s : Fin 3)
    (u v : Tree) (hu : u ∈ pieceForest m (phaseStage s r))
    (hv : v ∈ pieceForest m (phaseStage s r)) (hn : u ≠ v) :
    meanDist (groupedMatrix m b w) (piece r (mergeFirst s)) (piece r (mergeSecond s)) ≤
      meanDist (groupedMatrix m b w) u v := by
  rw [mean_piece _ _ hr, phase_mean]
  obtain ⟨g, hg, c, hc, rfl⟩ := mem_pieceForest.mp hu
  obtain ⟨j, hj, d, hd, rfl⟩ := mem_pieceForest.mp hv
  by_cases he : g = j
  · subst j
    rw [mean_piece _ _ hg]
    have hn' : c ≠ d := fun h => hn (by rw [h])
    apply phase_mean_le b w hb hw hwb _ _ _ hn'
    by_cases H : g < r
    · exact Or.inr ⟨by simpa [phaseStage, H] using hc, by simpa [phaseStage, H] using hd⟩
    · exact Or.inl ⟨by simpa [phaseStage, H] using hc, by simpa [phaseStage, H] using hd⟩
  · refine (phase_mean_cap b w hb hw hwb s).trans (mean_lower_bound _ _ _ _ ?_)
    intro x hx y hy
    have hxg := located_piece g c x hx
    have hyj := located_piece j d y hy
    exact groupedMatrix_separation m b w hb hw x y (by omega) (by omega) (by simpa [hxg, hyj])

theorem phase_run (m : ℕ) (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwb : w ≤ b) (s : Fin 3)
    (t : Tree) (ht : Agglomerates (groupedMatrix m b w) (pieceForest m (fun _ => s.succ)) t) :
    Agglomerates (groupedMatrix m b w) (pieceForest m (fun _ => s.castSucc)) t := by
  have backward : ∀ n r : ℕ, r+n=m →
      Agglomerates (groupedMatrix m b w) (pieceForest m (phaseStage s r)) t := by
    intro n
    induction n with
    | zero =>
      intro r he
      have hr : r = m := by omega
      subst r
      rw [pieceForest_congr m (t := fun _ => s.succ)
        (fun g hg => by simp [phaseStage, hg])]
      exact ht
    | succ n ih =>
      intro r he
      have hr : r < m := by omega
      have hfirst : piece r (mergeFirst s) ∈ pieceForest m (phaseStage s r) :=
        piece_mem_pieceForest.mpr ⟨hr, by simpa [phaseStage] using mergeFirst_mem s⟩
      have hsecond : piece r (mergeSecond s) ∈ pieceForest m (phaseStage s r) :=
        piece_mem_pieceForest.mpr ⟨hr, by simpa [phaseStage] using mergeSecond_mem s⟩
      apply Agglomerates.step hfirst hsecond
        (fun h => mergePieces_ne s (piece_eq.mp h).2)
        (fun u hu v hv => phase_step_minimal m r hr b w hb hw hwb s u v hu hv)
      rw [piece_merge, ← phase_step_forest m r hr s]
      exact ih (r+1) (by omega)
  rw [← pieceForest_congr m (s := phaseStage s 0) (fun g _ => by simp [phaseStage])]
  exact backward m 0 (by simp)

theorem initial_pieceForest (m : ℕ) :
    pieceForest m (fun _ => 0) = (range (4*m)).image Tree.leaf := by
  ext t
  rw [mem_pieceForest, mem_image]
  constructor
  · rintro ⟨g, hg, c, hc, rfl⟩
    have hv : c.val < 4 := by
      fin_cases c <;> simp [piecesAt] at hc ⊢
    exact ⟨4*g+c.val, mem_range.mpr (by omega), by simp [piece, hv, groupLeaf]⟩
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    let c : GroupPiece := ⟨i%4, by omega⟩
    have hc : c ∈ piecesAt 0 := by
      have hlt : c.val < 4 := by dsimp [c]; omega
      clear_value c
      fin_cases c <;> simp [piecesAt] at hlt ⊢
    refine ⟨i/4, by omega, c, hc, ?_⟩
    simp only [piece, c, show i%4 < 4 by omega, if_true, groupLeaf, Tree.leaf.injEq]
    omega

theorem completed_pieceForest (m : ℕ) :
    pieceForest m (fun _ => 3) = (range m).image wrongGroup := by
  ext t
  simp [mem_pieceForest, piecesAt, piece]

theorem within_group_runs (m : ℕ) (b w : ℚ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwb : w ≤ b)
    (t : Tree) (ht : Agglomerates (groupedMatrix m b w) ((range m).image wrongGroup) t) :
    Agglomerates (groupedMatrix m b w) ((range (4*m)).image Tree.leaf) t := by
  rw [← initial_pieceForest m]
  apply phase_run m b w hb hw hwb 0
  change Agglomerates _ (pieceForest m (fun _ => (1 : Fin 3).castSucc)) t
  apply phase_run m b w hb hw hwb 1
  change Agglomerates _ (pieceForest m (fun _ => (2 : Fin 3).castSucc)) t
  apply phase_run m b w hb hw hwb 2
  change Agglomerates _ (pieceForest m (fun _ => 3)) t
  rwa [completed_pieceForest]

end GuideQuartet
