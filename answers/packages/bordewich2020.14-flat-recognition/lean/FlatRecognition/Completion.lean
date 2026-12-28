module
public import FlatRecognition.Defs
@[expose] public noncomputable section
namespace FlatRecognition
open Finset
variable {ι α : Type} [Fintype α] [Fintype ι] [DecidableEq α]
    {M : Matrix ι α} {T U V : Finset (Finset α)} {S : Finset (Circuit α)}

theorem invol (a : Finset α) : univ \ (univ \ a) = a := by ext; simp

theorem closed_initial (M : Matrix ι α) : complementClosed (fullSigns M) := by
  unfold fullSigns
  dsimp only
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · simp
  rcases mem_insert.mp ha with rfl|ha
  · simp
  refine mem_insert_of_mem (mem_insert_of_mem ?_)
  rcases mem_union.mp ha with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨b,e,rfl⟩ := mem_image.mp h
  rw [invol]
  exact mem_union_left _ e

theorem signs_cover (M : Matrix ι α) (h : completeFamily T) :
    fullSigns M ⊆ T ↔ ∀ i, univ.filter (fun x => M i x = true) ∈ T := by
  unfold fullSigns
  dsimp only
  constructor
  · intro k i
    exact k (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_univ i)))))
  intro k a ha
  rcases mem_insert.mp ha with rfl|ha
  · exact h.2.2
  rcases mem_insert.mp ha with rfl|ha
  · simpa using h.2.1 _ h.2.2
  rcases mem_union.mp ha with e|e
  · obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact k i
  obtain ⟨b,hb,rfl⟩ := mem_image.mp e
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact h.2.1 _ (k i)

omit [Fintype α] [Fintype ι] in
theorem circuit_test (M : Matrix ι α) (S : Finset (Circuit α)) :
    circuitWitness M S ↔ uniformCircuits S ∧ ∀ i, orthogonal S (M i) := by
  constructor
  · rintro ⟨g,e⟩
    refine ⟨⟨?_,e⟩,fun i c h => (g c h).2.2.2.2.2.2 i⟩
    intro c h
    obtain ⟨a,b,_,d,f,k,_⟩ := g c h
    exact ⟨a,b,d,f,k⟩
  rintro ⟨⟨g,e⟩,f⟩
  refine ⟨?_,e⟩
  intro c h
  obtain ⟨a,b,d,p,q⟩ := g c h
  exact ⟨a,b,rfl,d,p,q,fun i => f i c h⟩

theorem radon_characterization (M : Matrix ι α) (h : proper M)
    (large : 4 ≤ Fintype.card α) (flatLaw : completionLaw ι α) (rankLaw : circuitLaw α) :
    Flat M ↔ ∃ S, circuitWitness M S := by
  rw [flatLaw M h large]
  constructor
  · rintro ⟨T,a,b⟩
    obtain ⟨S,c,e⟩ := rankLaw.1 _ a
    exact ⟨S,(circuit_test M S).mpr ⟨c,fun i => (e _).mp ((signs_cover M a).mp b i)⟩⟩
  rintro ⟨S,k⟩
  obtain ⟨c,d⟩ := (circuit_test M S).mp k
  obtain ⟨T,a,b⟩ := rankLaw.2 _ c
  exact ⟨T,a,(signs_cover M a).mpr (fun i => (b _).mpr (d i))⟩

theorem growing {d : ℕ} (g : addTopes d U V) (c : complementClosed U) :
    U ⊆ V ∧ complementClosed V := by
  induction g with
  | nil => exact ⟨Subset.rfl,c⟩
  | @step k s t g a ha x b near fresh ih =>
    have ⟨h,tclosed⟩ := ih c
    refine ⟨fun _ m => mem_insert_of_mem (mem_insert_of_mem (h m)),?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · simp
    rcases mem_insert.mp hz with rfl|hz
    · simp
    exact mem_insert_of_mem (mem_insert_of_mem (tclosed z hz))

theorem extend_path [Nonempty α] (c : complementClosed T) (conn : wallConnected T)
    (seed : ∅ ∈ U) (sub : U ⊆ T) (cl : complementClosed U) :
    ∃ d, T.card = U.card + 2*d ∧ addTopes d U T := by
  suffices ∀ n, T.card - U.card ≤ n → ∃ d, T.card = U.card + 2*d ∧ addTopes d U T from
    this _ le_rfl
  intro n
  induction n generalizing U with
  | zero =>
    intro b
    have e : U = T := eq_of_subset_of_card_le sub (by omega)
    subst U
    exact ⟨0,by simp,.nil _⟩
  | succ n ih =>
    intro bound
    by_cases eq : U = T
    · subst U
      exact ⟨0,by simp,.nil _⟩
    obtain ⟨a,ha,x,b,hb,fresh,e⟩ := conn U (ssubset_of_subset_of_ne sub eq) ⟨∅,seed⟩
    let V := insert b (insert (univ \ b) U)
    have step : addTopes 1 U V := .step (.nil _) a ha x b e fresh
    have hs : V ⊆ T := insert_subset hb (insert_subset (c b hb) sub)
    have ne : b ≠ univ \ b := by
      intro E
      obtain ⟨i⟩ := ‹Nonempty α›
      have a := Finset.ext_iff.mp E i
      simp at a
    have notin : univ \ b ∉ U := fun g => fresh (by simpa [invol] using cl _ g)
    have card : V.card = U.card + 2 := by
      unfold V
      rw [card_insert_of_notMem (by simp [fresh,ne]),card_insert_of_notMem notin]
    obtain ⟨d,le,walk⟩ := ih ((growing step cl).1 seed) hs (growing step cl).2 (by omega)
    refine ⟨d+1,by omega,?_⟩
    clear le
    suffices ∀ t W, addTopes t V W → addTopes (t+1) U W from this _ _ walk
    intro t W G
    generalize eqV : V = v at G
    induction G with
    | nil => cases eqV; exact step
    | step _ y hy i z h f prev => exact .step (prev eqV) y hy i z h f

theorem deficit_characterization (M : Matrix ι α) (h : proper M)
    (large : 4 ≤ Fintype.card α) (flatLaw : completionLaw ι α) (walls : wallLaw α) :
    let topes := fullSigns M
    let d := (Fintype.card α).choose 2 - (topes.card-2)/2
    Flat M ↔ ∃ S, addTopes d topes S ∧ fullTest S := by
  intro topes d
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have seed : (∅ : Finset α) ∈ topes := by simp [topes,fullSigns]
  have cl : complementClosed topes := closed_initial M
  rw [flatLaw M h large]
  constructor
  · rintro ⟨T,g,s⟩
    obtain ⟨n,e,t⟩ := extend_path g.2.1 (walls T g) seed s cl
    have big : 2 ≤ topes.card := by
      have h : ({∅,univ} : Finset (Finset α)) ⊆ topes := by
        exact insert_subset seed (singleton_subset_iff.mpr (by simpa using cl _ seed))
      have k := card_le_card h
      rwa [card_pair (by simp)] at k
    have hcard := g.1.1
    have nd : n = d := by unfold d; omega
    exact ⟨T,nd ▸ t,g.1⟩
  rintro ⟨T,w,g⟩
  have ⟨s,c⟩ := growing w cl
  exact ⟨T,⟨g,c,s seed⟩,s⟩
end FlatRecognition
