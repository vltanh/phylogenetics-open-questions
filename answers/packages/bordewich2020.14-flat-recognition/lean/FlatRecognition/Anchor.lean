module
public import FlatRecognition.Orders
@[expose] public noncomputable section
namespace FlatRecognition
open List
variable {α ι : Type} {M : Matrix ι α} {r p q : List ι} {w : List α}
  {s : ι → Bool} {u v : ι → Bool}

theorem simultaneous_flip (w : List α) (u v : α → Bool) :
    pairOK w (fun x => !(u x)) (fun x => !(v x)) ↔ pairOK w u v := by
  simp [pairOK]

theorem cut (h : r.Pairwise fun i j => s j = true → s i = true) :
    ∃ p q, r = p ++ q ∧ (∀ i ∈ p, s i = true) ∧ (∀ i ∈ q, s i = false) := by
  induction r with
  | nil => exact ⟨[],[],by simp⟩
  | cons a r ih =>
    rcases pairwise_cons.mp h with ⟨g,t⟩
    cases ha : s a
    · refine ⟨[],a::r,rfl,by simp,?_⟩
      intro i hi
      rcases mem_cons.mp hi with rfl|hi
      · exact ha
      simpa [ha] using g i hi
    obtain ⟨p,q,e,hp,hq⟩ := ih t
    exact ⟨a::p,q,by simp [e],by simpa [ha] using hp,hq⟩

def togg (s u : ι → Bool) := fun i => xor (u i) (s i)

theorem rolling (hp : ∀ i ∈ p, s i = true) (hq : ∀ i ∈ q, s i = false)
    (h : Front (p++q) u v) :
    pairOK (q++p) (togg s u) (togg s v) := by
  rcases pairwise_append.mp h with ⟨a,b,c⟩
  have l (i) (e : i ∈ p) (f g : ι → Bool) :
      Diff (togg s f) (togg s g) i ↔ Diff g f i := by
    simp [togg,Diff,hp i e,and_comm]
  have r (i) (e : i ∈ q) (f g : ι → Bool) :
      Diff (togg s f) (togg s g) i ↔ Diff f g i := by simp [togg,Diff,hq i e]
  by_cases t : ∃ i ∈ p, Diff v u i
  · obtain ⟨i,hi,di⟩ := t
    have none (j) (hj : j ∈ q) : ¬ Diff u v j := c i hi j hj di
    apply ok_sym
    apply front_ok
    apply pairwise_append.mpr
    refine ⟨b.imp_of_mem ?_,a.imp_of_mem ?_,?_⟩
    · intro j k hj hk _
      rw [r j hj]
      exact fun d => (none j hj d).elim
    · intro j k hj hk g
      rwa [l j hj,l k hk]
    intro j hj k hk
    rw [r j hj]
    exact fun d => (none j hj d).elim
  push Not at t
  apply front_ok
  apply pairwise_append.mpr
  refine ⟨b.imp_of_mem ?_,a.imp_of_mem ?_,?_⟩
  · intro i j hi hj g
    rwa [r i hi,r j hj]
  · intro i j hi hj _
    rw [l j hj]
    exact fun _ => t j hj
  intro i hi j hj
  rw [l j hj]
  exact fun _ => t j hj

theorem clear_prefix [Fintype α] [Fintype ι] (hr : isOrder r)
    (h : freeAt (transpose (orient M s)) r)
    (g : r.Pairwise fun i j => s j = true → s i = true) : unsignedFree M := by
  obtain ⟨p,q,rfl,hp,hq⟩ := cut g
  apply (dual_free M).mpr
  refine ⟨q++p,perOrder hr perm_append_comm,?_⟩
  intro x y
  have eq (x) : togg s (transpose (orient M s) x) = transpose M x := by
    ext i
    simp [togg,orient,transpose]
  rw [← eq x,← eq y]
  rcases split_front (h x y) with a|a
  · exact rolling hp hq a
  exact ok_sym (rolling hp hq a)

theorem anchor_order [Fintype α] [Fintype ι] (M : Matrix ι α) (s : ι → Bool)
    (a : α) (l : List α) (hw : isOrder (a::l)) (h : freeAt (orient M s) (a::l)) :
    unsignedFree (atTaxon M a) := by
  obtain ⟨r,hr,g,f⟩ := line_order _ _ h
  let c := fun i => orient M s i a
  have eq : orient (atTaxon M a) c = orient M s := by
    ext i x
    simp [atTaxon,orient,c]
  apply clear_prefix (s:=c) hr
  · rw [eq]
    exact read_line hw (trans_line g)
  exact pairwise_iff_forall_sublist.mpr fun t => f a l rfl _ _ t

theorem normalize [Fintype ι] [Fintype α] [Nonempty α] (M : Matrix ι α) :
    (∃ s, unsignedFree (orient M s)) ↔ ∃ a, SlashFree (atTaxon M a) := by
  constructor
  · rintro ⟨s,_|⟨a,l⟩,hw,h⟩
    · obtain ⟨a⟩ := ‹Nonempty α›
      exact False.elim (not_mem_nil (hw.2 a))
    exact ⟨a,(slash_characterization _).mp (anchor_order M s a l hw h)⟩
  rintro ⟨a,h⟩
  exact ⟨fun i => M i a,(slash_characterization _).mpr h⟩

theorem extension_free [Fintype ι] [Fintype α] :
    unsignedFree (oppositeTaxa M) ↔ unsignedFree M := by
  rw [dual_free,dual_free M]
  constructor
  · rintro ⟨r,hr,g⟩
    exact ⟨r,hr,fun x y => g (.inr x) (.inr y)⟩
  rintro ⟨r,hr,g⟩
  refine ⟨r,hr,?_⟩
  intro x y
  cases x with
  | inl b => simp [transpose,oppositeTaxa,pairOK]
  | inr x =>
    cases y with
    | inl b => apply ok_sym; simp [transpose,oppositeTaxa,pairOK]
    | inr y => exact g x y

theorem remove_signs [Fintype ι] [Fintype α]
    (h : unsignedFree (orient (oppositeTaxa M) s)) : unsignedFree M := by
  obtain ⟨r,hr,g⟩ := (dual_free _).mp h
  have t := g (.inl false) (.inl true)
  change pairOK r (fun i => xor false (s i)) (fun i => xor true (s i)) at t
  simp only [Bool.false_xor,Bool.true_xor] at t
  apply extension_free.mp
  rcases split_front t with k|k
  · apply clear_prefix hr g
    apply k.imp
    intro i j f
    simp [Diff] at f
    cases a : s i <;> cases b : s j <;> simp_all
  have eq : ∀ x, transpose (orient (oppositeTaxa M) (fun i => !s i)) x =
      (fun i => !(transpose (orient (oppositeTaxa M) s) x i)) := by
    intro x
    ext i
    simp [transpose,orient]
  apply clear_prefix (s:=fun i => !s i) hr
  · intro x y
    rw [eq,eq,simultaneous_flip]
    exact g x y
  apply k.imp
  intro i j f
  simp [Diff] at f
  cases a : s i <;> cases b : s j <;> simp_all

end FlatRecognition
