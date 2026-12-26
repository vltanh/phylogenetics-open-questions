module
public import FlatRecognition.Swaps
public import FlatRecognition.Anchor
@[expose] public noncomputable section
namespace FlatRecognition
open List
variable {α ι : Type} {M : Matrix ι α} {p q w : List α} {r : List ι}

theorem local_test {R : α → α → Prop} (trans : ∀ {x y z}, R x y → R y z → R x z)
    (h : ∀ l x y t, p = l ++ x :: y :: t → R x y) : p.Pairwise R := by
  induction p with
  | nil => simp
  | cons x t ih =>
    have g := ih (fun l y z u e => h (x::l) y z u (by simp [e]))
    apply pairwise_cons.mpr
    refine ⟨?_,g⟩
    cases t with
    | nil => simp
    | cons y t =>
      have e := h [] x y t rfl
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact e
      exact trans e ((pairwise_cons.mp g).1 z hz)

theorem next_pair {R : α → α → Prop} (trans : ∀ {x y z}, R x y → R y z → R x z)
    (h : ¬p.Pairwise R) : ∃ l x y t, p = l ++ x :: y :: t ∧ ¬ R x y := by
  by_contra! g
  exact h (local_test trans g)

theorem reverse_or_move (hw : isOrder w) (hp : isOrder p) :
    p = w.reverse ∨ ∃ l x y t, p = l ++ x::y::t ∧ [x,y] <+ w := by
  let R := fun x y => [y,x] <+ w
  by_cases h : p.Pairwise R
  · left
    have g : w.reverse.Pairwise R := by
      rw [pairwise_reverse]
      exact pairwise_iff_forall_sublist.mpr (fun t => t)
    have perm := (perm_ext_iff_of_nodup hp.1 hw.1).mpr (fun x => iff_of_true (hp.2 x) (hw.2 x))
    exact Perm.eq_of_pairwise (fun _ _ _ _ a b => (oneWay hw.1 a b).elim) h g
      (perm.trans (reverse_perm w).symm)
  right
  obtain ⟨l,x,y,t,rfl,e⟩ := next_pair (R:=R) (fun a b => advance hw.1 b a) h
  exact ⟨l,x,y,t,rfl,(both (hw.2 x) (hw.2 y) (differ hp.1 (local_pair l t x y))).resolve_right e⟩

def Pending (M : Matrix ι α) (r : List ι) (w p : List α) :=
  ∀ i ∈ r, ∀ x y, [x,y] <+ p → M i x = false → M i y = true → [x,y] <+ w

def Route (M : Matrix ι α) (r : List ι) (w p : List α) :=
  ∃ t : List (List α), successive (p::t) ∧ (p::t).getLast? = some w.reverse ∧
    t.length = cost w p ∧ ∀ i ∈ r, ∃ q ∈ p::t, Before q (M i)

theorem prepend_route (h : adjacent p q) (e : cost w p = cost w q + 1)
    (g : Route M r w q) : Route M r w p := by
  obtain ⟨t,a,b,c,d⟩ := g
  refine ⟨q::t,by rw [successive]; exact ⟨h,a⟩,by rwa [getLast?_cons_cons],by simp [c,e],?_⟩
  intro i hi
  obtain ⟨v,hv,k⟩ := d i hi
  exact ⟨v,mem_cons_of_mem _ hv,k⟩

theorem route_aux (hw : isOrder w) (k : ℕ) (bound : r.length + cost w p ≤ k)
    (hp : isOrder p) (g : Lined M r w) (ready : Pending M r w p) : Route M r w p := by
  induction k using Nat.strong_induction_on generalizing r p with
  | ind k ih =>
    cases r with
    | nil =>
      rcases reverse_or_move hw hp with rfl|⟨l,x,y,t,rfl,hxy⟩
      · exact ⟨[],trivial,rfl,(cost_end hw.1 (Sublist.refl _)).symm,by simp⟩
      have E := cost_step hw.1 l t hxy
      have h : adjacent (l++x::y::t) (l++y::x::t) := ⟨l,t,x,y,differ hw.1 hxy,rfl,rfl⟩
      apply prepend_route h E
      exact ih (cost w (l++y::x::t)) (by omega) (by simp) (move_order hp h) g (by simp [Pending])
    | cons i r =>
      rcases pairwise_cons.mp g with ⟨a,b⟩
      rw [length_cons] at bound
      by_cases e : Before p (M i)
      · have ready' : Pending M r w p := fun j hj => ready j (mem_cons_of_mem i hj)
        obtain ⟨t,h,l,c,f⟩ := ih (r.length + cost w p) (by omega) le_rfl hp b ready'
        refine ⟨t,h,l,c,?_⟩
        intro j hj
        rcases mem_cons.mp hj with rfl|hj
        · exact ⟨p,by simp,e⟩
        exact f j hj
      obtain ⟨l,x,y,t,rfl,d⟩ := next_pair (R:=fun x y => M i x = false → M i y = false) (fun f g => g ∘ f) e
      have hx : M i x = false := by by_contra n; exact d (fun h => (n h).elim)
      have hy : M i y = true := by cases h : M i y; exact (d (fun _ => h)).elim; rfl
      have xy := ready i (by simp) x y (local_pair l t x y) hx hy
      have E := cost_step hw.1 l t xy
      have h : adjacent (l++x::y::t) (l++y::x::t) := ⟨l,t,x,y,differ hw.1 xy,rfl,rfl⟩
      apply prepend_route h E
      apply ih ((i::r).length + cost w (l++y::x::t)) (by rw [length_cons]; omega)
        le_rfl (move_order hp h) g
      intro j hj u v sub hu hv
      rcases only_swap l t y x sub with z|⟨rfl,rfl⟩
      · exact ready j hj u v z hu hv
      rcases mem_cons.mp hj with rfl|hj
      · simp_all
      exact (front_iff.mp (a j hj) xy ⟨hv,hx⟩ ⟨hy,hu⟩).elim

theorem before_orient {u : α → Bool} (h : displays p u) :
    ∃ b, Before p (fun x => xor (u x) b) := by
  obtain ⟨l,r,rfl,b,a,c⟩ := h
  use !b
  apply pairwise_append.mpr
  have left (x) (hx : x ∈ l) : xor (u x) (!b) = true := by simp [a x hx]
  have right (x) (hx : x ∈ r) : xor (u x) (!b) = false := by simp [c x hx]
  refine ⟨pairwise_iff_forall_sublist.mpr ?_,pairwise_iff_forall_sublist.mpr ?_,?_⟩
  · intro x y sub e
    simp [left x (firstOf sub)] at e
  · intro x y sub _
    exact right y (lastOf sub)
  exact fun _ _ y hy _ => right y hy

theorem orient_display {u : α → Bool} {b : Bool}
    (h : Before p (fun x => xor (u x) b)) : displays p u := by
  obtain ⟨l,r,e,a,c⟩ := before_split h
  refine ⟨l,r,e,!b,?_,?_⟩
  · intro x hx
    have := a x hx
    cases b <;> simpa using this
  intro x hx
  have := c x hx
  cases b <;> simpa using this

theorem geometric_bridge [Fintype ι] [Fintype α] (M : Matrix ι α) (_h : proper M) :
    Flat M ↔ ∃ s, unsignedFree (orient M s) := by
  constructor
  · rintro ⟨w,seq,hw,first,last,len,ha,g⟩
    obtain ⟨t,rfl⟩ := head?_eq_some_iff.mp first
    have hc : cost w w = t.length := by
      rw [cost_start (Sublist.refl _),list_size hw]
      simp only [length_cons] at len
      omega
    have sel (i) : ∃ b, ∃ p ∈ w::t, Before p (fun x => xor (M i x) b) := by
      obtain ⟨p,hp,d⟩ := g i
      obtain ⟨b,e⟩ := before_orient d
      exact ⟨b,p,hp,e⟩
    choose s hs using sel
    exact ⟨s,w,hw,fun i j => path_free hw w t hw ha last hc (hs i) (hs j)⟩
  rintro ⟨s,w,hw,h⟩
  obtain ⟨r,hr,g,_⟩ := line_order _ _ h
  have ready : Pending (orient M s) r w w := fun _ _ _ _ e _ _ => e
  obtain ⟨t,a,b,c,d⟩ := route_aux hw _ le_rfl hw g ready
  refine ⟨w,w::t,hw,rfl,b,?_,a,?_⟩
  · rw [length_cons,c,cost_start (Sublist.refl _),list_size hw]
  intro i
  obtain ⟨p,hp,u⟩ := d i (hr.2 i)
  exact ⟨p,hp,orient_display u⟩

theorem polynomial_reduction [Fintype ι] [Fintype α] [Nonempty α]
    (M : Matrix ι α) (h : proper M) : Flat M ↔ ∃ a, SlashFree (atTaxon M a) :=
  (geometric_bridge M h).trans (normalize M)

theorem opposite_characterization [Fintype ι] [Fintype α]
    (M : Matrix ι α) : Flat (oppositeTaxa M) ↔ unsignedFree M := by
  have h : proper (oppositeTaxa M) := fun _ =>
    ⟨⟨Sum.inl true,rfl⟩,⟨Sum.inl false,rfl⟩⟩
  rw [geometric_bridge _ h]
  constructor
  · rintro ⟨_,g⟩
    exact remove_signs g
  intro g
  refine ⟨fun _ => false,?_⟩
  rw [show orient (oppositeTaxa M) (fun _ => false) = oppositeTaxa M by ext i x; simp [orient]]
  exact extension_free.mpr g

end FlatRecognition
