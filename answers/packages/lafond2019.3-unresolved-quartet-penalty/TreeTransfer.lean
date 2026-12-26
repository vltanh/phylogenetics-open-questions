module
public import AnchorCounts
public import CaterpillarReduction
public import Strictification

@[expose] public noncomputable section
namespace QuartetPenalty.TreeTransfer
open Finset AnchorTree
variable {n m : ℕ} {X : Type*} [DecidableEq X]

/-- The ordinary taxa in an anchor construction are the rank variables. -/
structure Names (E : Ends X) (n : ℕ) where
  name : Fin n → X
  injective : Function.Injective name
  ordinary : ∀ i, name i∈E.ordinary
  onto : ∀ x∈E.ordinary, ∃ i, name i=x

def namesPair {E : Ends X} (N : Names E n) (p : Fin n×Fin n) : Finset X := {N.name p.1,N.name p.2}

private theorem encoded_pairs {E : Ends X} (N : Names E n) :
    (pairs n).image (namesPair N)=E.ordinary.powersetCard 2 := by
  ext S
  constructor
  · intro h; obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp h
    have ij : i<j := (mem_filter.mp p).2
    exact mem_powersetCard.mpr ⟨(insert_subset_iff.mpr ⟨N.ordinary i,singleton_subset_iff.mpr (N.ordinary j)⟩),by simp [namesPair,N.injective.ne ij.ne]⟩
  · intro h
    obtain ⟨sub,len⟩ := mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp len
    obtain ⟨i,rfl⟩ := N.onto x (sub (by simp))
    obtain ⟨j,rfl⟩ := N.onto y (sub (by simp))
    rcases lt_or_gt_of_ne (show i≠j from fun e => ne (congrArg N.name e)) with le|le
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩
    · exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,le⟩,by simp [namesPair,pair_comm]⟩

private theorem namesPair_inj {E : Ends X} (N : Names E n) : Set.InjOn (namesPair N) (↑(pairs n):Set _) := by
  rintro ⟨i,j⟩ h ⟨k,l⟩ m eq
  have ij : i<j := (mem_filter.mp h).2
  have kl : k<l := (mem_filter.mp m).2
  have same (u : Fin n) : (u=i ∨ u=j) ↔ (u=k ∨ u=l) := by
    have v := congrArg (fun S : Finset X => N.name u ∈ S) eq
    simpa [namesPair,N.injective.eq_iff] using Iff.of_eq v
  have a := (same i).mp (Or.inl rfl)
  have b := (same j).mp (Or.inr rfl)
  rcases a with rfl|rfl <;> rcases b with h|h <;> first | omega | subst_vars; rfl

def keys (E : Ends X) (n : ℕ) := E.left ×ˢ (E.right ×ˢ pairs n)

def pack {E : Ends X} (N : Names E n) (e : X×X×(Fin n×Fin n)) :=
  four (e.1,e.2.1,namesPair N e.2.2)

/-- Each main four-set is charged once, indexed by an oriented pair of rank variables. -/
theorem key_index {E : Ends X} (N : Names E n) :
    (keys E n).image (pack N) = slice E ∧ Set.InjOn (pack N) (↑(keys E n):Set _) := by
  have range := encoded_pairs N
  constructor
  · ext S
    constructor
    · intro h; obtain ⟨⟨w,z,p⟩,a,rfl⟩ := mem_image.mp h
      obtain ⟨wW,zZ,pG⟩ := (show w∈E.left ∧ z∈E.right ∧ p∈pairs n by simpa [keys] using a)
      exact mem_image.mpr ⟨(w,z,namesPair N p),mem_product.mpr ⟨wW,mem_product.mpr
        ⟨zZ,range ▸ mem_image_of_mem _ pG⟩⟩,rfl⟩
    · intro h; obtain ⟨⟨w,z,Q⟩,a,rfl⟩ := mem_image.mp h
      obtain ⟨wW,zZ,qG⟩ := (show w∈E.left ∧ z∈E.right ∧ Q∈E.ordinary.powersetCard 2 by simpa [domain] using a)
      rw [←range] at qG
      obtain ⟨p,hp,rfl⟩ := mem_image.mp qG
      exact mem_image.mpr ⟨(w,z,p),mem_product.mpr ⟨wW,mem_product.mpr ⟨zZ,hp⟩⟩,rfl⟩
  · rintro ⟨w,z,p⟩ a ⟨u,v,q⟩ b eq
    obtain ⟨wW,zZ,pG⟩ := (show w∈E.left ∧ z∈E.right ∧ p∈pairs n by simpa [keys] using a)
    obtain ⟨uW,vZ,qG⟩ := (show u∈E.left ∧ v∈E.right ∧ q∈pairs n by simpa [keys] using b)
    have named (e) (mem:e∈pairs n) : namesPair N e∈E.ordinary.powersetCard 2 := range ▸ mem_image_of_mem _ mem
    have e := (slice_inj E) (x₁:=(w,z,namesPair N p)) (x₂:=(u,v,namesPair N q))
      (mem_product.mpr ⟨wW,mem_product.mpr ⟨zZ,named _ pG⟩⟩)
      (mem_product.mpr ⟨uW,mem_product.mpr ⟨vZ,named _ qG⟩⟩) eq
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1,e.2.1,namesPair_inj N pG qG e.2.2⟩

def loss (p : ℚ) (source output : Outcome) : ℚ :=
  if source=output then 0 else if output=.star then p else 1

theorem loss_nonnegative {p:ℚ} (hp:0≤p) (a b:Outcome) : 0≤loss p a b := by
  unfold loss; split_ifs <;> first | assumption | norm_num

theorem loss_upper (p:ℚ) (hp:0≤p) (a b:Outcome) : loss p a b ≤ max 1 p := by
  have zero : (0:ℚ)≤max 1 p := hp.trans (le_max_right _ _)
  unfold loss; split_ifs <;> first | assumption | exact le_max_left .. | exact le_max_right ..

private theorem record_eq_loss (p:ℚ) (x y:ℤ) (ne:x≠y) (o:Outcome) :
    loss p (comparison x y) o = record p (decide (x<y)) o := by
  rcases lt_or_gt_of_ne ne with l|g <;> cases o <;> simp_all [loss,comparison,record,not_lt_of_gt]

/- The label order on an auxiliary quartet only chooses a common orientation for
both input and output. On the main class the two anchors supply that orientation. -/
section Costs
variable {Y : Type*} [LinearOrder Y] [Fintype Y]

def rest (E:Ends Y) := ((E.left∪E.right∪E.ordinary).powersetCard 4) \ slice E

def readRest (p:ℚ) (H T:Family Y) (S:Finset Y) : ℚ :=
  if h:S.card=4 then
    let q := S.orderEmbOfFin h
    loss p (outcome H (q 0) (q 1) (q 2) (q 3)) (outcome T (q 0) (q 1) (q 2) (q 3))
  else 0

def votes {E:Ends Y} (N:Names E n) (orders:Fin m→Y→ℤ) (b:Fin m) (i j:Fin n) :=
  decide (orders b (N.name i)<orders b (N.name j))

def mainLoss (p:ℚ) {E:Ends Y} (N:Names E n) (orders:Fin m→Y→ℤ) (T:Family Y) (w z:Y) :=
  ∑e∈pairs n, ∑b:Fin m, loss p
    (outcome (caterpillar E (orders b)) w z (N.name e.1) (N.name e.2))
    (outcome T w z (N.name e.1) (N.name e.2))

def literalScore (p:ℚ) {E:Ends Y} (N:Names E n) (orders:Fin m→Y→ℤ) (T:Family Y) :=
  (∑w∈E.left, ∑z∈E.right, mainLoss p N orders T w z) +
  ∑S∈rest E, ∑b:Fin m, readRest p (caterpillar E (orders b)) T S

omit [Fintype Y] in
theorem main_eq (p:ℚ) {E:Ends Y} (N:Names E n) (orders:Fin m→Y→ℤ)
    (strict:∀b,Function.Injective (orders b ∘ N.name)) (T:Family Y)
    {w z:Y} (hw:w∈E.left) (hz:z∈E.right) :
    mainLoss p N orders T w z = sliceScore p (votes N orders) (pairs n) N.name T w z := by
  unfold mainLoss sliceScore
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro b _
  rw [caterpillar_outcome E _ hw hz (N.ordinary _) (N.ordinary _)]
  exact record_eq_loss _ _ _ ((strict b).ne (show e.1 ≠ e.2 from ((mem_filter.mp he).2).ne)) _

omit [Fintype Y] in
theorem full_lower (p:ℚ) (hp:0≤p) {E:Ends Y} (N:Names E n) (orders:Fin m→Y→ℤ)
    (strict:∀b,Function.Injective (orders b ∘ N.name)) (T:Family Y) :
    (∑w∈E.left,∑z∈E.right,sliceScore p (votes N orders) (pairs n) N.name T w z) ≤ literalScore p N orders T := by
  have onMain : (∑w∈E.left,∑z∈E.right,mainLoss p N orders T w z) =
    ∑w∈E.left,∑z∈E.right,sliceScore p (votes N orders) (pairs n) N.name T w z :=
    sum_congr rfl (fun w hw=>sum_congr rfl (fun z hz=>main_eq p N orders strict T hw hz))
  unfold literalScore
  rw [onMain]
  apply le_add_of_nonneg_right
  apply sum_nonneg; intro S _
  apply sum_nonneg; intro b _
  unfold readRest; split <;> first | exact loss_nonnegative hp .. | exact le_rfl


omit [Fintype Y] in
private theorem selected_large (A S : Finset Y) (q:Fin 4→Y) (cov:S⊆univ.image q) :
    (S∩A).card≤(selected A q).card := by
  apply (card_le_card (t:=(selected A q).image q) ?_).trans (card_image_le ..)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (cov (mem_inter.mp hy).1)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hy).2⟩,rfl⟩

omit [Fintype Y] in
private theorem present (a b c d:Y) : univ.image ![a,b,c,d]=({a,b,c,d}:Finset Y) := by
  ext y
  simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.exists_fin_zero,or_false,mem_insert,mem_singleton,eq_comm]

omit [Fintype Y] in
theorem protected_outcome (E:Ends Y) (τ:Y→ℤ) (S:Finset Y) (w z x y:Y) (cov:S⊆{w,z,x,y})
    (many : 2≤(S∩E.left).card ∨ 2≤(S∩E.right).card) :
    outcome (caterpillar E τ) w z x y=outcome E.base w z x y := by
  have split' (a b c d:Y) (sub:S⊆{a,b,c,d}) : displays (caterpillar E τ) a b c d ↔ displays E.base a b c d := by
    let q := ![a,b,c,d]
    have incl : S⊆univ.image q := by simpa only [q,present] using sub
    have big := many.imp (fun h=>h.trans (selected_large E.left S q incl))
      (fun h=>h.trans (selected_large E.right S q incl))
    exact anchor_unchanged E τ q big
  have f : S⊆{w,x,y,z} := by
    intro a h; have := cov h; simp only [mem_insert,mem_singleton] at *; tauto
  have b : S⊆{w,y,x,z} := by
    intro a h; have := cov h; simp only [mem_insert,mem_singleton] at *; tauto
  have fw := split' w x y z f
  have bw := split' w y x z b
  have th := split' w z x y cov
  unfold outcome
  split_ifs <;> tauto

omit [Fintype Y] in
private theorem rest_zero (E:Ends Y) (p:ℚ) (τ v:Y→ℤ) (S:Finset Y) (len:S.card=4)
    (many : 2≤(S∩E.left).card ∨ 2≤(S∩E.right).card) :
    readRest p (caterpillar E τ) (caterpillar E v) S=0 := by
  let q:= S.orderEmbOfFin len
  have vec : (![q 0,q 1,q 2,q 3] : Fin 4→Y)=q := by funext i; fin_cases i <;> rfl
  have cov : S⊆{q 0,q 1,q 2,q 3} := by
    rw [←present,vec]
    rw [show (univ.image q)=S from image_orderEmbOfFin_univ S len]
  have a := protected_outcome E τ S _ _ _ _ cov many
  have b := protected_outcome E v S _ _ _ _ cov many
  simp only [readRest,len,↓reduceDIte]
  change loss p (outcome (caterpillar E τ) (q 0) (q 1) (q 2) (q 3))
    (outcome (caterpillar E v) (q 0) (q 1) (q 2) (q 3))=0
  simp [a,b,loss]

omit [Fintype Y] in
theorem full_upper (p:ℚ) (hp:0≤p) {E:Ends Y} (N:Names E n) (orders:Fin m→Y→ℤ)
    (strict:∀b,Function.Injective (orders b ∘ N.name)) (v:Y→ℤ) :
    literalScore p N orders (caterpillar E v) ≤
      E.left.card*E.right.card*rankScore p (votes N orders) (pairs n) (v ∘ N.name) +
      m*max 1 p*(E.ordinary.card.choose 4 + (E.left.card+E.right.card)*E.ordinary.card.choose 3 : ℕ) := by
  let C := (m:ℚ)*max 1 p
  have nn : 0≤C := mul_nonneg (by positivity) (hp.trans (le_max_right _ _))
  have main (w) (hw:w∈E.left) (z) (hz:z∈E.right) :
      mainLoss p N orders (caterpillar E v) w z = rankScore p (votes N orders) (pairs n) (v ∘ N.name) :=
    (main_eq p N orders strict _ hw hz).trans
      (slice_realized p _ _ _ E v N.ordinary w z hw hz)
  have mainSum := sum_congr (s₁:=E.left) rfl (fun w hw=>sum_congr (s₁:=E.right) rfl (fun z hz=>main w hw z hz))
  have point (S:Finset Y) (member:S∈rest E) :
      (∑b:Fin m,readRest p (caterpillar E (orders b)) (caterpillar E v) S) ≤
        if S∈residual (E.left∪E.right) E.ordinary then C else 0 := by
    obtain ⟨allQ,notSlice⟩ := mem_sdiff.mp member
    obtain ⟨sub,len⟩ := mem_powersetCard.mp allQ
    by_cases low : S∈residual (E.left∪E.right) E.ordinary
    · simp only [low,↓reduceIte]
      calc
        _ ≤ ∑_b:Fin m,max 1 p := sum_le_sum (fun b _ => by
          simp only [readRest,len,↓reduceDIte]; exact loss_upper p hp ..)
        _ = _ := by simp [C]
    · simp only [low,↓reduceIte]
      have many := quartet_partition E S sub len
      have fixed : 2≤(S∩E.left).card ∨ 2≤(S∩E.right).card := by tauto
      simp only [rest_zero E p _ v S len fixed,sum_const_zero,le_refl]
  have remainder := sum_le_sum point
  rw [←sum_filter] at remainder
  simp only [sum_const,nsmul_eq_mul] at remainder
  have cnt : ((rest E).filter (fun S=>S∈residual (E.left∪E.right) E.ordinary)).card ≤
      E.ordinary.card.choose 4 + (E.left.card+E.right.card)*E.ordinary.card.choose 3 := by
    rw [←anchor_residual E]
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  have big := mul_le_mul_of_nonneg_right (show ((((rest E).filter (fun S=>S∈residual (E.left∪E.right) E.ordinary)).card):ℚ)
      ≤ (E.ordinary.card.choose 4 + (E.left.card+E.right.card)*E.ordinary.card.choose 3 : ℕ) from by exact_mod_cast cnt) nn
  unfold literalScore
  rw [mainSum]
  simp only [sum_const,nsmul_eq_mul]
  change _ ≤ _ + C*_
  nlinarith only [remainder,big]

/-- Upper bound on the auxiliary contribution for a caterpillar witness. -/
def remainderBound (p : ℚ) (m : ℕ) (E : Ends Y) : ℚ :=
  m * max 1 p * (E.ordinary.card.choose 4 +
    (E.left.card + E.right.card) * E.ordinary.card.choose 3 : ℕ)

omit [Fintype Y] in
/-- A separated decision problem for admissible rankings is equivalent to the
literal full quartet threshold over all laminar tree hierarchies. -/
theorem tree_decision (p : ℚ) (hp : 0 ≤ p) {E : Ends Y} (N : Names E n)
    (orders : Fin m → Y → ℤ) (strict : ∀ b, Function.Injective (orders b ∘ N.name))
    (admissible : (Fin n → ℤ) → Prop) (K q : ℚ)
    (grid : ∀ v, admissible v → K < rankScore p (votes N orders) (pairs n) v →
      K + q ≤ rankScore p (votes N orders) (pairs n) v)
    (small : remainderBound p m E < E.left.card * E.right.card * q)
    (project : ∀ T, Laminar T → ∀ w ∈ E.left, ∀ z ∈ E.right, ∃ v, admissible v ∧
      rankScore p (votes N orders) (pairs n) v ≤ sliceScore p (votes N orders) (pairs n) N.name T w z) :
    (∃ v, admissible v ∧ rankScore p (votes N orders) (pairs n) v ≤ K) ↔
      ∃ T, Laminar T ∧ literalScore p N orders T ≤
        E.left.card * E.right.card * K + remainderBound p m E := by
  constructor
  · rintro ⟨v, _, h⟩
    let r := Function.extend N.name v (fun _ => 0)
    have extn : r ∘ N.name = v := funext (fun i => N.injective.extend_apply v (fun _ => (0:ℤ)) i)
    refine ⟨caterpillar E r, caterpillar_laminar E r, ?_⟩
    have bound := full_upper p hp N orders strict r
    rw [extn] at bound
    change literalScore p N orders (caterpillar E r) ≤
      (E.left.card:ℚ) * E.right.card * rankScore p (votes N orders) (pairs n) v + remainderBound p m E at bound
    have nn : 0 ≤ (E.left.card:ℚ) * E.right.card := by positivity
    exact bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left h nn) _)
  · rintro ⟨T, lam, cost⟩
    by_contra! no
    have all := all_slices_lower E.left E.right (K+q)
      (sliceScore p (votes N orders) (pairs n) N.name T) (fun w hw z hz => by
        obtain ⟨v, hv, bound⟩ := project T lam w hw z hz
        exact (grid v hv (no v hv)).trans bound)
    have bound := all.trans (full_lower p hp N orders strict T)
    linarith only [bound, cost, small]

/-- Weak rankings project from every admissible tree for penalties at most one. -/
theorem weak_tree_decision (p : ℚ) (hp : 0 ≤ p) (upper : p ≤ 1) {E : Ends Y} (N : Names E n)
    (orders : Fin m → Y → ℤ) (strict : ∀ b, Function.Injective (orders b ∘ N.name))
    (K q : ℚ) (grid : ∀ v, K < rankScore p (votes N orders) (pairs n) v →
      K + q ≤ rankScore p (votes N orders) (pairs n) v)
    (small : remainderBound p m E < E.left.card * E.right.card * q) :
    (∃ v, rankScore p (votes N orders) (pairs n) v ≤ K) ↔
      ∃ T, Laminar T ∧ literalScore p N orders T ≤
        E.left.card * E.right.card * K + remainderBound p m E := by
  simpa only [true_and] using tree_decision p hp N orders strict (fun _ => True) K q
    (fun v _ => grid v) small (fun T lam w _ z _ => by
      obtain ⟨v,h⟩ := slice_lower_weak p upper (votes N orders) (pairs n) N.name T lam w z
      exact ⟨v, trivial, h⟩)

/-- Every tree slice admits a strict ranking of no greater cost at penalties
at least one half. All quantified output trees can remain multifurcating. -/
theorem strict_tree_decision (p : ℚ) (hp : 0 ≤ p) (half : 1 ≤ 2*p) {E : Ends Y} (N : Names E n)
    (orders : Fin m → Y → ℤ) (strict : ∀ b, Function.Injective (orders b ∘ N.name))
    (K q : ℚ) (grid : ∀ v, Function.Injective v → K < rankScore p (votes N orders) (pairs n) v →
      K + q ≤ rankScore p (votes N orders) (pairs n) v)
    (small : remainderBound p m E < E.left.card * E.right.card * q) :
    (∃ v, Function.Injective v ∧ rankScore p (votes N orders) (pairs n) v ≤ K) ↔
      ∃ T, Laminar T ∧ literalScore p N orders T ≤
        E.left.card * E.right.card * K + remainderBound p m E :=
  tree_decision p hp N orders strict Function.Injective K q grid small
    (fun T lam w _ z _ => slice_lower_strict p half (votes N orders) (pairs n)
      (fun _e he => ((mem_filter.mp he).2).ne) N.name T lam w z)

end Costs
end QuartetPenalty.TreeTransfer
