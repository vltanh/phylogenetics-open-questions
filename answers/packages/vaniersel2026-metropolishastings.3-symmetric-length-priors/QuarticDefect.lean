module

public import GridDefect

/-! Counting the vertices and inner arcs of an eight-arc involution. -/
@[expose] public section
namespace LengthPriors
open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {G : Type*} [Group G] [Fintype G] [MulAction G V] [MulAction G E]

def movedVertices (g : G) : Finset V := (MulAction.toPerm g).support

def internalMovedArcs (N : ArcChart V E) (g : G) : Finset E :=
  univ.filter (fun e => N.tail e ∈ movedVertices g ∧ N.head e ∈ movedVertices g)

omit [Fintype G] in
@[simp] theorem mem_movedVertices {g : G} {v : V} :
    v ∈ movedVertices g ↔ g • v ≠ v := Equiv.Perm.mem_support

omit [DecidableEq E] [Fintype G] [MulAction G E] in
@[simp] theorem mem_internalMovedArcs {N : ArcChart V E} {g : G} {e : E} :
    e ∈ internalMovedArcs N g ↔ N.tail e ∈ movedVertices g ∧ N.head e ∈ movedVertices g := by
  simp only [internalMovedArcs,mem_filter,mem_univ,true_and]

variable (N : ArcChart V E)
variable (tail : ∀ h : G, ∀ e, N.tail (h • e) = h • N.tail e)
variable (head : ∀ h : G, ∀ e, N.head (h • e) = h • N.head e)
variable (degree : ∀ g : G, ∀ v : V, g • v ≠ v → (incident N v).card = 3)

include tail head in
omit [Fintype G] in
theorem arc_moved_iff_endpoint (g : G) (e : E) :
    e ∈ (arcPerm (E := E) g).support ↔
      N.tail e ∈ movedVertices g ∨ N.head e ∈ movedVertices g := by
  simp only [Equiv.Perm.mem_support,mem_movedVertices]
  change g • e ≠ e ↔ _
  constructor
  · intro he
    by_contra! h
    exact he (N.simple (by simp [tail,head,h]))
  · rintro (mv | mv) eq
    · exact mv ((tail g e).symm.trans (congrArg N.tail eq))
    · exact mv ((head g e).symm.trans (congrArg N.head eq))

omit [DecidableEq E] [Fintype V] [Fintype E] in
private theorem incident_indicator (e : E) (x : V) :
    (if N.tail e = x ∨ N.head e = x then 1 else 0 : ℕ) =
    (if N.tail e = x then 1 else 0) + (if N.head e = x then 1 else 0) := by
  have ne : N.tail e ≠ N.head e := fun h => (Nat.lt_irrefl _) (h ▸ N.increases e)
  by_cases a : N.tail e = x <;> by_cases b : N.head e = x <;> simp_all

include tail head degree in
omit [Fintype G] in
theorem moved_incidence_count (g : G) :
    3 * (movedVertices (V := V) g).card =
      (arcPerm (E := E) g).support.card + (internalMovedArcs N g).card := by
  classical
  let M : Finset V := movedVertices g
  let T : Finset E := univ.filter (fun e => N.tail e ∈ M)
  let H : Finset E := univ.filter (fun e => N.head e ∈ M)
  have union_eq : T ∪ H = (arcPerm (E := E) g).support := by
    ext e
    simp only [T,H,mem_union,mem_filter,mem_univ,true_and,M,arc_moved_iff_endpoint N tail head]
  have inter_eq : T ∩ H = internalMovedArcs N g := by
    ext e
    simp only [T,H,M,mem_inter,mem_filter,mem_univ,true_and,mem_internalMovedArcs]
  have hcard := card_union_add_card_inter T H
  rw [union_eq,inter_eq] at hcard
  rw [hcard,show 3 * (movedVertices (V := V) g).card = ∑ x ∈ M, (incident N x).card by
    calc
      _ = ∑ _x ∈ M, (3 : ℕ) := by simp [M,Nat.mul_comm]
      _ = _ := sum_congr rfl (fun x hx => (degree g x (mem_movedVertices.mp hx)).symm)]
  simp only [incident,card_filter,incident_indicator]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq]
  simp only [T,H,card_filter]

theorem support_even_of_square {α : Type*} [Fintype α] [DecidableEq α] {p : Equiv.Perm α}
    (sq : p^2 = 1) : p.support.card = 2*p.cycleType.card := by
  have sum := p.sum_cycleType
  conv_lhs at sum => rw [Equiv.Perm.cycleType_of_pow_prime_eq_one sq,Multiset.sum_replicate]
  simpa [Nat.mul_comm] using sum.symm

include tail head degree in
omit [Fintype G] in
theorem four_moved_vertices (g : G) (sq : ∀ x : V, g • (g • x) = x)
    (eight : (arcPerm (E := E) g).support.card = 8) :
    (movedVertices (V := V) g).card = 4 ∧ (internalMovedArcs N g).card = 4 := by
  have h := moved_incidence_count N tail head degree g
  rw [eight] at h
  have sub : internalMovedArcs N g ⊆ (arcPerm (E := E) g).support :=
    fun _ he => (arc_moved_iff_endpoint N tail head g _).mpr (.inl (mem_internalMovedArcs.mp he).1)
  have upper := card_le_card sub
  rw [eight] at upper
  have invol : (MulAction.toPerm g : Equiv.Perm V)^2 = 1 := Equiv.ext sq
  have even := support_even_of_square invol
  change (movedVertices (V := V) g).card = _ at even
  omega

/-- A two-point vertex orbit, oriented by the choice of its first representative. -/
def orbitPair (g : G) (a : V) : Finset V := {a,g • a}

omit [Fintype G] in
private theorem pair_subset {g : G} {a : V} (diff : g • a ≠ a) :
    orbitPair g a ⊆ movedVertices g := by
  intro z hz
  rcases (show z = a ∨ z = g • a by simpa [orbitPair] using hz) with rfl | rfl
  · exact mem_movedVertices.mpr diff
  · exact mem_movedVertices.mpr (fun eq => diff ((MulAction.injective g) eq))

omit [Fintype G] in
private theorem two_orbits {g : G} (sq : ∀ z : V, g • (g • z) = z)
    (four : (movedVertices (V := V) g).card = 4) :
    ∃ a b : V, g • a ≠ a ∧ g • b ≠ b ∧ Disjoint (orbitPair g a) (orbitPair g b) ∧
      movedVertices g = orbitPair g a ∪ orbitPair g b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (movedVertices (V := V) g).card by omega)
  have da := mem_movedVertices.mp ha
  have ca : (orbitPair g a).card = 2 := card_pair da.symm
  obtain ⟨b,hb,apart⟩ := exists_mem_notMem_of_card_lt_card (show
    (orbitPair g a).card < (movedVertices (V := V) g).card by omega)
  have db := mem_movedVertices.mp hb
  have cb : (orbitPair g b).card = 2 := card_pair db.symm
  have diff : b ≠ a ∧ b ≠ g • a := by simpa [orbitPair] using apart
  have d₁ : g • b ≠ a := fun e => diff.2 (by rw [← sq b,e])
  have d₂ : g • b ≠ g • a := fun e => diff.1 ((MulAction.injective g) e)
  have dis : Disjoint (orbitPair g a) (orbitPair g b) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [orbitPair,mem_insert,mem_singleton] at hz hz'
    grind
  have cup : (orbitPair g a ∪ orbitPair g b).card = 4 := by simp [card_union_of_disjoint dis,ca,cb]
  exact ⟨a,b,da,db,dis,(eq_of_subset_of_card_le (union_subset (pair_subset da) (pair_subset db))
    (by omega)).symm⟩

omit [DecidableEq E] [Fintype V] [Fintype E] [MulAction G E] in
private theorem rank_pair (g : G) (a x : V) (hx : x ∈ orbitPair g a) :
    invariantRank N g x = invariantRank N g a := by
  rcases (show x = a ∨ x = g • a by simpa [orbitPair] using hx) with rfl | rfl
  · rfl
  · exact invariantRank_smul N g a

include tail head in
omit [DecidableEq E] in
private theorem complete_pairs {g : G} {a b : V} (da : g • a ≠ a) (db : g • b ≠ b)
    (cover : movedVertices g = orbitPair g a ∪ orbitPair g b)
    (order : invariantRank N g a ≤ invariantRank N g b)
    (four : (internalMovedArcs N g).card = 4) :
    invariantRank N g a < invariantRank N g b ∧
    (internalMovedArcs N g).image (fun e => (N.tail e,N.head e)) =
      orbitPair g a ×ˢ orbitPair g b := by
  let A := orbitPair g a
  let B := orbitPair g b
  have orient (e : E) (he : e ∈ internalMovedArcs N g) :
      N.tail e ∈ A ∧ N.head e ∈ B := by
    obtain ⟨ht,hh⟩ := mem_internalMovedArcs.mp he
    rw [cover,mem_union] at ht hh
    have lt := invariantRank_lt N tail head g e
    rcases ht with ltA | ltB <;> rcases hh with rhA | rhB
    · have h₁ := rank_pair N g a _ ltA
      have h₂ := rank_pair N g a _ rhA
      omega
    · exact ⟨ltA,rhB⟩
    · have h₁ := rank_pair N g b _ ltB
      have h₂ := rank_pair N g a _ rhA
      omega
    · have h₁ := rank_pair N g b _ ltB
      have h₂ := rank_pair N g b _ rhB
      omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (internalMovedArcs N g).card by omega)
  obtain ⟨ht,hh⟩ := orient e he
  have lt := invariantRank_lt N tail head g e
  refine ⟨by simpa only [rank_pair N g a _ ht,rank_pair N g b _ hh] using lt,?_⟩
  apply eq_of_subset_of_card_le
  · rintro _ hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr (orient f hf)
  · rw [card_product,card_image_of_injective _ N.simple,four]
    rw [show (orbitPair g a).card = 2 from card_pair da.symm,
      show (orbitPair g b).card = 2 from card_pair db.symm]

include tail head degree in
/-- The moving vertices are two disjoint transpositions. Every ordered pair from
the lower orbit to the upper one is the endpoint pair of an internal arc. -/
theorem eight_arc_complete_bipartite (g : G) (sq : ∀ x : V, g • (g • x) = x)
    (eight : (arcPerm (E := E) g).support.card = 8) :
    ∃ a b : V, g • a ≠ a ∧ g • b ≠ b ∧ Disjoint (orbitPair g a) (orbitPair g b) ∧
      movedVertices g = orbitPair g a ∪ orbitPair g b ∧
      invariantRank N g a < invariantRank N g b ∧
      (internalMovedArcs N g).image (fun e => (N.tail e,N.head e)) =
        orbitPair g a ×ˢ orbitPair g b := by
  obtain ⟨mv,ar⟩ := four_moved_vertices N tail head degree g sq eight
  obtain ⟨a,b,da,db,dis,cover⟩ := two_orbits sq mv
  rcases le_total (invariantRank N g a) (invariantRank N g b) with ab | ba
  · exact ⟨a,b,da,db,dis,cover,complete_pairs N tail head da db cover ab ar⟩
  · have rev : movedVertices g = orbitPair g b ∪ orbitPair g a := by rw [cover,union_comm]
    exact ⟨b,a,db,da,dis.symm,rev,complete_pairs N tail head db da rev ba ar⟩

/-- A directed complete bipartite rectangle on the two transposed pairs. Its endpoints
account for every vertex moved by the action. -/
def QuarticRectangle (g : G) : Prop :=
  ∃ a b : V, g • a ≠ a ∧ g • b ≠ b ∧ Disjoint (orbitPair g a) (orbitPair g b) ∧
    movedVertices g = orbitPair g a ∪ orbitPair g b ∧
    invariantRank N g a < invariantRank N g b ∧
    (internalMovedArcs N g).image (fun e => (N.tail e,N.head e)) = orbitPair g a ×ˢ orbitPair g b

include tail head degree in
theorem quartic_iff_rectangle (g : G) : defect (arcPerm (E := E) g) = 4 ↔ QuarticRectangle N g := by
  constructor
  · intro hd
    have le := support_le_twice_defect (arcPerm (E := E) g)
    have sq := small_support_involutive N tail head degree g (by omega)
    have orbit := support_even_of_square (involutive_arcs N tail head g sq)
    unfold defect at hd
    exact eight_arc_complete_bipartite N tail head degree g sq (by omega)
  · rintro ⟨a,b,da,db,dis,cover,_,image⟩
    have ca : (orbitPair g a).card = 2 := card_pair da.symm
    have cb : (orbitPair g b).card = 2 := card_pair db.symm
    have mv : (movedVertices (V := V) g).card = 4 := by
      rw [cover,card_union_of_disjoint dis,ca,cb]
    have ar := congrArg Finset.card image
    rw [card_product,card_image_of_injective _ N.simple,ca,cb] at ar
    have count := moved_incidence_count N tail head degree g
    have sq := small_support_involutive N tail head degree g (by omega)
    have orbit := support_even_of_square (involutive_arcs N tail head g sq)
    unfold defect
    omega

def HasArc (x y : V) : Prop := ∃ e, N.tail e = x ∧ N.head e = y

/-- Identical in- and out-neighborhoods in the full directed graph. -/
def DirectedTwins (a b : V) : Prop :=
  (∀ z, HasArc N a z ↔ HasArc N b z) ∧ (∀ z, HasArc N z a ↔ HasArc N z b)

include tail head in
omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype G] in
private theorem smul_arc (g : G) {x y : V} (arc : HasArc N x y) :
    HasArc N (g • x) (g • y) := by
  obtain ⟨e,hx,hy⟩ := arc
  exact ⟨g • e,by rw [tail,hx],by rw [head,hy]⟩

include tail head degree in
theorem quartic_directed_twins (g : G) (hd : defect (arcPerm (E := E) g) = 4) :
    ∃ a b : V, g • a ≠ a ∧ g • b ≠ b ∧ Disjoint (orbitPair g a) (orbitPair g b) ∧
      movedVertices g = orbitPair g a ∪ orbitPair g b ∧
      invariantRank N g a < invariantRank N g b ∧
      DirectedTwins N a (g • a) ∧ DirectedTwins N b (g • b) := by
  obtain ⟨a,b,da,db,dis,cover,rank,edges⟩ := (quartic_iff_rectangle N tail head degree g).mp hd
  have le := support_le_twice_defect (arcPerm (E := E) g)
  have sq := small_support_involutive N tail head degree g (by omega)
  have inside {x y : V} (hx : x ∈ movedVertices g) (hy : y ∈ movedVertices g) :
      HasArc N x y ↔ x ∈ orbitPair g a ∧ y ∈ orbitPair g b := by
    constructor
    · rintro ⟨e,tx,ey⟩
      have ein : e ∈ internalMovedArcs N g := mem_internalMovedArcs.mpr ⟨tx ▸ hx,ey ▸ hy⟩
      exact mem_product.mp ((edges ▸ (show (x,y) ∈ (internalMovedArcs N g).image
        (fun f => (N.tail f,N.head f)) from mem_image.mpr ⟨e,ein,Prod.ext tx ey⟩)) :
        (x,y) ∈ orbitPair g a ×ˢ orbitPair g b)
    · intro h
      have hmem : (x,y) ∈ orbitPair g a ×ˢ orbitPair g b := mem_product.mpr h
      rw [← edges] at hmem
      obtain ⟨e,_,he⟩ := mem_image.mp hmem
      exact ⟨e,congrArg Prod.fst he,congrArg Prod.snd he⟩
  have twins {x : V} (dx : g • x ≠ x)
      (left : x ∈ orbitPair g a ↔ g • x ∈ orbitPair g a)
      (right : x ∈ orbitPair g b ↔ g • x ∈ orbitPair g b) : DirectedTwins N x (g • x) := by
    have mx := mem_movedVertices.mpr dx
    have mg := mem_movedVertices.mpr (fun h => dx ((MulAction.injective g) h))
    constructor <;> intro z <;> by_cases mz : z ∈ movedVertices g
    · simp only [inside mx mz,inside mg mz,left]
    · have fz : g • z = z := by simpa using mz
      constructor <;> intro arc
      · simpa only [fz] using smul_arc N tail head g arc
      · simpa only [sq,fz] using smul_arc N tail head g arc
    · simp only [inside mz mx,inside mz mg,right]
    · have fz : g • z = z := by simpa using mz
      constructor <;> intro arc
      · simpa only [fz] using smul_arc N tail head g arc
      · simpa only [sq,fz] using smul_arc N tail head g arc
  have ha : a ∈ orbitPair g a := by simp [orbitPair]
  have hga : g • a ∈ orbitPair g a := by simp [orbitPair]
  have hb : b ∈ orbitPair g b := by simp [orbitPair]
  have hgb : g • b ∈ orbitPair g b := by simp [orbitPair]
  have diff := disjoint_left.mp dis
  refine ⟨a,b,da,db,dis,cover,rank,twins da (by simp [ha,hga]) ?_,
    twins db ?_ (by simp [hb,hgb])⟩
  · simp [diff ha,diff hga]
  · have dis' := disjoint_left.mp dis.symm
    simp [dis' hb,dis' hgb]

end LengthPriors
