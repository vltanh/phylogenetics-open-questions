module
public import TrinetOrder.Layers
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TrinetOrder
open Finset
open scoped Classical

variable {B V : Type*} [LinearOrder B] {F : Formula B V} {x : V → Bool}

theorem gate (x y z : Bool) :
    (nae (!x) z false ∧ nae (!y) z false ∧ nae x y (!z)) ↔ z = (x || y) := by
  cases x <;> cases y <;> cases z <;> simp [nae]

theorem transitive (m : models F x) (p q r : Slot B)
    (a : directed (readLit F x) p q) (b : directed (readLit F x) q r) :
    directed (readLit F x) p r := by
  refine ⟨a.1.trans b.1,?_⟩
  rcases a with ⟨u,t|⟨t,w⟩⟩
  · exact .inl (t.trans_le (b.2.elim le_of_lt (fun e => e.1.le)))
  rcases b with ⟨v,s|⟨s,y⟩⟩
  · exact .inl (t.trans_lt s)
  exfalso
  obtain ⟨d,i⟩ := p
  obtain ⟨e,j⟩ := q
  obtain ⟨f,k⟩ := r
  change d = e at t
  change e = f at s
  change i + 1 = j at w
  change j + 1 = k at y
  subst f e k j
  apply m.2 d
  fin_cases i
  · exact ⟨u,v⟩
  · exact ⟨(u.trans v).symm,u⟩
  · exact ⟨v,(u.trans v).symm⟩

variable [Fintype B]

theorem rises (m : models F x) (p q : Slot B)
    (e : directed (readLit F x) p q) :
    rank (readLit F x) p < rank (readLit F x) q := by
  apply card_lt_card
  constructor
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _, transitive m r p q (mem_filter.mp hr).2 e⟩
  · intro incl
    have a := (mem_filter.mp (incl (mem_filter.mpr ⟨mem_univ p, e⟩))).2.2
    have aux : ∀ i : Fin 3, i + 1 ≠ i := by decide
    exact a.elim (lt_irrefl _) (fun h => aux _ h.2)

theorem encode (m : models F x) : Fits F (pack (readLit F x)) := by
  have rep (v : V) : readLit F x (F.base v) = x v := by
    simp [readLit, (F.positive v).1, (F.positive v).2]
  constructor
  · intro p
    exact Nat.lt_succ_self _
  · exact (rep _).trans m.1
  · intro p
    exact ⟨rfl,congrArg (fun u => xor u (F.neg p)) (rep (F.var p)).symm⟩
  · intro p q e
    refine ⟨le_rfl, fun _ eq => ?_⟩
    have lt := rises m p q ⟨eq,e⟩
    change 2 * rank (readLit F x) p + 1 < 2 * rank (readLit F x) q
    omega

theorem bijection {N : Type*} (F : Formula B V)
    (get : N → Layout B)
    (sound : ∀ n, Fits F (get n))
    (unique : ∀ n k, separated (get n) → separated (get k) →
      view (get n) = view (get k) → n = k)
    (realize : ∀ c, Fits F (pack c) → ∃ n, (get n).side = c) :
    Function.Bijective (fun n : N =>
      (⟨fun v => (get n).side (F.base v), extractModel (sound n)⟩ :
        {x // models F x})) := by
  constructor
  · intro a b e
    have h (v : V) : (get a).side (F.base v) = (get b).side (F.base v) :=
      congrFun (congrArg Subtype.val e) v
    have eq : (get a).side = (get b).side := by
      funext p
      rw [((sound a).link p).2, ((sound b).link p).2, h]
    apply unique a b (distinct (sound a)) (distinct (sound b))
    rw [rigid (sound a),rigid (sound b),eq]
  · rintro ⟨x,m⟩
    obtain ⟨n,hn⟩ := realize _ (encode m)
    refine ⟨n, Subtype.ext (funext fun v => ?_)⟩
    change (get n).side (F.base v) = x v
    simp [hn, readLit, (F.positive v).1, (F.positive v).2]

end TrinetOrder
