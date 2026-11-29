module
public import FirstMatch
@[expose] public section
namespace LevelTwo
open NetworkDistances
variable {X Y V W : Type*}

private theorem take_extreme {d : End} {A B : Set ℕ} {a k : ℕ}
    (ha : Extreme d A a) (hs : Extreme d (series A B) k) :
    ∃ b, k = a+1+b ∧ Extreme d B b := by
  obtain ⟨i,hi,b,hb,hk⟩ := hs.1
  have entry : a+1+b ∈ series A B := ⟨a,ha.1,b,hb,rfl⟩
  have l := ha.2 i hi
  have u := hs.2 _ entry
  have eq : k = a+1+b := by cases d <;> omega
  refine ⟨b,eq,hb,?_⟩
  intro j hj
  have h := hs.2 (a+1+j) ⟨a,ha.1,j,hj,rfl⟩
  cases d <;> omega

theorem replace_arm_iff {d : End} {A B : Set ℕ} {a r : ℕ} (ha : Extreme d A a) :
    Extreme d (series A B) (a+r) ↔ Extreme d (series {0} B) r := by
  have hzero : Extreme d ({0} : Set ℕ) 0 := by
    refine ⟨rfl,?_⟩
    rintro _ rfl
    cases d <;> exact le_rfl
  constructor
  · intro h
    obtain ⟨b,hb,ext⟩ := take_extreme ha h
    convert extreme_series hzero ext using 1; omega
  · intro h
    obtain ⟨b,hb,ext⟩ := take_extreme hzero h
    convert extreme_series ha ext using 1; omega

def surveyEntry (S : Survey X Y) (outer : End → Y → Y → ℕ) (d : End) : X ⊕ Y → X ⊕ Y → ℕ
  | .inl x,.inl y => S.inner d x y
  | .inr z,.inr w => outer d z w
  | .inl x,.inr z | .inr z,.inl x => S.cross d x z

def reducedEntry (S : Survey X Y) (base : X) (P : Gadget X V)
    (outer : End → Y → Y → ℕ) (d : End) : Unit ⊕ Y → Unit ⊕ Y → ℕ
  | .inl _,.inl _ => 0
  | .inr z,.inr w => outer d z w
  | .inl _,.inr z | .inr z,.inl _ => residual S base P d z

def Realizes {T U : Type*} (G : SimpleGraph U) (labels : T → U)
    (D : End → T → T → ℕ) :=
  ∀ d i j, Extreme d (spectrum G (labels i) (labels j)) (D d i j)

/-- For an arbitrary actual exterior graph, expansion of a fitting row
realizes the entire observed matrix iff the socket-only network realizes
the entire reduced matrix. No identifiability assumption is needed. -/
theorem expansion_iff (S : Survey X Y) (base : X) (P : Gadget X V) (matchP : Matches S base P)
    (outer : End → Y → Y → ℕ) (H : SimpleGraph W) (t : W) (tips : Y → W) :
    Realizes (bridge P.graph H P.socket t) (Sum.map P.tip tips) (surveyEntry S outer) ↔
    Realizes (bridge (⊥ : SimpleGraph Unit) H () t) (Sum.map id tips)
      (reducedEntry S base P outer) := by
  let big := bridge P.graph H P.socket t
  let small := bridge (⊥ : SimpleGraph Unit) H () t
  have cross (d : End) (x : X) (y : Y) :
      Extreme d (spectrum big (.inl (P.tip x)) (.inr (tips y))) (S.cross d x y) ↔
      Extreme d (spectrum small (.inl ()) (.inr (tips y))) (residual S base P d y) := by
    rw [show big = _ from rfl,spectrum_bridge,show small = _ from rfl,spectrum_bridge,
      spectrum_self,matchP.2 d x y]
    exact replace_arm_iff (P.arm_spec d x)
  have ex (z w : Y) :
      spectrum big (.inr (tips z)) (.inr (tips w)) =
        spectrum small (.inr (tips z)) (.inr (tips w)) := by
    unfold big small
    rw [spectrum_inside_right,spectrum_inside_right]
  constructor
  · intro real d i j
    cases i with
    | inl u =>
      cases j with
      | inl v => cases u; cases v; exact extreme_self d small (.inl ())
      | inr z => exact (cross d base z).mp (real d (.inl base) (.inr z))
    | inr z =>
      cases j with
      | inl v =>
        rw [spectrum_comm]
        exact (cross d base z).mp (real d (.inl base) (.inr z))
      | inr w =>
        change Extreme d (spectrum small (.inr (tips z)) (.inr (tips w))) (outer d z w)
        rw [← ex z w]
        exact real d (.inr z) (.inr w)
  · intro real d i j
    cases i with
    | inl x =>
      cases j with
      | inl y =>
        change Extreme d (spectrum (bridge _ _ _ _) (.inl _) (.inl _)) (S.inner d x y)
        rw [spectrum_inside_left,matchP.1 d x y]
        exact P.inner_spec d x y
      | inr z => exact (cross d x z).mpr (real d (.inl ()) (.inr z))
    | inr z =>
      cases j with
      | inl x =>
        rw [spectrum_comm]
        exact (cross d x z).mpr (real d (.inl ()) (.inr z))
      | inr w =>
        change Extreme d (spectrum big (.inr (tips z)) (.inr (tips w))) (outer d z w)
        rw [ex z w]
        exact real d (.inr z) (.inr w)

end LevelTwo
