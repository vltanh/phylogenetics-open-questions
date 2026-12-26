module
public import JointArms.Optimum
public section

namespace JointArmsChallenge
open JointArms Finset
open scoped Classical
variable {X I C G H : Type}

theorem splitCherry {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C}
    (P : PathData T a b arm) (v : Valid T c) (d : c a ≠ c b) :
    Alone c a ∨ Alone c b :=
  JointArms.splitCherry P v d

theorem sameCell {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C}
    (P : PathData T a b arm) (v : Valid T c) (d : c a = c b)
    (x y : X) (hx : Away a b x) (hy : Away a b y) (e : c x = c y) :
    arm x = arm y :=
  JointArms.sameCell P v d x y hx hy e

theorem joined {a b : X} {arm : X → G} {c : X → C}
    (eq : c a = c b) (j : G)
    (pairs : ∀ x y, Away a b x → Away a b y → c x = c y → arm x = arm y)
    (choice : ∀ x, Away a b x → c x = c a → arm x = j) :
    Refines c (keep a b arm j) :=
  JointArms.joined eq j pairs choice

theorem unrooted {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C}
    (P : PathData T a b arm) (v : Valid T c) (other : ∃ x, Away a b x) :
    Alone c a ∨ Alone c b ∨ ∃ x, Away a b x ∧ Refines c (keep a b arm (arm x)) :=
  JointArms.unrooted P v other

theorem rooted {T : Profile X I} {a b : X} {arm : X → I → G} {c : X → C} {top : I → G}
    (P : Planted T a b arm top) (v : Valid T c) :
    Alone c a ∨ Alone c b ∨ Refines c (keep a b arm top) :=
  JointArms.rooted P v

theorem trim {S : Set (Set X)} {a b : X}
    (ab : Short S a b) (ba : Short S b a) (e : Set X) (he : e ∈ S) :
    ∃ f ∈ S, ∀ x, x ≠ a → (x ∈ e ↔ Equiv.swap a b x ∈ f) :=
  JointArms.trim ab ba e he

theorem cutIff {S : Set (Set X)} {a b x y z w : X}
    (ab : Short S a b) (ba : Short S b a)
    (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) (hw : w ≠ a) :
    witnesses S x y z w ↔ witnesses S (Equiv.swap a b x) (Equiv.swap a b y)
      (Equiv.swap a b z) (Equiv.swap a b w) :=
  JointArms.cutIff ab ba hx hy hz hw

theorem shortPath {S : I → Set (Set X)} {a b : X} (oriented : Bool)
    (h : ∀ i, Short (S i) a b ∧ Short (S i) b a) :
    SameAfter (profile S oriented) a (Equiv.swap a b) :=
  JointArms.shortPath oriented h

theorem relabel {T : Profile X I} {c : X → C} {a b : X}
    (e : X ≃ X) (m : e a = b) (same : SameAfter T a e)
    (h : Valid T c) (s : Alone c b) :
    Valid T (c ∘ e) ∧ Alone (c ∘ e) a :=
  JointArms.relabel e m same h s

theorem singletonChoice [Fintype X] {S : I → Set (Set X)} {c : X → C} {a b : X}
    {oriented : Bool} (m : ∀ i, Short (S i) a b ∧ Short (S i) b a)
    (v : Valid (profile S oriented) c) (s : Alone c a ∨ Alone c b) :
    ∃ f : X → C, Valid (profile S oriented) f ∧ Alone f a ∧ order univ f = order univ c :=
  JointArms.singletonChoice m v s

theorem degree {X : Type} [Fintype X] (s : Finset X) (f : X → I → G) (i : I) :
    (s.image fun x => f x i).card ≤ order s f :=
  JointArms.degree s f i

theorem meet {c : X → C} (f : X → I → G) :
    Refines c f ↔ ∀ i, Refines c (fun x => f x i) :=
  JointArms.meet f

theorem monotone {c : X → C} {f : X → G} (s : Finset X) (h : Refines c f) :
    order s f ≤ order s c :=
  JointArms.monotone s h

theorem overlap {T : Profile X I} {c : X → C} {f : X → G}
    (v : Valid T c) (h : Refines c f) (e : X → Bool) (j k : G) (ne : j ≠ k)
    (i : I) (cut : ∀ x y z w, e x ≠ e y → e z ≠ e w → ¬T.q i x y z w) :
    Refines c (separate f j e) ∨ Refines c (separate f k e) :=
  JointArms.overlap v h e j k ne i cut

theorem pay [Fintype X] {f : X → G} {j : G} {e : X → Bool}
    (hit : Crosses f j e) : order univ (separate f j e) = order univ f + 1 :=
  JointArms.pay hit

theorem groups [Fintype X] {a b : X} (f : X → G) (j : G) :
    order univ (keep a b f j) =
    (insert j ((univ.filter (Away a b)).image f)).card :=
  JointArms.groups f j

theorem parameters :
    2 < rate ∧ rate < (2.42 : ℝ) ∧ 2 * rate⁻¹ + (rate⁻¹)^2 = 1 :=
  JointArms.parameters

theorem simple (r : ℝ) (h : 2 ≤ r) : r⁻¹ + r⁻¹ ≤ 1 :=
  JointArms.simple r h

theorem rootedRate (d : ℕ) (h : 2 ≤ d) :
    2 * rate⁻¹ + (rate⁻¹)^d ≤ 1 :=
  JointArms.rootedRate d h

theorem unrootedRate (t : ℕ) (h : 3 ≤ t) :
    2 * (3:ℝ)⁻¹ + t * ((3:ℝ)⁻¹)^(t-1) ≤ 1 :=
  JointArms.unrootedRate t h

theorem shortRate : (3:ℝ)⁻¹ + 2 * (3:ℝ)⁻¹ = 1 :=
  JointArms.shortRate

theorem budgetShift (K : ℕ) (pos : 0 < K) (b : ℕ) :
    (b ≤ 1 + (K-1) ↔ b ≤ K) ∧ (2.42:ℝ)^(K-1) < 3^K :=
  JointArms.budgetShift K pos b

theorem shiftWeight (r : ℝ) (hr : 1 ≤ r) (k d : ℕ) (le : d ≤ k) :
    r ^ (k-d) = r^k * r⁻¹^d :=
  JointArms.shiftWeight r hr k d le

theorem searchBound {S : Type} {f : S → Prop} {s : S} {r : ℝ} {k n : ℕ} {answer : Prop}
    (hr : 1 ≤ r) (h : Run f r s k answer n) :
    (answer ↔ f s) ∧ (n:ℝ) + 1 ≤ 2 * r^k :=
  JointArms.searchBound hr h

theorem linearTime {S : Type} {f : S → Prop} {s : S} {r : ℝ} {k n : ℕ} {answer : Prop}
    (hr : 1 ≤ r) (h : Run f r s k answer n) (N A work : ℝ) (size : 0 ≤ N) (unit : 0 ≤ A)
    (localCost : work ≤ (n:ℝ) * (A*N)) : work ≤ 2*A*r^k*N :=
  JointArms.linearTime hr h N A work size unit localCost

theorem restrictValid {T : Profile X I} {U : Profile G I} {c : X → C} (g : G → X)
    (inj : Function.Injective g)
    (q : ∀ i x y z w, U.q i x y z w ↔ T.q i (g x) (g y) (g z) (g w))
    (r : ∀ i x y z, U.r i x y z ↔ T.r i (g x) (g y) (g z))
    (v : Valid T c) : Valid U (c ∘ g) :=
  JointArms.restrictValid g inj q r v

theorem expandValid {T : Profile X I} {U : Profile G I} {c : G → C} (f : X → G) (oriented : Bool)
    (q : ∀ i x y z w, x ≠ y → z ≠ w → (T.q i x y z w ↔
      if f x = f y ∨ f z = f w then
        f x ≠ f z ∧ f x ≠ f w ∧ f y ≠ f z ∧ f y ≠ f w
      else U.q i (f x) (f y) (f z) (f w)))
    (r : ∀ i x y z, x ≠ y → x ≠ z → y ≠ z → (T.r i x y z ↔
      if f x = f y ∨ f x = f z ∨ f y = f z then (oriented ∧ f x = f y) else U.r i (f x) (f y) (f z)))
    (v : Valid U c) : Valid T (c ∘ f) :=
  JointArms.expandValid f oriented q r v

theorem restrictOrder [Fintype X] [Fintype G] (c : X → C) (g : G → X) :
    order univ (c ∘ g) ≤ order univ c :=
  JointArms.restrictOrder c g

theorem expandOrder [Fintype X] [Fintype G] (c : G → C) (f : X → G)
    (sur : Function.Surjective f) : order univ (c ∘ f) = order univ c :=
  JointArms.expandOrder c f sur

theorem bestChild (s : Finset I) (parent : X → Prop) (child : I → G → Prop)
    (lift : I → G → X) (cost : X → ℕ) (price : I → G → ℕ)
    (realize : ∀ i ∈ s, ∀ y, child i y → parent (lift i y) ∧ cost (lift i y) = price i y)
    (cover : ∀ x, parent x → ∃ i ∈ s, ∃ y, child i y ∧ price i y ≤ cost x)
    (out : I → Option G)
    (valid : ∀ i ∈ s, ∀ y, out i = some y → child i y)
    (least : ∀ i ∈ s, ∀ y, child i y → ∃ z, out i = some z ∧ price i z ≤ price i y) :
    ((∀ i ∈ s, out i = none) ↔ ¬∃ x, parent x) ∧
    ((∃ x, parent x) → ∃ i ∈ s, ∃ y, out i = some y ∧ parent (lift i y) ∧
      ∀ x, parent x → cost (lift i y) ≤ cost x) :=
  JointArms.bestChild s parent child lift cost price realize cover out valid least

theorem startingOrder [Fintype X] (components : X → I → G) (i : I)
    (K : ℕ) (valid : ∃ c : X → C, order univ c ≤ K ∧
      ∀ j, Refines c (fun x => components x j)) :
    order univ components ≤ K ∧ K - order univ components ≤ K - order univ (fun x => components x i) :=
  JointArms.startingOrder components i K valid

end JointArmsChallenge
