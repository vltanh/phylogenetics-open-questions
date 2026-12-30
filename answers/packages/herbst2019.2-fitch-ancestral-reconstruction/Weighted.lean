import Safety
import Mathlib.Data.ENNReal.Basic

/-! Exact weighted substitution cost on an arbitrary tree.
The lower bound uses any alphabet. Binary assignments realize every finite bound. -/
namespace Fitch.Weighted
open Fitch.Safety
open scoped ENNReal
inductive Shape
  | leaf
  | fork (w z : NNReal) (left right : Shape)

inductive Coloring (α : Type) : Shape → Type
  | leaf (a : α) : Coloring α .leaf
  | fork (a : α) (l : Coloring α left) (r : Coloring α right) :
      Coloring α (.fork w z left right)

def state : Coloring α s → α
  | .leaf a | .fork a _ _ => a

def message [DecidableEq α] : Coloring α s → Finset α
  | .leaf a => {a}
  | .fork _ l r => combine (message l) (message r)

noncomputable def toll [DecidableEq α] (w : NNReal) (x y : α) : ℝ≥0∞ :=
  if x=y then 0 else w

noncomputable def cost [DecidableEq α] : {s : Shape} → Coloring α s → ℝ≥0∞
  | _, .leaf _ => 0
  | .fork w z _ _, .fork x l r =>
    (toll w x (state l) + cost l) + (toll z x (state r) + cost r)

noncomputable def radii : Shape → ℝ≥0∞ × ℝ≥0∞
  | .leaf => (⊤,⊤)
  | .fork w z l r =>
    let bl := min (w : ℝ≥0∞) (radii l).1
    let br := min (z : ℝ≥0∞) (radii r).1
    let el := min (w : ℝ≥0∞) (radii l).2
    let er := min (z : ℝ≥0∞) (radii r).2
    (min (min el er) (bl+br),min (el+br) (bl+er))

private theorem singleton_in [DecidableEq α] (a : α) (B : Finset α) : a ∈ combine {a} B := by
  unfold combine
  split
  · rename_i h; obtain ⟨x,hx⟩ := h
    rcases Finset.mem_inter.mp hx with ⟨h1,h2⟩
    simpa [Finset.mem_singleton.mp h1] using hx
  · simp

private theorem comm [DecidableEq α] (A B : Finset α) : combine A B = combine B A := by
  simp [combine,Finset.inter_comm A B,Finset.union_comm A B]

private theorem both_in [DecidableEq α] {a : α} {A B : Finset α} (h : a ∈ A) (k : a ∈ B) :
    a ∈ combine A B := by
  have hi : (A∩B).Nonempty := ⟨a,Finset.mem_inter.mpr ⟨h,k⟩⟩
  simp [combine,hi,h,k]

private theorem exact_with [DecidableEq α] {a : α} {S : Finset α} (h : a ∈ S) :
    combine {a} S = {a} := by
  have he : ({a} : Finset α) ∩ S = {a} := by ext x; simp; aesop
  simp [combine,he]

private theorem fork_lower [DecidableEq α] (a : α) (A B : Finset α)
    (b c e f x y : ℝ≥0∞)
    (hb : A≠{a} → b≤x) (hc : B≠{a} → c≤y)
    (he : a∉A → e≤x) (hf : a∉B → f≤y) :
    (combine A B ≠ {a} → min (min e f) (b+c) ≤ x+y) ∧
    (a ∉ combine A B → min (e+c) (b+f) ≤ x+y) := by
  constructor
  · intro h
    by_cases il : a ∈ A
    · by_cases ir : a ∈ B
      · apply (min_le_right _ _).trans
        apply add_le_add
        · apply hb; rintro rfl; exact h (exact_with ir)
        · apply hc; rintro rfl; exact h ((comm _ _).trans (exact_with il))
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans ((hf ir).trans (by simp))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans ((he il).trans (by simp))
  · intro h
    have ha : A ≠ {a} := by rintro rfl; exact h (singleton_in a B)
    have hd : B ≠ {a} := by rintro rfl; apply h; rw [comm]; exact singleton_in a A
    by_cases il : a ∈ A
    · have ir : a ∉ B := fun h' => h (both_in il h')
      exact (min_le_right _ _).trans (add_le_add (hb ha) (hf ir))
    · exact (min_le_left _ _).trans (add_le_add (he il) (hc hd))

private theorem arriving_lower [DecidableEq α] {s : Shape} (t : Coloring α s) (a : α)
    (w : NNReal) (P : α → Prop) (R : ℝ≥0∞) (h : P (state t) → R ≤ cost t) (p : P a) :
    min (w : ℝ≥0∞) R ≤ toll w a (state t) + cost t := by
  by_cases eq : a=state t
  · simpa [toll,eq] using (min_le_right (w : ℝ≥0∞) R).trans (h (eq ▸ p))
  · simp only [toll,if_neg eq]; exact (min_le_left _ _).trans (by simp)

theorem lower [DecidableEq α] {s : Shape} (t : Coloring α s) :
    (message t ≠ {state t} → (radii s).1 ≤ cost t) ∧
    (state t ∉ message t → (radii s).2 ≤ cost t) := by
  induction t with
  | leaf a => simp [message,state]
  | @fork l r w z a u v hu hv =>
    exact fork_lower a (message u) (message v) _ _ _ _ _ _
      (arriving_lower u a w (fun a => message u ≠ {a}) _ hu.1)
      (arriving_lower v a z (fun a => message v ≠ {a}) _ hv.1)
      (arriving_lower u a w (fun a => a ∉ message u) _ hu.2)
      (arriving_lower v a z (fun a => a ∉ message v) _ hv.2)

def constant (a : Bool) : (s : Shape) → Coloring Bool s
  | .leaf => .leaf a
  | .fork _ _ l r => .fork a (constant a l) (constant a r)

@[simp] private theorem constant_state (a : Bool) (s : Shape) : state (constant a s) = a := by
  cases s <;> rfl
@[simp] private theorem constant_message (a : Bool) (s : Shape) : message (constant a s) = {a} := by
  induction s with
  | leaf => rfl
  | fork _ _ _ _ hl hr => simp [constant,message,hl,hr,combine]
@[simp] private theorem constant_cost (a : Bool) (s : Shape) : cost (constant a s) = 0 := by
  induction s <;> simp_all [constant,cost,toll]

private def Witness (s : Shape) (P : Finset Bool → Prop) (x : ℝ≥0∞) :=
  ∃ t : Coloring Bool s, state t=false ∧ P (message t) ∧ cost t ≤ x
private def Arrival (w : NNReal) (s : Shape) (P : Finset Bool → Prop) (x : ℝ≥0∞) :=
  ∃ t : Coloring Bool s, P (message t) ∧ toll w false (state t) + cost t ≤ x

private theorem arrival_upper (w : NNReal) (s : Shape) (P : Finset Bool → Prop)
    (ph : P {true}) (x : ℝ≥0∞) (h : x ≠ ⊤ → Witness s P x) :
    Arrival w s P (min (w : ℝ≥0∞) x) := by
  rcases le_total (w : ℝ≥0∞) x with hw | hx
  · rw [min_eq_left hw]; exact ⟨constant true s,by simpa using ph,by simp [toll]⟩
  · rw [min_eq_right hx]
    obtain ⟨t,hs,hp,hc⟩ := h (ne_top_of_le_ne_top (by simp) hx)
    exact ⟨t,hp,by simpa [toll,hs] using hc⟩

private theorem join_upper {w z : NNReal} {l r : Shape} {P Q S : Finset Bool → Prop}
    {x y : ℝ≥0∞} (h : Arrival w l P x) (k : Arrival z r Q y)
    (rel : ∀ A B, P A → Q B → S (combine A B)) : Witness (.fork w z l r) S (x+y) := by
  obtain ⟨u,hp,hc⟩ := h; obtain ⟨v,kp,kc⟩ := k
  exact ⟨.fork false u v,rfl,rel _ _ hp kp,add_le_add hc kc⟩

private theorem zero_arrival (w : NNReal) (s : Shape) :
    Arrival w s (fun A => A={false}) 0 := ⟨constant false s, by simp, by simp [toll]⟩

private theorem at_min {a b : ℝ≥0∞} {P : ℝ≥0∞ → Prop} (x : P a) (y : P b) : P (min a b) := by
  rcases min_choice a b with h|h <;> simpa [h]

theorem binary_attainment (s : Shape) :
    ((radii s).1 ≠ ⊤ → ∃ t : Coloring Bool s,
      state t=false ∧ true ∈ message t ∧ cost t ≤ (radii s).1) ∧
    ((radii s).2 ≠ ⊤ → ∃ t : Coloring Bool s,
      state t=false ∧ message t={true} ∧ cost t ≤ (radii s).2) := by
  change (_ → Witness s (fun A => true ∈ A) _) ∧ (_ → Witness s (fun A => A={true}) _)
  induction s with
  | leaf => simp [radii]
  | fork w z l r hl hr =>
    let bl := arrival_upper w l (fun A => true ∈ A) (by simp) _ hl.1
    let br := arrival_upper z r (fun A => true ∈ A) (by simp) _ hr.1
    let el := arrival_upper w l (fun A => A={true}) rfl _ hl.2
    let er := arrival_upper z r (fun A => A={true}) rfl _ hr.2
    constructor <;> intro _
    · apply at_min
      · apply at_min
        · simpa only [add_zero] using join_upper el (zero_arrival z r)
            (S := fun A => true ∈ A) (by rintro _ _ rfl rfl; decide)
        · simpa only [zero_add] using join_upper (zero_arrival w l) er
            (S := fun A => true ∈ A) (by rintro _ _ rfl rfl; decide)
      · exact join_upper bl br (fun _ _ => both_in)
    · apply at_min
      · exact join_upper el br (by rintro _ _ rfl h; exact exact_with h)
      · exact join_upper bl er (by rintro _ _ h rfl; rw [comm]; exact exact_with h)

/-- Binary colorings attain the exact computed minima, with equality in cost. -/
theorem exact_radii (s : Shape) :
    ((radii s).1 ≠ ⊤ → ∃ t : Coloring Bool s,
      state t=false ∧ message t≠{false} ∧ cost t = (radii s).1) ∧
    ((radii s).2 ≠ ⊤ → ∃ t : Coloring Bool s,
      state t=false ∧ false ∉ message t ∧ cost t = (radii s).2) := by
  obtain ⟨hB,hE⟩ := binary_attainment s
  constructor
  · intro finite
    obtain ⟨t,hc,hm,hu⟩ := hB finite
    have fail : message t ≠ {false} := by intro he; simp [he] at hm
    exact ⟨t,hc,fail,le_antisymm hu ((lower t).1 (by simpa [hc] using fail))⟩
  · intro finite
    obtain ⟨t,hc,hm,hu⟩ := hE finite
    have fail : false ∉ message t := by simp [hm]
    exact ⟨t,hc,fail,le_antisymm hu ((lower t).2 (by simpa [hc] using fail))⟩

end Fitch.Weighted
