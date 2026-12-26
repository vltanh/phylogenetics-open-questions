module
public import TreeProjection.Grid
public import TreeProjection.Star
public section

namespace TreeProjectionChallenge
open TreeProjection Finset
open scoped Classical
variable {V E I N A : Type} [Fintype I]
variable {P Q : Problem V E} {pi : V → V} {B : ℝ} {ok : V → Prop}

theorem route_nn {u v : V} {a : E → ℝ} (h : Route P ok u v a) (e : E) :
    0 ≤ a e := by
  sorry

theorem thru_nn {v : V} {a : E → ℝ} (h : Through P ok v a) (e : E) :
    0 ≤ a e := by
  sorry

theorem project_route (pr : Projection P Q pi) {u v : V} {a : E → ℝ}
    (h : Route P allCells u v a) :
    ∃ b, Route Q allCells (pi u) (pi v) b ∧ cost Q.edges b ≤ cost Q.edges a := by
  sorry

theorem project_through (pr : Projection P Q pi) {v : V} {a : E → ℝ}
    (h : Through P allCells v a) :
    ∃ b, Through Q allCells (pi v) b ∧ cost Q.edges b ≤ cost Q.edges a := by
  sorry

theorem join_route {u v w : V} {a b : E → ℝ}
    (f : Route P ok u v a) (g : Route P ok v w b) : Route P ok u w (a+b) := by
  sorry

theorem retained (safe : Safe P B ok) {v : V} {a : E → ℝ}
    (h : Through P allCells v a) (cap : cost P.edges a ≤ B) : Through P ok v a := by
  sorry

theorem exact_inside (safe : Safe P B ok) (f : V → ℝ) («calc» : Inside P ok B f) :
    Correct P B f := by
  sorry

theorem decomposition (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z : I → ℝ) (a : E → ℝ) :
    (∑ i, z i * cost (S i) a) = ∑ e ∈ F, load S z e * a e := by
  sorry

theorem packing (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z : I → ℝ) (a : E → ℝ) (L : ℝ) (nn : ∀ e, 0 ≤ a e)
    (cap : ∀ e ∈ F, load S z e ≤ L) :
    (∑ i, z i * cost (S i) a) ≤ L * cost F a := by
  sorry

theorem exact_cover (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z : I → ℝ) (a : E → ℝ) (L : ℝ) (cap : ∀ e ∈ F, load S z e = L) :
    (∑ i, z i * cost (S i) a) = L * cost F a := by
  sorry

theorem upper_cap (z lo x : I → ℝ) (U : ℝ) (nn : ∀ i, 0 ≤ z i)
    (lb : ∀ i, lo i ≤ x i) (total : (∑ i, z i * x i) ≤ U) (i : I) :
    z i * x i ≤ U - Aux lo z i := by
  sorry

theorem cap_choice (z lo x C : I → ℝ) (L B : ℝ) (nn : ∀ i, 0 ≤ z i)
    (lb : ∀ i, lo i ≤ x i) (total : (∑ i, z i * x i) ≤ L*B) (small : ∀ i, x i ≤ B)
    (caps : Caps lo C z L B) (i : I) : x i ≤ C i := by
  sorry

theorem restriction (start : pi P.src = Q.src) (finish : pi P.dst = Q.dst)
    (sub : Q.edges ⊆ P.edges) (steps : ∀ x y a, P.arc x y a → Labels Q pi x y a) :
    Projection P Q pi := by
  sorry

theorem potentials (d r : V → ℝ) (fw : Forward P ok d) (bw : Backward P ok r)
    {u v : V} {a : E → ℝ} (h : Route P ok u v a) :
    d v ≤ d u + cost P.edges a ∧ r u ≤ cost P.edges a + r v := by
  sorry

theorem bellman (d r f : V → ℝ) (fw : Forward P ok d) (bw : Backward P ok r)
    (out : Outputs P ok B d r f) : Inside P ok B f := by
  sorry

theorem exact_table (d r f : V → ℝ) (fw : Forward P ok d) (bw : Backward P ok r)
    (out : Outputs P ok B d r f) (safe : Safe P B ok) : Correct P B f := by
  sorry

omit [Fintype I] in
theorem intersection (tests : I → V → Prop) (sound : ∀ i, Safe P B (tests i)) :
    Safe P B (fun v => ∀ i, tests i v) := by
  sorry

theorem exact_region (f : V → ℝ) (h : Correct P B f) (v : V) :
    f v ≤ B ↔ Eligible P B v := by
  sorry

theorem safe_pass (child : I → Problem V E) (π : I → V → V)
    (lo C z : I → ℝ) (L : ℝ) (f : I → V → ℝ)
    (pr : ∀ i, Projection P (child i) (π i))
    (bound : ∀ i v a, Through (child i) allCells v a → lo i ≤ cost (child i).edges a)
    (tables : ∀ i, Correct (child i) (C i) (f i))
    (nn : ∀ i, 0 ≤ z i) (pos : 0 < L)
    (cap : ∀ e ∈ P.edges, load (fun i => (child i).edges) z e ≤ L)
    (caps : Caps lo C z L B) : Safe P B (Pass π f C z L B) := by
  sorry

theorem recursive_step (child : I → Problem V E) (π : I → V → V)
    (lo C z : I → ℝ) (L : ℝ) (f : I → V → ℝ)
    (pr : ∀ i, Projection P (child i) (π i))
    (bound : ∀ i v a, Through (child i) allCells v a → lo i ≤ cost (child i).edges a)
    (tables : ∀ i, Correct (child i) (C i) (f i))
    (nn : ∀ i, 0 ≤ z i) (pos : 0 < L)
    (cap : ∀ e ∈ P.edges, load (fun i => (child i).edges) z e ≤ L)
    (caps : Caps lo C z L B)
    (d r g : V → ℝ) (fw : Forward P (Pass π f C z L B) d)
    (bw : Backward P (Pass π f C z L B) r)
    (out : Outputs P (Pass π f C z L B) B d r g) : Correct P B g := by
  sorry

theorem grid_projection (M : Model N E A) (S T : Finset N) (F G : Finset E)
    (leaves : T ⊆ S) (edges : G ⊆ F) :
    Projection (grid M S F) (grid M T G) (keep T) := by
  sorry

theorem grid_safe (M : Model N E A) (S : Finset N) (F : Finset E)
    (T : I → Finset N) (G : I → Finset E)
    (leaves : ∀ i, T i ⊆ S) (edges : ∀ i, G i ⊆ F)
    (lo C z : I → ℝ) (L B : ℝ) (f : I → (N → ℕ) → ℝ)
    (bound : ∀ i v a, Through (grid M (T i) (G i)) allCells v a → lo i ≤ cost (G i) a)
    (tables : ∀ i, Correct (grid M (T i) (G i)) (C i) (f i))
    (nn : ∀ i, 0 ≤ z i) (pos : 0 < L)
    (cap : ∀ e ∈ F, load G z e ≤ L) (caps : Caps lo C z L B) :
    Safe (grid M S F) B (Pass (fun i => keep (T i)) f C z L B) := by
  sorry

omit [Fintype I] in
theorem glue (S : I → Finset E) (adj : E → E → Prop) (code : E → I → ℝ)
    (path : connected S adj) (pick : I → E) (hit : ∀ i, pick i ∈ S i) :
    agrees S adj code ↔ ∀ i e, e ∈ S i → code e i = code (pick i) i := by
  sorry

theorem local_load (S : I → Finset E) (adj : E → E → Prop) (code : E → I → ℝ)
    (path : connected S adj) (pick : I → E) (hit : ∀ i, pick i ∈ S i)
    (localEq : agrees S adj code) (e : E) :
    load S (fun i => code (pick i) i) e = load S (code e) e := by
  sorry

theorem once (F : Finset E) (pick : I → E) (hit : ∀ i, pick i ∈ F)
    (g : I → ℝ) : (∑ e ∈ F, ∑ i with pick i = e, g i) = ∑ i, g i := by
  sorry

theorem message (feas : I → ℝ → Prop) (base : ℝ) (best : I → ℝ)
    (opt : ∀ i, IsGreatest {x | feas i x} (best i)) :
    IsGreatest (reachablePrice feas base) (base + ∑ i, best i) := by
  sorry

theorem maximize (R : Finset V) (hR : R.Nonempty) (feas : V → I → ℝ → Prop)
    (base : V → ℝ) (best : V → I → ℝ)
    (opt : ∀ r ∈ R, ∀ i, IsGreatest {x | feas r i x} (best r i)) :
    ∃ r ∈ R, IsGreatest {v | ∃ s ∈ R, v ∈ reachablePrice (feas s) (base s)}
      (base r + ∑ i, best r i) := by
  sorry

theorem lazy_optimal (D U : I → ℝ) (feas : (I → ℝ) → Prop)
    (nn : ∀ z, feas z → ∀ i, 0 ≤ z i) (bound : ∀ i, D i ≤ U i)
    (y : I → ℝ) (ok : feas y)
    (win : ∀ z, feas z → (∑ i, z i * U i) ≤ ∑ i, y i * U i)
    (known : ∀ i, y i ≠ 0 → D i = U i) :
    IsGreatest {v | ∃ z, feas z ∧ v = ∑ i, z i * D i} (∑ i, y i * D i) := by
  sorry

theorem target (U : ℝ) (lo : I → ℝ) (t : I) (z w : I → ℝ)
    (eq : z t = w t) (pos : 0 < z t) (win : Aux lo w t ≤ Aux lo z t) :
    (U - Aux lo z t) / z t ≤ (U - Aux lo w t) / w t := by
  sorry

theorem column_price (s : Step) :
    ca s + cb s ≤ heavy s ∧ ca s + cc s ≤ heavy s ∧ cb s + cc s ≤ heavy s ∧
    ca s + cl s ≤ heavy s + lightCost s ∧ cb s + cl s ≤ heavy s + lightCost s ∧
    cc s + cl s ≤ heavy s + lightCost s := by
  sorry

theorem segment_price (w : List Step) :
    total ca w + total cb w ≤ total heavy w ∧
    total ca w + total cc w ≤ total heavy w ∧
    total cb w + total cc w ≤ total heavy w ∧
    total ca w + total cl w ≤ total heavy w + total lightCost w ∧
    total cb w + total cl w ≤ total heavy w + total lightCost w ∧
    total cc w + total cl w ≤ total heavy w + total lightCost w := by
  sorry

theorem range_bound (p q : List Step) (m : ℕ)
    (a : total ca p + total ca q = m) (b : total cb p + total cb q = m)
    (c : total cc p + total cc q = m) :
    2*m + (hi (total ca p) (total cb p) (total cc p) -
      low (total ca p) (total cb p) (total cc p)) ≤ total heavy p + total heavy q := by
  sorry

theorem synchronous (p q : List Step) (m : ℕ)
    (a : total ca p + total ca q = m) (b : total cb p + total cb q = m)
    (c : total cc p + total cc q = m)
    (l : total cl p + total cl q = m) (t : ℝ) (pos : 0 < t)
    (cap : (total heavy p : ℝ) + total heavy q +
      t * (total lightCost p + (total lightCost q : ℝ)) ≤ 2 * m) :
    total ca p = total cb p ∧ total cb p = total cc p ∧ total cc p = total cl p := by
  sorry

omit [Fintype I] in
theorem less_unknown (S : Finset I) (z : I → ℝ) (i : I) (hi : i ∈ S) (hz : z i ≠ 0) :
    (S.filter (fun j => z j = 0)).card < S.card := by
  sorry

theorem work_test (pair part root : ℕ) :
    part + root < pair ↔ root < pair ∧ part < pair - root := by
  sorry

theorem chain_gain (n m : ℕ) (large : (8^n * (n+1)) < m) (tree : 4 ≤ n) :
    (m+1)^3 + (n-3)*(m+1)^2 < (m/8+1)^n := by
  sorry

theorem signed_cap (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z lo : I → ℝ) (a : E → ℝ) (L B : ℝ) (nn : ∀ i, 0 ≤ z i) (pos : 0 ≤ L)
    (uniform : ∀ e ∈ F, load S z e = L) (ub : cost F a ≤ B)
    (lb : ∀ i, lo i ≤ cost (S i) a) (i : I) :
    z i * cost (S i) a ≤ L * B - Aux lo z i := by
  sorry

theorem dominates (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z D : I → ℝ) (a : E → ℝ) (L : ℝ) (nn : ∀ i, 0 ≤ z i)
    (uniform : ∀ e ∈ F, load S z e = L) (lb : ∀ i, cost (S i) a ≤ D i) :
    L * cost F a ≤ ∑ i, z i * D i := by
  sorry

theorem edge_price (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z D : I → ℝ) (a : E → ℝ) (L : ℝ) (nn : ∀ i, 0 ≤ z i) (pos : ∀ e, 0 ≤ a e)
    (cap : ∀ e ∈ F, load S z e ≤ L) (ub : ∀ i, D i ≤ cost (S i) a) :
    (∑ i, z i * D i) ≤ L * cost F a := by
  sorry

theorem cube (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z D : I → ℝ) (a : E → ℝ) (L m r : ℝ) (nn : ∀ i, 0 ≤ z i) (pos : ∀ e, 0 ≤ a e)
    (cap : ∀ e ∈ F, load S z e ≤ L) (ub : ∀ i, D i ≤ cost (S i) a)
    (mass : cost F a ≤ (3/2 + 1/4) * (m+r)) (rad : 8*r ≤ m) (len : 0 < m)
    (pl : 0 < L) : (∑ i, z i * D i) < L * (2*m) := by
  sorry

theorem indispensable (z D : I → ℝ) (t : I) (L B Dmax : ℝ)
    (pos : 0 < L) (strict : Dmax < B)
    (without : z t = 0 → (∑ i, z i * D i) ≤ L * Dmax)
    (winner : L * B ≤ ∑ i, z i * D i) : z t ≠ 0 := by
  sorry

theorem all_caps (D z lo : I → ℝ) (L B : ℝ) (nn : ∀ i, 0 ≤ z i)
    (lb : ∀ i, lo i ≤ D i) (v : (∑ i, z i * D i) ≤ L * B) (i : I)
    (pos : 0 < z i) : D i ≤ (L * B - Aux lo z i) / z i := by
  sorry

theorem through_value (P : Problem V E) (B : ℝ) (f : V → ℝ)
    (h : Correct P B f) (v : V) (keep : f v ≤ B) :
    IsLeast {r | ∃ a, Through P allCells v a ∧ cost P.edges a = r} (f v) := by
  sorry

end TreeProjectionChallenge
