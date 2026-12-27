module
public import AlignmentConfidence.Main
import all AlignmentConfidence.Main

public noncomputable section
namespace AlignmentConfidence

theorem grouped_partner_agreement {n m : ℕ} (column : Fin n → Fin m)
    (w agree : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ c : Fin m, ColumnGroupWeight column w c * columnMean column w agree c) =
      ∑ i : Fin n, w i * agree i := by
  calc
    _ = ∑ c : Fin m, ∑ i : Fin n, if column i = c then w i * agree i else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      unfold columnMean
      by_cases h : ColumnGroupWeight column w c = 0
      · rw [h, zero_mul]
        have hz := (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ) (f := fun i => if column i = c then w i else 0)
          (fun i _ => by split <;> simp [hw])).mp h
        symm
        apply Finset.sum_eq_zero
        intro i hi
        split
        · rename_i eq
          have : w i = 0 := by simpa [eq] using hz i hi
          rw [this, zero_mul]
        · rfl
      · field_simp
    _ = _ := by rw [Finset.sum_comm]; simp

theorem three_pair_interval (pAB pAC pBC t : ℝ) :
    (∃ n a b c : ℝ, 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ t ∧
      n + a + b + c + t = 1 ∧ a + t = pAB ∧ b + t = pAC ∧ c + t = pBC) ↔
      max 0 ((pAB + pAC + pBC - 1) / 2) ≤ t ∧ t ≤ min pAB (min pAC pBC) := by
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨n,a,b,c,hn,ha,hb,hc,ht,eq,e₁,e₂,e₃⟩
    exact ⟨⟨ht, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨ht,h⟩,ha,hb,hc⟩
    refine ⟨1-pAB-pAC-pBC+2*t,pAB-t,pAC-t,pBC-t,?_⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, ht, by ring,
      by ring, by ring, by ring⟩

namespace Routing

variable {v e : ℕ} {G : AlignmentDAG v e} {i j k : Fin v} {p q : List (Fin e)} {a : Fin e}

lemma append : follows G i (p ++ q) j ↔ ∃ k, follows G i p k ∧ follows G k q j := by
  induction p generalizing i with
  | nil => simp [follows]
  | cons a p ih => simp [follows, ih, and_assoc, exists_and_left]

lemma range (h : follows G i p j) (ha : a ∈ p) : i ≤ G.tail a ∧ G.head a ≤ j := by
  have mono {i j : Fin v} {p : List (Fin e)} (h : follows G i p j) : i ≤ j := by
    induction p generalizing i with
    | nil => exact le_of_eq h
    | cons b p ih =>
      rw [follows] at h
      obtain ⟨rfl, h⟩ := h
      exact (G.order b).le.trans (ih h)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  obtain ⟨k,hl,hr⟩ := append.mp h
  rw [follows] at hr
  exact ⟨(mono hl).trans_eq hr.1, mono hr.2⟩

lemma head_not_mem (h : follows G (G.head a) p j) : a ∉ p :=
  fun ha => (G.order a).not_ge (range h ha).1

lemma unique (h : follows G i p j) : p.Nodup := by
  induction p generalizing i with
  | nil => exact List.nodup_nil
  | cons a p ih =>
    rw [follows] at h
    exact List.nodup_cons.mpr ⟨head_not_mem h.2, ih h.2⟩

def used (p : List (Fin e)) (a : Fin e) : ℝ := if a ∈ p then 1 else 0

lemma used_sum (h : follows G i p j) (g : Fin e → ℝ) :
    ∑ a, used p a * g a = (p.map g).sum := by
  rw [← List.sum_toFinset _ (unique h)]
  simp [used, ite_mul, ← Finset.sum_filter]
  congr 1
  ext a
  simp

lemma flow_balance (h : follows G i p j) (k : Fin v) :
    outMass G (used p) k - inMass G (used p) k =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
  have ht := used_sum h (fun a => if G.tail a = k then 1 else 0)
  have hh := used_sum h (fun a => if G.head a = k then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at ht hh
  unfold outMass inMass
  rw [ht, hh]
  clear ht hh
  induction p generalizing i with
  | nil => rw [follows] at h; simp [h]
  | cons a p ih =>
    rw [follows] at h
    simp only [List.map_cons, List.sum_cons, h.1]
    linarith [ih h.2]

lemma out_le_one (h : follows G i p j) (k : Fin v) :
    outMass G (used p) k ≤ 1 := by
  have ht := used_sum h (fun a => if G.tail a = k then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at ht
  unfold outMass
  rw [ht]
  clear ht
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    rw [follows] at h
    simp only [List.map_cons, List.sum_cons]
    split
    · rename_i eq
      have emp : (p.map (fun a => if G.tail a = k then (1:ℝ) else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro w hw
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
        exact ite_eq_right (ne_of_gt (eq ▸ lt_of_lt_of_le (G.order a) (range h.2 hb).1))
      simp [emp]
    · simpa using ih h.2

def paths (G : AlignmentDAG v e) : Finset (List (Fin e)) :=
  by
    classical
    exact (List.finite_length_le (Fin e) e).toFinset.filter (fun p => follows G G.source p G.sink)

@[simp] lemma in_paths : p ∈ paths G ↔ follows G G.source p G.sink := by
  classical
  simp only [paths, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨And.right,fun h => ⟨by simpa using (unique h).length_le_card,h⟩⟩

def Flow (G : AlignmentDAG v e) (f : Fin e → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧ ∀ i, i ≠ G.source → i ≠ G.sink →
     outMass G f i = inMass G f i

lemma path_flow (h : p ∈ paths G) : Flow G (used p) := by
  refine ⟨fun a => by simp [used]; split <;> norm_num, ?_⟩
  intro i hi hj
  apply sub_eq_zero.mp
  rw [flow_balance (in_paths.mp h)]
  simp [Ne.symm hi, Ne.symm hj]

variable {f : Fin e → ℝ}

lemma out_ge (h : ∀ a, 0 ≤ f a) (a : Fin e) : f a ≤ outMass G f (G.tail a) := by
  unfold outMass
  have t : ∀ b ∈ Finset.univ, 0 ≤ (if G.tail b = G.tail a then f b else 0) :=
    fun b _ => by split <;> simp [h]
  simpa using Finset.single_le_sum t (Finset.mem_univ a)

lemma in_ge (h : ∀ a, 0 ≤ f a) (a : Fin e) : f a ≤ inMass G f (G.head a) := by
  unfold inMass
  have t : ∀ b ∈ Finset.univ, 0 ≤ (if G.head b = G.head a then f b else 0) :=
    fun b _ => by split <;> simp [h]
  simpa using Finset.single_le_sum t (Finset.mem_univ a)

def Positive (f : Fin e → ℝ) (p : List (Fin e)) := ∀ a ∈ p, 0 < f a

lemma Positive.append (hp : Positive f p) (hq : Positive f q) : Positive f (p ++ q) :=
  fun b hb => (List.mem_append.mp hb).elim (hp b) (hq b)

lemma Positive.cons (ha : 0 < f a) (hp : Positive f p) : Positive f (a :: p) :=
  fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ ha) (hp b)

lemma prefix_pos {a : Fin e} (hf : Flow G f) (ha : 0 < f a) :
    ∃ p, follows G G.source p (G.tail a) ∧ Positive f p := by
  by_cases h : G.tail a = G.source
  · exact ⟨[],h.symm,by simp [Positive]⟩
  have hi : 0 < inMass G f (G.tail a) := by
    rw [← hf.2 _ h (G.sink_terminal a)]
    exact ha.trans_le (out_ge hf.1 a)
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi.ne'
  split at hb
  · rename_i eq
    have pos := lt_of_le_of_ne (hf.1 b) (Ne.symm hb)
    obtain ⟨p,hp,pf⟩ := prefix_pos (a:=b) hf pos
    exact ⟨p ++ [b], append.mpr ⟨_,hp,by simp [follows, eq]⟩,
      pf.append (Positive.cons pos (by simp [Positive]))⟩
  · contradiction
termination_by (G.tail a).val
decreasing_by
  have := G.order b
  omega

lemma suffix_pos {a : Fin e} (hf : Flow G f) (ha : 0 < f a) :
    ∃ p, follows G (G.head a) p G.sink ∧ Positive f p := by
  by_cases h : G.head a = G.sink
  · exact ⟨[],h,by simp [Positive]⟩
  have ns : G.head a ≠ G.source := by
    obtain ⟨p,hp,_⟩ := prefix_pos hf ha
    have hu := (append (G:=G) (i:=G.source) (p:=p) (q:=[a]) (j:=G.head a)).mpr ⟨_,hp,by simp [follows]⟩
    exact ne_of_gt (lt_of_le_of_lt (range hu (by simp : a ∈ p ++ [a])).1 (G.order a))
  have ho : 0 < outMass G f (G.head a) := by
    rw [hf.2 _ ns h]
    exact ha.trans_le (in_ge hf.1 a)
  obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho.ne'
  split at hb
  · rename_i eq
    have pos := lt_of_le_of_ne (hf.1 b) (Ne.symm hb)
    obtain ⟨p,hp,pf⟩ := suffix_pos (a:=b) hf pos
    exact ⟨b::p,by rw [follows]; exact ⟨eq.symm,hp⟩,Positive.cons pos pf⟩
  · contradiction
termination_by v - (G.head a).val
decreasing_by
  have := G.order b
  omega

lemma through (hf : Flow G f) (ha : 0 < f a) (hp : follows G (G.head a) p j)
    (pf : Positive f p) :
    ∃ t ∈ paths G, Positive f t ∧ hasSegment t (a::p) := by
  obtain ⟨l,hl,pl⟩ := prefix_pos hf ha
  have suf {a : Fin e} (ha : 0 < f a) {p : List (Fin e)}
      (hp : follows G (G.head a) p j) (pf : Positive f p) :
      ∃ r, follows G j r G.sink ∧ Positive f r := by
    induction p generalizing a with
    | nil => rw [follows] at hp; rw [← hp]; exact suffix_pos hf ha
    | cons b p ih =>
      rw [follows] at hp
      exact ih (pf b (by simp)) hp.2 (fun c hc => pf c (by simp [hc]))
  obtain ⟨r,hr,pr⟩ := suf ha hp pf
  refine ⟨l ++ (a::p) ++ r, in_paths.mpr (append.mpr ⟨_,?_,hr⟩),
    (pl.append (Positive.cons ha pf)).append pr, ⟨l,r,rfl⟩⟩
  exact append.mpr ⟨_,hl,by rw [follows]; exact ⟨rfl,hp⟩⟩


lemma use_adj (h : follows G i p j) (h' : follows G i q k)
    (hs : ∀ a ∈ p, a ∈ q) : ∃ t, q = p ++ t := by
  induction p generalizing q i with
  | nil => exact ⟨q,rfl⟩
  | cons a p ih =>
    rw [follows] at h
    have ha := hs a (by simp)
    cases q with
    | nil => simp at ha
    | cons b q =>
      rw [follows] at h'
      have eq : a = b := (List.mem_cons.mp ha).resolve_right fun m =>
        (G.order b).not_ge ((range h'.2 m).1.trans_eq (h.1.symm.trans h'.1))
      subst b
      obtain ⟨t,ht⟩ := ih h.2 h'.2 fun c hc =>
        (List.mem_cons.mp (hs c (by simp [hc]))).resolve_left fun eq =>
          head_not_mem h.2 (eq ▸ hc)
      exact ⟨t,by simp [ht]⟩

lemma segment_iff (h : follows G i (a::p) j) (hq : q ∈ paths G) :
    hasSegment q (a::p) ↔ ∀ b ∈ a::p, b ∈ q := by
  constructor
  · rintro ⟨l,r,rfl⟩ b hb
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hb)))
  · intro hs
    obtain ⟨l,t,rfl⟩ := List.append_of_mem (hs a (by simp))
    obtain ⟨k,hl,hk⟩ := append.mp (in_paths.mp hq)
    have ik : i = k := by rw [follows] at h hk; exact h.1.trans hk.1.symm
    subst k
    have subset : ∀ b ∈ a::p, b ∈ a::t := by
      intro b hb
      exact (List.mem_append.mp (hs b hb)).resolve_left fun m =>
        (G.order b).not_ge ((range hl m).2.trans (range h hb).1)
    obtain ⟨r,hr⟩ := use_adj h hk subset
    exact ⟨l,r,by rw [List.append_assoc, ← hr]⟩

abbrev W (e : ℕ) := List (Fin e) → ℝ

def avg (G : AlignmentDAG v e) (w g : W e) : ℝ :=
  ∑ p ∈ paths G, w p * g p

def marg (G : AlignmentDAG v e) (w : W e) (a : Fin e) : ℝ :=
  avg G w (fun p => used p a)

def Realizes (G : AlignmentDAG v e) (w : W e) (f : Fin e → ℝ) : Prop :=
  (∀ p ∈ paths G, 0 ≤ w p) ∧ marg G w = f

variable {w z : W e}

def event (s : List (Fin e)) : W e := by
  classical
  exact fun p => if hasSegment p s then 1 else 0

lemma avg_mono (hw : Realizes G w f) {g h : W e} (hle : ∀ p ∈ paths G, g p ≤ h p) :
    avg G w g ≤ avg G w h :=
  Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hle p hp) (hw.1 p hp)

lemma out_avg (w : W e) (k : Fin v) :
    outMass G (marg G w) k = avg G w (fun p => outMass G (used p) k) := by
  unfold outMass
  unfold marg avg
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := paths G)]
  simp

lemma endpoint_balance (G : AlignmentDAG v e) (w : W e) (i : Fin v) :
    outMass G (marg G w) i - inMass G (marg G w) i =
    (∑ p ∈ paths G, w p) * ((if G.source = i then 1 else 0) - (if G.sink = i then 1 else 0)) := by
  have inn : inMass G (marg G w) i = avg G w (fun p => inMass G (used p) i) := by
    unfold inMass marg avg
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm (s := paths G)]
    simp
  rw [out_avg, inn]
  unfold avg
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← mul_sub, flow_balance (in_paths.mp hp)]

def restrict (P : PathLaw G) : W e := fun p => if p ∈ P.support then P.mass p else 0

lemma avg_restrict (P : PathLaw G) (g : W e) :
    avg G (restrict P) g = ∑ p ∈ P.support, P.mass p * g p := by
  unfold avg restrict
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have h : (paths G).filter (· ∈ P.support) = P.support := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨in_paths.mpr (P.valid p hp),hp⟩⟩
  rw [h]

lemma restrict_realizes (P : PathLaw G) : Realizes G (restrict P) (arcMarginal P) := by
  constructor
  · intro p _
    unfold restrict
    split
    · exact P.nonneg p (by assumption)
    · exact le_rfl
  · funext a
    rw [marg,avg_restrict]
    simp only [used, mul_ite, mul_one, mul_zero, arcMarginal]

lemma avg_event (P : PathLaw G) (s : List (Fin e)) :
    avg G (restrict P) (event s) = segmentMass P s := by
  rw [avg_restrict]
  simp only [segmentMass,event,mul_ite,mul_zero,mul_one]

lemma law_marginal (P : PathLaw G) : UnitFlow G (arcMarginal P) := by
  rw [← (restrict_realizes P).2]
  have tot : ∑ p ∈ paths G, restrict P p = 1 := by
    simpa [avg, P.total] using avg_restrict P (fun _ => 1)
  constructor
  · intro a
    apply Finset.sum_nonneg
    intro p hp
    apply mul_nonneg ((restrict_realizes P).1 p hp)
    simp only [used]
    split <;> norm_num
  · intro i
    rw [endpoint_balance,tot]
    by_cases h : i = G.source
    · simp [h,G.source_lt_sink.ne']
    · simp [Ne.symm h,h, eq_comm (a:=G.sink)]
      split <;> simp

lemma law_of_realizes (hf : UnitFlow G f) (hw : Realizes G w f) (s : List (Fin e)) :
    ∃ P : PathLaw G, (∀ a, arcMarginal P a = f a) ∧ segmentMass P s = avg G w (event s) := by
  have tot : ∑ p ∈ paths G, w p = 1 := by
    have b := endpoint_balance G w G.source
    rw [hw.2, hf.2] at b
    simpa [G.source_lt_sink.ne'] using b.symm
  let P : PathLaw G := ⟨paths G,w,hw.1,tot,fun _ hp => in_paths.mp hp⟩
  have avg_eq (g : W e) : avg G (restrict P) g = avg G w g := avg_restrict P g
  refine ⟨P,fun a => ?_,?_⟩
  · rw [← (restrict_realizes P).2, ← hw.2, marg, marg,avg_eq]
  · rw [← avg_event,avg_eq]

def support (f : Fin e → ℝ) := Finset.univ.filter (fun a => 0 < f a)

def cut (f : Fin e → ℝ) (m : ℝ) (p : List (Fin e)) (a : Fin e) := f a - m * used p a

lemma out_cut (G : AlignmentDAG v e) (f : Fin e → ℝ) (m : ℝ) (p : List (Fin e)) (i : Fin v) :
    outMass G (cut f m p) i = outMass G f i - m * outMass G (used p) i := by
  unfold outMass cut
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

lemma peel (hf : Flow G f) (hp : p ∈ paths G) (pf : Positive f p) :
    ∃ m : ℝ, 0 < m ∧ Flow G (cut f m p) ∧
      (support (cut f m p)).card < (support f).card := by
  have pne : p ≠ [] := by
    rintro rfl
    exact G.source_lt_sink.ne (in_paths.mp hp)
  have ne : p.toFinset.Nonempty := by simpa using pne
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image p.toFinset f ne
  have hm := pf b (List.mem_toFinset.mp hb)
  refine ⟨f b,hm,⟨?_,?_⟩,?_⟩
  · intro a
    by_cases ha : a ∈ p
    · simpa [cut, used, ha] using hmin a (List.mem_toFinset.mpr ha)
    · simpa [cut, used, ha] using hf.1 a
  · intro i hsrc hsnk
    have inn : inMass G (cut f (f b) p) i = inMass G f i - f b * inMass G (used p) i := by
      unfold inMass cut
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp
    rw [out_cut,inn,hf.2 i hsrc hsnk,(path_flow hp).2 i hsrc hsnk]
  · apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro a ha
      have lt := (Finset.mem_filter.mp ha).2
      have hu := (path_flow hp).1 a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold cut at lt; nlinarith⟩
    · intro h
      have bad := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))).2
      simp [cut,used,List.mem_toFinset.mp hb] at bad

def addPath (m : ℝ) (p : List (Fin e)) (w : W e) : W e := fun q =>
  (if q = p then m else 0) + w q

lemma avg_addPath (m : ℝ) (hp : p ∈ paths G) (w g : W e) :
    avg G (addPath m p w) g = m * g p + avg G w g := by
  simp [avg, addPath, add_mul, ite_mul, Finset.sum_add_distrib,hp]

lemma restore {m : ℝ} (hm : 0 < m) (hp : p ∈ paths G) (hw : Realizes G w (cut f m p)) :
    Realizes G (addPath m p w) f := by
  constructor
  · intro q hq
    exact add_nonneg (by split <;> simp [hm.le]) (hw.1 q hq)
  · funext a
    have eq := congrFun hw.2 a
    unfold marg at *
    rw [avg_addPath m hp,eq,cut]
    ring

lemma decompose {f : Fin e → ℝ} (hf : Flow G f) : ∃ w, Realizes G w f := by
  by_cases h : ∃ a, 0 < f a
  · obtain ⟨a, ha⟩ := h
    obtain ⟨p,hp,pf,_⟩ := through hf ha (p:=[]) (j:=G.head a) (by simp [follows]) (by simp [Positive])
    obtain ⟨m,hm,hcut,hlt⟩ := peel hf hp pf
    obtain ⟨w,hw⟩ := decompose hcut
    exact ⟨_,restore hm hp hw⟩
  · refine ⟨fun _ => 0,fun _ _ => le_rfl,?_⟩
    funext a
    have hz := le_antisymm (not_lt.mp (fun ha => h ⟨a,ha⟩)) (hf.1 a)
    simp [marg,avg,hz]
termination_by (support f).card

def blend (x : ℝ) (w z : W e) : W e := fun p => (1-x) * w p + x * z p

lemma avg_blend (G : AlignmentDAG v e) (x : ℝ) (w z g : W e) :
    avg G (blend x w z) g = (1-x)*avg G w g + x * avg G z g := by
  simp [avg, blend, add_mul, mul_assoc,Finset.sum_add_distrib, Finset.mul_sum]

lemma mix {x : ℝ} (hw : Realizes G w f) (hz : Realizes G z f)
    (hx : 0 ≤ x) (hy : x ≤ 1) : Realizes G (blend x w z) f := by
  constructor
  · intro p hp
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy) (hw.1 p hp)) (mul_nonneg hx (hz.1 p hp))
  · funext a
    have e₁ := congrFun hw.2 a
    have e₂ := congrFun hz.2 a
    unfold marg at *
    rw [avg_blend,e₁,e₂]
    ring

def leak (G : AlignmentDAG v e) (f : Fin e → ℝ) (a : Fin e) :=
  outMass G f (G.tail a) - f a

def excess (G : AlignmentDAG v e) (f : Fin e → ℝ) (a : Fin e) (p : List (Fin e)) :=
  f a - (p.map (leak G f)).sum

lemma leak_nn (hf : Flow G f) (a : Fin e) : 0 ≤ leak G f a :=
  sub_nonneg.mpr (out_ge hf.1 a)

lemma leaks_nn (hf : Flow G f) (p : List (Fin e)) : 0 ≤ (p.map (leak G f)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact leak_nn hf b

lemma through_le (hf : Flow G f) {b : Fin e} (hab : G.head a = G.tail b) :
    f a ≤ outMass G f (G.tail b) := by
  by_cases ha : 0 < f a
  · obtain ⟨p,hp,_⟩ := prefix_pos hf ha
    have hu := (append (G:=G) (i:=G.source) (p:=p) (q:=[a]) (j:=G.head a)).mpr ⟨_,hp,by simp [follows]⟩
    have ns : G.tail b ≠ G.source := by
      rw [← hab]
      exact ne_of_gt (lt_of_le_of_lt (range hu (by simp : a ∈ p ++ [a])).1 (G.order a))
    rw [hf.2 _ ns (G.sink_terminal b), ← hab]
    exact in_ge hf.1 a
  · exact (not_lt.mp ha).trans ((hf.1 b).trans (out_ge hf.1 b))

lemma excess_le (hf : Flow G f) (hs : follows G i (a::p) j) :
    ∀ b ∈ a::p, excess G f a p ≤ f b := by
  induction p generalizing a i with
  | nil => simp [excess]
  | cons b p ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact sub_le_self _ (leaks_nn hf _)
    · rw [follows] at hs
      have edge : G.head a = G.tail b := by have hh := hs.2; rw [follows] at hh; exact hh.1
      refine le_trans ?_ (ih hs.2 c h)
      simp only [excess, List.map_cons, List.sum_cons, leak]
      linarith [through_le hf edge]

lemma path_bounds (hs : follows G i (a::p) j) (hq : q ∈ paths G) :
    excess G (used q) a p ≤ event (a::p) q ∧
      ∀ b ∈ a::p, event (a::p) q ≤ used q b := by
  classical
  have bound := excess_le (path_flow hq) hs
  by_cases h : hasSegment q (a::p)
  · have all := (segment_iff hs hq).mp h
    refine ⟨?_,fun b hb => ?_⟩
    · simpa [used, event, h, all a (by simp)] using bound a (by simp)
    · simp [event,h,used,all b hb]
  · have m := mt (segment_iff hs hq).mpr h
    push Not at m
    obtain ⟨c,hc,hn⟩ := m
    refine ⟨?_,fun b _ => ?_⟩
    · simpa [event,h,used,hn] using bound c hc
    · simp [event,h,used]; split <;> simp

lemma avg_excess (G : AlignmentDAG v e) (w : W e) (a : Fin e) (p : List (Fin e)) :
    avg G w (fun q => excess G (used q) a p) = excess G (marg G w) a p := by
  have sub (g h : W e) : avg G w (fun q => g q - h q) = avg G w g - avg G w h := by
    simp [avg,mul_sub,Finset.sum_sub_distrib]
  have su (p : List (Fin e)) :
      avg G w (fun q => (p.map (leak G (used q))).sum) = (p.map (leak G (marg G w))).sum := by
    induction p with
    | nil => simp [avg]
    | cons b p ih =>
      have add (g h : W e) : avg G w (fun q => g q + h q) = avg G w g + avg G w h := by
        simp [avg,mul_add,Finset.sum_add_distrib]
      simp only [List.map_cons,List.sum_cons]
      rw [add,ih]
      congr 1
      unfold leak
      rw [sub,out_avg]
      rfl
  unfold excess
  rw [sub,su]
  rfl

lemma weight_bounds (hw : Realizes G w f) (hs : follows G i (a::p) j) :
    max 0 (excess G f a p) ≤ avg G w (event (a::p)) ∧
      ∀ b ∈ a::p, avg G w (event (a::p)) ≤ f b := by
  rw [← hw.2, ← avg_excess]
  refine ⟨max_le ?_ (avg_mono hw fun q hq => (path_bounds hs hq).1),fun b hb => ?_⟩
  · apply Finset.sum_nonneg
    intro q hq
    apply mul_nonneg (hw.1 q hq)
    unfold event
    split <;> norm_num
  · exact avg_mono hw fun q hq => (path_bounds hs hq).2 b hb

lemma upper {f : Fin e → ℝ} (hf : Flow G f) (hs : follows G i (a::p) j)
    (c : ℝ) (hc : ∀ b ∈ a::p, c ≤ f b) (hit : ∃ b ∈ a::p, f b = c) :
    ∃ w, Realizes G w f ∧ avg G w (event (a::p)) = c := by
  by_cases h : 0 < c
  · have pf : Positive f (a::p) := fun b hb => h.trans_le (hc b hb)
    obtain ⟨q,hq,pp,hseg⟩ := through hf (pf a (by simp)) (p:=p) (j:=j)
      (by rw [follows] at hs; exact hs.2) (fun b hb => pf b (by simp [hb]))
    obtain ⟨m,hm,hcut,hlt⟩ := peel hf hq pp
    have use : ∀ b ∈ a::p, cut f m q b = f b - m := fun b hb => by
      simp [cut, used, (segment_iff hs hq).mp hseg b hb]
    obtain ⟨b,hb,eq⟩ := hit
    obtain ⟨w,hw,avgw⟩ := upper hcut hs (c-m) (fun b hb => by
      rw [use b hb]; linarith [hc b hb])
      ⟨b,hb,by rw [use b hb,eq]⟩
    exact ⟨_,restore hm hq hw,by rw [avg_addPath m hq,avgw]; simp [event,hseg]⟩
  · obtain ⟨w,hw⟩ := decompose hf
    obtain ⟨b,hb,eq⟩ := hit
    have bounds := weight_bounds hw hs
    exact ⟨w,hw,le_antisymm ((bounds.2 b hb).trans_eq eq)
      ((not_lt.mp h).trans ((le_max_left ..).trans bounds.1))⟩
termination_by (support f).card

lemma last_leak (h : ∃ b ∈ p, 0 < leak G f b) :
    ∃ l b r, p = l ++ b::r ∧ 0 < leak G f b ∧ ∀ c ∈ r, leak G f c ≤ 0 := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    by_cases h' : ∃ b ∈ p, 0 < leak G f b
    · obtain ⟨l,b,r,rfl,hb,hr⟩ := ih h'
      exact ⟨a::l,b,r,rfl,hb,hr⟩
    · obtain ⟨b,hb,hpos⟩ := h
      have eq := (List.mem_cons.mp hb).resolve_right fun m => h' ⟨b,m,hpos⟩
      subst b
      exact ⟨[],a,p,rfl,hpos,fun c hc => not_lt.mp (fun hp => h' ⟨c,hc,hp⟩)⟩

lemma outlet (hf : Flow G f) (h : 0 < leak G f a) :
    ∃ b, G.tail b = G.tail a ∧ b ≠ a ∧ 0 < f b := by
  by_contra! hn
  have eq : outMass G f (G.tail a) = f a := by
    unfold outMass
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne
      split
      · rename_i e
        exact le_antisymm (hn b e ne) (hf.1 b)
      · rfl
    · simp
  simp [leak, eq] at h

lemma tail_inj (h : follows G i p j) {a b : Fin e} (ha : a ∈ p) (hb : b ∈ p)
    (e : G.tail a = G.tail b) : a = b := by
  induction p generalizing i with
  | nil => simp at ha
  | cons c p ih =>
    rw [follows] at h
    rcases List.mem_cons.mp ha with rfl | ma
    · rcases List.mem_cons.mp hb with rfl | mb
      · rfl
      · exact False.elim ((G.order a).not_ge ((range h.2 mb).1.trans_eq e.symm))
    · rcases List.mem_cons.mp hb with rfl | mb
      · exact False.elim ((G.order b).not_ge ((range h.2 ma).1.trans_eq e))
      · exact ih h.2 ma mb

lemma leak_cut (G : AlignmentDAG v e) (f : Fin e → ℝ) (m : ℝ) (q : List (Fin e)) (a : Fin e) :
    leak G (cut f m q) a = leak G f a - m * leak G (used q) a := by
  unfold leak
  rw [out_cut]
  unfold cut
  ring

lemma excess_cut (G : AlignmentDAG v e) (f : Fin e → ℝ) (m : ℝ) (q : List (Fin e))
    (a : Fin e) (p : List (Fin e)) :
    excess G (cut f m q) a p = excess G f a p - m * excess G (used q) a p := by
  have eq : (p.map (leak G (cut f m q))).sum =
      (p.map (leak G f)).sum - m * (p.map (leak G (used q))).sum := by
    induction p with
    | nil => simp
    | cons b p ih =>
      simp only [List.map_cons,List.sum_cons,ih,leak_cut]
      ring
  unfold excess
  rw [eq,cut]
  ring

/-- A positive route follows the segment until the last available diversion.
The contribution of that route to the excess is zero. -/
lemma divert (hf : Flow G f) (hs : follows G i (a::p) j)
    (pf : Positive f (a::p)) (h : ∃ b ∈ p, 0 < leak G f b) :
    ∃ q ∈ paths G, Positive f q ∧ event (a::p) q = 0 ∧ excess G (used q) a p = 0 := by
  obtain ⟨l,b,r,rfl,hb,hr⟩ := last_leak h
  obtain ⟨d,hd,ne,pd⟩ := outlet hf hb
  have hs' := hs
  rw [follows] at hs'
  obtain ⟨k,hl,hb'⟩ := append.mp hs'.2
  rw [follows] at hb'
  have route : follows G (G.head a) (l ++ [d]) (G.head d) :=
    append.mpr ⟨_,hl,by simp [follows,hd,hb'.1]⟩
  have pl : Positive f (l ++ [d]) := by
    intro c hc
    rcases List.mem_append.mp hc with cl | cd
    · exact pf c (by simp [cl])
    · simpa [List.mem_singleton.mp cd] using pd
  obtain ⟨q,hq,pq,sq⟩ := through hf (pf a (by simp)) route pl
  have full : follows G i (a::(l ++ [d])) (G.head d) := by
    rw [follows]
    exact ⟨hs'.1,route⟩
  have keep := (segment_iff full hq).mp sq
  have miss : b ∉ q := fun m =>
    ne (tail_inj (in_paths.mp hq) (keep d (by simp)) m hd)
  have skip : event (a::(l ++ b::r)) q = 0 := by
    have no : ¬hasSegment q (a::(l ++ b::r)) :=
      fun y => miss ((segment_iff hs hq).mp y b (by simp))
    simp [event,no]
  refine ⟨q,hq,pq,skip,le_antisymm ((path_bounds hs hq).1.trans_eq skip) ?_⟩
  have left : (l.map (leak G (used q))).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    have use : used q c = 1 := by simp [used,keep c (by simp [hc])]
    exact le_antisymm (sub_nonpos.mpr ((out_le_one (in_paths.mp hq) _).trans_eq use.symm))
      (leak_nn (path_flow hq) c)
  have right : (r.map (leak G (used q))).sum = 0 := by
    obtain ⟨m,hm,cutpos,_⟩ := peel hf hq pq
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    have h₁ := leak_nn cutpos c
    rw [leak_cut] at h₁
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hr c hc]) hm)
      (leak_nn (path_flow hq) c)
  have use : used q a = 1 := by simp [used,keep a (by simp)]
  simp only [excess, List.map_append,List.sum_append,left,List.map_cons,List.sum_cons,right,use]
  have bound : leak G (used q) b ≤ 1 := by
    unfold leak
    simp [used,miss]
    exact out_le_one (in_paths.mp hq) _
  linarith

lemma lower {f : Fin e → ℝ} (hf : Flow G f) (hs : follows G i (a::p) j) :
    ∃ w, Realizes G w f ∧ avg G w (event (a::p)) = max 0 (excess G f a p) := by
  by_cases pf : Positive f (a::p)
  · by_cases h : ∃ b ∈ p, 0 < leak G f b
    · obtain ⟨q,hq,pq,skip,zero⟩ := divert hf hs pf h
      obtain ⟨m,hm,cutpos,hlt⟩ := peel hf hq pq
      obtain ⟨w,hw,att⟩ := lower cutpos hs
      exact ⟨_,restore hm hq hw,by rw [avg_addPath m hq,att,excess_cut,zero,skip]; simp⟩
    · have noLeak : (p.map (leak G f)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
        exact le_antisymm (not_lt.mp fun hh => h ⟨b,hb,hh⟩) (leak_nn hf b)
      obtain ⟨w,hw⟩ := decompose hf
      have bound := weight_bounds hw hs
      refine ⟨w,hw,le_antisymm ?_ bound.1⟩
      simpa [excess,noLeak,max_eq_right (hf.1 a)] using bound.2 a (by simp)
  · unfold Positive at pf
    push Not at pf
    obtain ⟨b,hb,hn⟩ := pf
    obtain ⟨w,hw⟩ := decompose hf
    have bound := weight_bounds hw hs
    exact ⟨w,hw,le_antisymm (((bound.2 b hb).trans hn).trans (le_max_left ..)) bound.1⟩
termination_by (support f).card

lemma unit (hf : UnitFlow G f) : Flow G f := by
  refine ⟨hf.1,fun i ns nt => sub_eq_zero.mp ?_⟩
  simpa only [ns,nt,ite_false] using hf.2 i

lemma interpolate {g : W e} {x : ℝ} (hw : Realizes G w f) (hz : Realizes G z f)
    (h₁ : avg G w g ≤ x) (h₂ : x ≤ avg G z g) :
    ∃ t, Realizes G t f ∧ avg G t g = x := by
  rcases h₁.eq_or_lt with eq|lt
  · exact ⟨w,hw,eq⟩
  have pos := sub_pos.mpr (lt.trans_le h₂)
  let α := (x - avg G w g) / (avg G z g - avg G w g)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr h₁) pos.le
  have hβ : α ≤ 1 := (div_le_one pos).mpr (by linarith)
  refine ⟨_,mix hw hz hα hβ,?_⟩
  rw [avg_blend]
  unfold α
  field_simp
  ring

end Routing

open Routing

theorem alignment_flow_representation {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ) :
    UnitFlow G f ↔ ∃ P : PathLaw G, ∀ a, arcMarginal P a = f a := by
  constructor
  · intro hf
    obtain ⟨w,hw⟩ := decompose (unit hf)
    obtain ⟨P,hP,_⟩ := law_of_realizes hf hw []
    exact ⟨P,hP⟩
  · rintro ⟨P,hP⟩
    rw [← funext hP]
    exact law_marginal P

theorem additive_arc_score {v e : ℕ} {G : AlignmentDAG v e}
    (P : PathLaw G) (score : Fin e → ℝ) :
    (∑ p ∈ P.support, P.mass p * (p.map score).sum) =
      ∑ a : Fin e, arcMarginal P a * score a := by
  unfold arcMarginal
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (t := P.support)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← used_sum (P.valid p hp),Finset.mul_sum]
  simp [used, ite_mul,mul_ite]

theorem anchored_segment_interval {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ)
    (hf : UnitFlow G f) (first : Fin e) (rest : List (Fin e))
    (i j : Fin v) (hs : follows G i (first :: rest) j)
    (cap : ℝ) (hcap : ∀ a ∈ first :: rest, cap ≤ f a)
    (hattain : ∃ a ∈ first :: rest, f a = cap) :
    let low := max 0 (f first - (rest.map (fun a => outMass G f (G.tail a) - f a)).sum)
    {x : ℝ | ∃ P : PathLaw G, (∀ a, arcMarginal P a = f a) ∧
       segmentMass P (first :: rest) = x} = Set.Icc low cap := by
  ext x
  constructor
  · rintro ⟨P,hP,rfl⟩
    have hw : Realizes G (restrict P) f := by rw [← funext hP]; exact restrict_realizes P
    obtain ⟨a,ha,eq⟩ := hattain
    obtain ⟨lo,hi⟩ := weight_bounds hw hs
    rw [← avg_event]
    exact ⟨lo,(hi a ha).trans_eq eq⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨w,hw,hw'⟩ := lower (unit hf) hs
    obtain ⟨z,hz,hz'⟩ := upper (unit hf) hs cap hcap hattain
    obtain ⟨t,ht,ht'⟩ := interpolate hw hz (hw'.trans_le lo) (hi.trans_eq hz'.symm)
    rw [← ht']
    exact law_of_realizes hf ht _


/-- Sharp ranges under any finite family of linear constraints on arc marginals. -/
theorem sharp_linear_range {v e r : ℕ} (G : AlignmentDAG v e)
    (C : Fin r → Fin e → ℝ) (d : Fin r → ℝ) (g : Fin e → ℝ)
    (feasible : ∃ f, UnitFlow G f ∧ ∀ i, ∑ a, f a * C i a = d i) :
    ∃ lo hi, (UnitFlow G lo ∧ ∀ i, ∑ a, lo a * C i a = d i) ∧
      (UnitFlow G hi ∧ ∀ i, ∑ a, hi a * C i a = d i) ∧
      {x : ℝ | ∃ P : PathLaw G, (∀ i, ∑ a, arcMarginal P a * C i a = d i) ∧
        (∑ p ∈ P.support, P.mass p * (p.map g).sum) = x} =
        Set.Icc (∑ a, lo a * g a) (∑ a, hi a * g a) := by
  let S := {f | UnitFlow G f ∧ ∀ i, ∑ a, f a * C i a = d i}
  let cost := fun f : Fin e → ℝ => ∑ a, f a * g a
  have closed : IsClosed S := by
    unfold S UnitFlow
    rw [Set.ofPred_and, Set.ofPred_and]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      unfold outMass inMass
      apply Continuous.sub
      · apply continuous_finsetSum
        intro a _
        by_cases h : G.tail a = i <;> simp [h] <;> fun_prop
      · apply continuous_finsetSum
        intro a _
        by_cases h : G.head a = i <;> simp [h] <;> fun_prop
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      exact isClosed_eq (by fun_prop) continuous_const
  have compact : IsCompact S := by
    apply (isCompact_Icc (a:=(0 : Fin e → ℝ)) (b:=1)).of_isClosed_subset closed
    rintro f ⟨hf,_⟩
    refine ⟨hf.1, fun a => ?_⟩
    obtain ⟨P,hP⟩ := (alignment_flow_representation G f).mp hf
    change f a ≤ 1
    rw [← hP a,← P.total]
    apply Finset.sum_le_sum
    intro p hp
    split
    · exact le_rfl
    · exact P.nonneg p hp
  have cont : Continuous cost := by unfold cost; fun_prop
  obtain ⟨lo,hlo,low⟩ := compact.exists_isMinOn feasible cont.continuousOn
  obtain ⟨hi,hhi,high⟩ := compact.exists_isMaxOn feasible cont.continuousOn
  refine ⟨lo,hi,hlo,hhi,?_⟩
  ext x
  constructor
  · rintro ⟨P,hP,rfl⟩
    rw [additive_arc_score]
    have hs : arcMarginal P ∈ S := ⟨law_marginal P,hP⟩
    exact ⟨low hs, high hs⟩
  · rintro ⟨hl,hu⟩
    change cost lo ≤ x at hl
    change x ≤ cost hi at hu
    obtain ⟨t,ht,ht',eq⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*cost lo + t*cost hi = x := by
      rcases hl.eq_or_lt with eq|lt
      · exact ⟨0, le_rfl, zero_le_one, by simp [eq]⟩
      have pos := sub_pos.mpr (lt.trans_le hu)
      refine ⟨(x-cost lo)/(cost hi-cost lo), div_nonneg (sub_nonneg.mpr hl) pos.le,
        (div_le_one pos).mpr (by linarith),?_⟩
      field_simp
      ring
    let f := fun a => (1-t)*lo a + t*hi a
    have linear (k : Fin e → ℝ) :
        ∑ a, f a * k a = (1-t)*(∑ a, lo a * k a) + t*(∑ a, hi a * k a) := by
      simp [f, add_mul, mul_assoc,Finset.sum_add_distrib, Finset.mul_sum]
    have flow : UnitFlow G f := by
      refine ⟨fun a => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hlo.1.1 a))
        (mul_nonneg ht (hhi.1.1 a)),fun i => ?_⟩
      have outs := linear (fun a => if G.tail a = i then 1 else 0)
      have ins := linear (fun a => if G.head a = i then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at outs ins
      have h₁ := hlo.1.2 i
      have h₂ := hhi.1.2 i
      unfold outMass inMass at *
      rw [outs,ins]
      linear_combination (1-t)*h₁ + t*h₂
    obtain ⟨P,hP⟩ := (alignment_flow_representation G f).mp flow
    refine ⟨P,fun i => ?_,?_⟩
    · rw [funext hP,linear,hlo.2 i,hhi.2 i]
      ring
    · rw [additive_arc_score,funext hP,linear]
      exact eq

end AlignmentConfidence
