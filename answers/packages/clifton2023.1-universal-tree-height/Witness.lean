module
public import UniversalHeight

@[expose] public section
namespace UniversalHeight
open LeafGrowth

/-- Enumerate unordered rooted binary trees in increasing daughter size.
At equal size the numeric shape code chooses an orientation. -/
def shapes : (n:ℕ) → List Tree
  | 0=>[]
  | 1=>[.leaf]
  | n+2=>(List.range ((n+2)/2)).attach.flatMap fun i=>
      (shapes (i.val+1)).flatMap fun a=> (shapes (n+2-(i.val+1))).filterMap fun b=>
        if i.val+1=n+2-(i.val+1) ∧ code b < code a then none else some (.node a b)
termination_by n=>n
decreasing_by all_goals have hi:=List.mem_range.mp i.property;omega

/-- Each labelled orientation represents the same unlabelled shape as a member
of the enumerated layer on its actual number of leaves. -/
theorem shapes_complete (T:Tree) : ∃ S∈shapes (leaves T),code T=code S := by
  induction T with
  | leaf=>exact ⟨.leaf,by simp [leaves,shapes],rfl⟩
  | node l r il ir=>
    obtain ⟨a,ma,ea⟩:=il
    obtain ⟨b,mb,eb⟩:=ir
    have step (a b:Tree) (u v:ℕ) (hp:0<u) (ord:u≤v) (tie:u=v → code a≤code b)
        (ma:a∈shapes u) (mb:b∈shapes v) : LeafGrowth.Tree.node a b∈shapes (u+v) := by
      have total:u+v=u+v-2+2:=by omega
      rw [total,shapes,List.mem_flatMap]
      let i : {i // i∈List.range ((u+v-2+2)/2)} := ⟨u-1,List.mem_range.mpr (by omega)⟩
      refine ⟨i,List.mem_attach ..,List.mem_flatMap.mpr ⟨a,?_,List.mem_filterMap.mpr ⟨b,?_,?_⟩⟩⟩
      · simpa [i,show u-1+1=u by omega] using ma
      · simpa [i,show u+v-2+2-(u-1+1)=v by omega] using mb
      · simp [i,show u-1+1=u by omega,show u+v-2+2-u=v by omega];omega
    by_cases ord:leaves l<leaves r ∨ (leaves l=leaves r ∧ code a≤code b)
    · exact ⟨.node a b,step a b _ _ (leaves_pos l) (by omega) (by omega) ma mb,by simp [code,ea,eb]⟩
    · refine ⟨.node b a,?_,by simp [code,ea,eb,fork_comm]⟩
      rw [leaves,Nat.add_comm];exact step b a _ _ (leaves_pos r) (by omega) (by omega) mb ma

/-- Boolean display, recursing down the host. -/
def checkHost : Tree→Tree→Bool
  | .leaf,.leaf=>true
  | .leaf,.node _ _=>false
  | .node l r,s=>match s with
    | .leaf=>true
    | .node a b=>checkHost l s || checkHost r s ||
        (checkHost l a && checkHost r b) || (checkHost l b && checkHost r a)
termination_by structural H _=>H

def displays (s h:Tree) := checkHost h s

theorem displays_sound {S H:Tree} (yes:displays S H=true) : Emb S H := by
  induction H generalizing S with
  | leaf=>cases S with
    | leaf=>exact .leaf _
    | node=>simp [displays,checkHost] at yes
  | node l r il ir=>cases S with
    | leaf=>exact .leaf _
    | node a b=>
      simp only [displays,checkHost,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with ((hl|hr)|⟨hl,hr⟩)|⟨hl,hr⟩
      · exact .left (il hl)
      · exact .right (ir hr)
      · exact .branch (il hl) (ir hr)
      · exact .flip (il hl) (ir hr)

theorem universal_of_shapes {n H} (ok : (shapes n).all (fun s=>displays s H)=true) :
    Universal n H := by
  intro t ht
  obtain ⟨s,ms,eq⟩:=shapes_complete t
  rw [ht] at ms
  have es:=displays_sound (List.all_eq_true.mp ok s ms)
  exact (emb_iff ..).mpr (eq ▸ (emb_iff ..).mp es)

def cherry : Tree := .node .leaf .leaf
def balancedFour : Tree := .node cherry cherry
def fourHost : Tree := .node .leaf (.node .leaf balancedFour)

/-- Depth clipping can destroy universality in an arbitrary host: its sole
balanced four-tip restriction occurs below two pendant branching vertices. -/
theorem arbitrary_clip_fails : Universal 4 fourHost ∧ ¬Universal 4 (clip 3 fourHost) := by
  refine ⟨universal_of_shapes (by decide +kernel),?_⟩
  intro u
  have bad : code balancedFour∉deck (clip 3 fourHost):=by decide +kernel
  exact bad ((emb_iff ..).mp (u balancedFour (by decide)))

def twelveHost : Tree := (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))) (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf))))) (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem num_twelve : (shapes 12).length=451 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twelve_checked : (shapes 12).all (fun s=>displays s twelveHost)=true := by decide +kernel

theorem twelve_witness : leaves twelveHost=28 ∧ height twelveHost=11 ∧ Universal 12 twelveHost :=
  ⟨by decide,by decide,universal_of_shapes twelve_checked⟩

def thirteenHost : Tree := (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node (.node .leaf .leaf) (.node .leaf .leaf))))) (.node .leaf (.node (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node .leaf .leaf))) (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem num_thirteen : (shapes 13).length=983 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem thirteen_checked : (shapes 13).all (fun s=>displays s thirteenHost)=true := by decide +kernel

theorem thirteen_witness : leaves thirteenHost=30 ∧ height thirteenHost=12 ∧ Universal 13 thirteenHost :=
  ⟨by decide,by decide,universal_of_shapes thirteen_checked⟩

end UniversalHeight
