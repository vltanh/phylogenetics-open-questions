module

public import TerminalCompression.Defs

public section

namespace TerminalCompressionChallenge

open TerminalCompression

theorem eligible_heads_eq {n : ℕ} {G : Net n} (hg : rooted G) {u v : ℕ}
    (he : (u,v) ∈ eligible G) : headOf G u = headOf G v := by
  sorry

theorem cluster_at_representative {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ}
    (hv : v ∈ G.verts) : cluster (comp G) (headOf G v) = cluster G v := by
  sorry

theorem cluster_preservation {n : ℕ} {G : Net n} (hg : rooted G) :
    clusters (comp G) = clusters G := by
  sorry

theorem terminal_classes_injective {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) :
    Set.InjOn (headOf G) (↑(insert G.root (Finset.univ.image G.leaf)) : Set ℕ) := by
  sorry

theorem splice_lift (headPorts tailPorts : List ℕ) (next prev : ℕ)
    (hn : next ∉ headPorts) (hp : prev ∉ tailPorts) :
    after (headPorts ++ [next]) next ++ after (tailPorts ++ [prev]) prev = headPorts ++ tailPorts := by
  sorry

theorem lift_splice_endpoint (w : List ℕ) (marker : ℕ) (has : marker ∈ w) :
    cyclicEq w (after w marker ++ [marker]) := by
  sorry

theorem project_apex_order {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) :
    project G R (apex G) = (R (apex G)).map (headOf G) ∧
      (project G R (apex G)).Nodup ∧
      (project G R (apex G)).toFinset = insert (comp G).root (Finset.univ.image (comp G).leaf) := by
  sorry

end TerminalCompressionChallenge
