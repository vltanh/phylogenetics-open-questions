# Research record for `rasmussen2003.1`

## Original formulation

Section 4.2, p. 10, raises multiple-point and uniform crossover as alternatives to arithmetic position crossover. The velocity rule and breeding probability are separate. Section 3.1 and Fig. 1 specify fixed match, insert and silent delete states, normalized outgoing transition rows, and normalized alphabet distributions at the emitting states. Section 5 and Fig. 3 use a raw particle position containing the allowed transition and emission weights. During each iteration the method normalizes a copy for fitness evaluation, then moves and breeds the original positions. Section 6.3 gives initialization settings, including coordinates sampled uniformly in the unit interval. The source establishes search bounds and row constraints without specifying fallback behavior for zero rows. [Rasmussen and Krink (2003), §§3–6](https://doi.org/10.1016/s0303-2647(03)00131-x)

The replacement acts at `breed P` in Fig. 3. It uses complementary masks that are constant on the coordinates of each row. Both children inherit complete raw rows. The evaluated copy subsequently inherits the corresponding normalized rows. A row-ordered mask changes parent at the chosen boundaries for multiple-point crossover. Independent fair choices per row give uniform crossover. Both use the original move/evaluate order and can replace the position crossover alone.

## Prior work

- Løvbjerg, Rasmussen and Krink use arithmetic position crossover in the precursor swarm hybrid, then recombine velocities separately. Their tests are numerical optimization examples. [Løvbjerg et al. (2001), §2, p. 470](https://www.lovbjerghome.dk/Morten/EvaLife/ML_GECCO2001_PSO_with_breeding.pdf#page=2)
- Won et al. exchange blocks of states in a GA that also learns the HMM topology. Kumar et al. Eqs. (3)–(4) exchange corresponding transition and emission rows between stochastic HMMs. The draft applies those precedents to the specific raw swarm representation, gives a necessity result for scalar masks, and checks absorption from the start. [Won et al. (2007), Genetic operators for Block-HMM and Fig. 3](https://doi.org/10.1186/1471-2105-8-357), [Kumar et al. (2011), Crossover, Eqs. (3)–(4)](https://serjice.webs.upv.es/publications/sandeep-flairs11/sandeep-flairs11.pdf#page=4)
- Sun et al. (2012) report a quantum-behaved swarm with a diversity control strategy. Their accessible abstract gives the optimization approach and its benchmarks. Sun et al. (2014) give their complete random-drift and diversity-guided updates. Those are different training procedures from replacing only the breeding step in Rasmussen–Krink. [Sun et al. (2012), abstract](https://doi.org/10.1016/j.ins.2010.11.014), [Sun et al. (2014), §§3–4 and Algorithm 1](https://doi.org/10.1109/TCBB.2013.148)
- The graph argument for safe termination is related to closed recurrent sets in finite Markov decision processes. The two choices here are the parents' transition rows and a mask fixes a choice at each state. The test decides whether *every* fixed row mask terminates from the given start and produces one failing mask when possible. [de Alfaro (1997), §3.3](https://wcl.cs.rpi.edu/pilots/library/papers/TAGGED/4375-de%20Alfaro%20%281997%29%20-%20Formal%20Verification%20of%20Probabilistic%20Systems.pdf#page=55)

The repository catalogue, earlier packages, pinned PR label audit, and GitHub pull request searches across all states for the stable ID, author names and crossover terms yielded no earlier direct result here. The GA–HMM literature establishes antecedents for row exchange. The reported theory supplies the actual breeding operator for this PSO–EA representation. Controlled empirical comparisons with arithmetic crossover remain open.

## Lean and finite replay

| Paper | Lean declaration in `RowCrossover` |
| --- | --- |
| Theorem 1, characterization of masks | `row_mask_characterization` |
| Theorem 1, complementary masks and bounds | `complementary_masks_and_bounds` |
| Theorem 2, characterization of safe parental pairs | `all_masks_end_iff_no_reachable_trap` |
| Theorem 2 proof, each deletion preserves all traps | `deletion_preserves_traps` |
| Theorem 2 proof, fixed point is the greatest trap | `stable_deletion_is_greatest` |

The Lean statements use the support-graph condition for absorption. The paper proves its equivalence with almost-sure termination and analyzes the queued implementation. The Python replay tests crossover on rational synthetic rows and compares the trap algorithm and its failing masks to independent exhaustive enumeration. The draft contains no study of alignment quality or convergence.
