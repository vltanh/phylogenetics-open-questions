# Containing and reflecting a full triplet profile can require different levels

This draft advances [to2009.2](../../../questions/to2009.2.json). The input is the full triplet profile of some rooted binary network. A containing network may display additional triplets. A reflecting network must display exactly the input profile.

- A five-taxon profile has minimum containing level **2** and minimum reflecting level **3**. The package gives both explicit witnesses and a reproducible obstruction to a level-two reflector. Replacing any taxon with a rooted binary tree preserves the gap.
- The two optima agree whenever the minimum containing level is zero or one and the input is reflective.
- The minimum containing level factors over the canonical SN hierarchy. If the largest number of children of any node in that hierarchy is $b$, an optimum containing network can be constructed in $2^{O(b\log(b+1))}\operatorname{poly}(n)$ time.

The unrestricted complexity on reflective inputs remains open in this investigation. See the [draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).

## Source comparison

| Primary source | Exact scope |
| --- | --- |
| [To and Habib (2009), author manuscript](https://arxiv.org/abs/0901.1657) | Section 1 asks about minimizing the level among consistent networks on extremely dense inputs. Section 2 uses rooted binary DAGs and defines consistency by triplet subdivision. |
| [van Iersel and Kelk (2011), Algorithmica](https://doi.org/10.1007/s00453-009-9333-0) | Section 5, Theorem 4, computes the minimum level under exact reflection for a fixed cap. Section 5.2, Observation 3 and Lemma 4, give the maximal SN hierarchy of a full profile. The five-taxon example separates that objective from the requested containment objective. The manuscript reconciles their three-exit normalization with the original definition. |
| [Habib and To (2012)](https://doi.org/10.1142/S0219720012500138) | Theorem 2 gives polynomial-time construction at each fixed cap for dense inputs. The exponent depends on the cap, which leaves the problem with unbounded optimum open. |
| [van Iersel and Kelk (2011), When Two Trees Go to War](https://arxiv.org/abs/1004.5332) | Theorems 2–3 and Corollary 4 give NP-hardness and APX-hardness for the dense union of two binary trees' triplets. The reduction does not provide that this union equals the exact display profile of a network. |
| [Gambette, Berry and Paul (2008)](https://igm.univ-mlv.fr/~gambette/2008GambetteBerryPaul.pdf) | Section 4 gives a level-one exact-profile recognition approach and uses “extremely dense for a level” with an additional minimum-level condition. It does not supply the unbounded containment classification asked here. |

The catalogue search found the [dense hardness record](../../../questions/to2009.1.json) and [fixed-cap local-density package](../to2009.6-local-triplet-density) for other variants. Open and closed PR searches found [PR 629](https://github.com/vltanh/phylogenetics-open-questions/pull/629) on sparse local density, [PR 634](https://github.com/vltanh/phylogenetics-open-questions/pull/634) on uniqueness and counts, and no exact match under this ID.

## Checks and Lean

Run `python3 checks/verify.py`. The verifier checks the two witnesses with independent switching-tree and directed-path implementations, enumerates all 105 binary trees on five taxa to verify the compact switching-square certificate, and checks the attachment result over 2,386 subsets. It also reconstructs all seven nonempty three-taxon profiles and a 24-taxon reflective input of arity three. The optional `--exhaustive` switch checks all 942,060 topologically ordered DAGs on the five labeled taxa with zero, one or two reticulations.

The pinned draft Lean project and [standalone Palomar archive](submission/palomar-source.tar.gz) contain eight corresponding Challenge and Solution targets. All library proofs, including the transfer of the published SN structural result, remain unfinished. Lean elaboration and Comparator were deferred.

The-Anh Vu-Le directed the investigation. OpenAI Codex developed the proof, certificate, implementation, manuscript and Lean draft. Thu-Hien To and Michel Habib posed the original question.
