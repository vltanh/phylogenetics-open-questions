# Source audit

Morrison, Abstract and pp. 1006–1007, studies an alternating ratchet whose
weighted search starts from the preceding unweighted result. His proposed
improvements include recording previous island visits, limiting expensive
weighted searches and shortening swapping after finding a better tree.
GARLI was faster on 18 of the 20 source datasets. The draft replaces the
computational stopping rule with a count of accepted moves and spells out
the exact state used to recognize reuse. [Morrison](https://doi.org/10.1080/10635150701779808)

Vos, pp. 368–370, uses a likelihood ratchet controlled through PAUP*.
Fleischmann et al., Methods p. 771, use the later PRAP 2.0 implementation of
the Morrison ratchet, with 25% character upweighting, SPR, ten iterations and
one retained weighted tree. That application documents a concrete revised
implementation. It gives no comparative GARLI timing or guarantee for
skipping previously visited islands. [Vos](https://doi.org/10.1080/10635150390196993) ·
[Fleischmann et al.](https://doi.org/10.1016/j.ympev.2010.03.009)

Hordijk and Gascuel, pp. 4338–4342, develop SPR likelihood approximations for
prioritizing moves. Whidden et al., Methods and Fig. 1, hash individual
topologies during NNI exploration and screen through partial branch
optimization. That search works at fixed data weights and aims to discover
a high-likelihood set. The draft transports bounds across changed weights
and preserves the decisions in a deterministic capped search.
[Hordijk and Gascuel](https://doi.org/10.1093/bioinformatics/bti713) ·
[Whidden et al.](https://doi.org/10.1093/sysbio/syz047)

Kishino, Miyata and Hasegawa's resampling of estimated log likelihoods
evaluates changed site multiplicities using the earlier fitted parameters.
The draft uses this as a lower bound for the same topology and adds a
certified upper bound. The sharpness statement is over the relaxation
defined by previous profile bounds and individual pattern caps.
[Kishino et al.](https://doi.org/10.1007/BF02109483)

Repository and all-state PR searches covered the exact question ID, ratchet,
SPR, repeated topology and likelihood cache. The adjacent consensus
literature PR discusses a downstream summary of discovered trees.
[#1579](https://github.com/vltanh/phylogenetics-open-questions/pull/1579)
