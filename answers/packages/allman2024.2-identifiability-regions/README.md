# Where the hybrid node of a 3-cycle is identifiable from quartet concordance factors

Allman, Baños, Garrote-López and Rhodes (2024, §6) show that quartet concordance factors locate the
hybrid node of a 3-cycle for some numerical parameters and not for others, and note that the
boundaries between these regimes are not known. This draft describes them exactly, for every
pattern of block sizes, in the local parameterization of their Proposition 12.

## Result

For each placement of the hybrid node, the image of its parameterization is decided by an exact
one-variable test: a point is in the image if and only if some value of one chart variable on an
explicit interval satisfies six polynomial sign conditions, each linear in two of the ratios of the
coordinates. The boundary of each image lies on an explicit finite list of algebraic hypersurfaces:
the images of the faces of the parameter box where two parameters reach their bounds (both hybrid
edges at length 0 or infinity, one of them together with a stem of length 0, or two stems of
length 0), and one fold, where the coalescence factor of the hybrid block has a local maximum
along the fibre equal to its observed coordinate. Without the stem bounds, the ratios alone form an
open set whose boundary lies on the planes $\rho=1$ and three corner surfaces of degrees 5, 6
and 6.

So the boundary of the region where the hybrid node is identifiable lies on explicit algebraic
hypersurfaces in parameter space: identifiability is constant on each cell of their complement and
is decided exactly at any rational parameter point.

When a block is a single taxon the images have closed forms. For blocks of sizes $(1,n_1,n_2)$
each image is cut out by a few explicit polynomial inequalities in the three coordinates, the
hybrid above the single taxon is identifiable exactly when two explicit polynomials are nonnegative,
and the hybrid above a large block exactly when the pair ratio exceeds 1 and either the block is
anomalous ($s\ge1$) or one explicit polynomial inequality holds. For blocks of sizes
$(1,1,n-2)$ the hybrid node is identifiable exactly when it is above the large block and the
concordance factor of the split $bb'|S_1S_2$, for a pair $b,b'$ of that block that straddles its top
node, is at most $1/3$.

The published sign conditions are necessary but not sufficient. At an exact rational point the
hybrid node is identifiable while every published condition allows a second placement, and for
uniform parameters of a 3-cycle whose blocks have two taxa or more the hybrid node is identifiable
at about 59% of points, of which the published conditions certify about 72%.

- [Statements and proofs](docs/paper.md)
- [Exact checks of every computation in the proofs](checks/verify_triangle.py)
- [Exact identifiability test at a rational point](checks/triangle.py)

## Scope

The setting is the local parameterization of Allman et al. (2024, Proposition 12 and Appendix B):
inheritance probability and tree-edge parameters in the open interval, hybrid edges of finite
length (length 0 allowed), stems of positive finite length. Identifiability compares the images of
the three placements of the hybrid node, as in their Theorems 10 and 11. Rooting the network on the
tree edge of the cycle, this is the comparison among networks that differ only in the placement of
the hybrid node whenever the parameters of the subnetworks below the cycle are determined by the
quartets within their blocks: always when the blocks are trees, and for subnetworks with cycles
where their parameters are identified (generically, away from 3-cycles, by their Theorem 30).
Subnetworks that force the root, and so exclude some placements, and subnetworks whose own
quartets leave their parameters undetermined, are outside this result.

The images of the placements are described exactly. The identifiability regions are described
through an explicit finite set of hypersurfaces that contains their boundaries, with identifiability
constant on each cell of the complement and decided exactly at any rational point; which pieces of
the set bound a region is read off by testing points. The proofs rest on exact polynomial
identities, Gröbner bases and an exact cylindrical sign decision, checked with SymPy; there is no
Lean formalization.

## Checks

With Python 3.10 or later:

```sh
python -m pip install -r checks/requirements.txt
cd checks
python verify_triangle.py              # exact: every identity and sign decision of Theorems 1 and 2
python pullback_nonzero.py             # exact: Corollary 3's polynomials are not identically zero
python witnesses.py                    # exact: boundary points on the rarely sampled faces and on the fold
python example4.py                     # exact: Example 4
python fast_vs_exact.py 80             # the floating-point test agrees with the exact one
python sample_boundary.py ratio 300 1  # numerical: Theorem 2
python sample_boundary.py image 400 2  # numerical: Theorem 1
python montecarlo.py 20000 11          # numerical: the fractions above
cd single
for f in check_*.py; do python "$f"; done   # exact: Theorems 5 to 10
```

`checks/crosscheck_allman2024_1.py` compares the exact test with the exact solver of
`answers/packages/allman2024.1-stochastic-triangle-coordinates`; give it the path of that package's
`checks/recover.py`.

For blocks with a single taxon, `checks/single/check_*.py` are the exact checks of Theorems 5 to
10, and `checks/single/xcheck_frontier.py`, `checks/single/xcheck_mc.py` and `checks/single/xcheck_11n.py`
the numerical ones.

## Credits

The mathematics, the scripts and the text were produced by Anthropic's Claude (Claude Code, model
`claude-opus-5-5`) at the direction of The-Anh Vu-Le; separate instances of the same model, which
did not write the parts they reviewed, checked the statements and proofs against the source and
recomputed the results with their own code. The source question and the local
parameterization are due to Allman, Baños, Garrote-López and Rhodes (2024).
