import astralx.Config;
import astralx.cluster.Cluster;
import astralx.cluster.ClusterHash;
import astralx.cluster.ClusterTable;
import astralx.dp.BipartitionSplit;
import astralx.dp.DPTable;
import astralx.dp.Inference;
import astralx.hash.PrefixHashArrays;
import astralx.hash.TaxonHasher;
import astralx.taxon.TaxonRegistry;
import astralx.tree.Tree;
import astralx.tree.TreeParser;
import astralx.util.Int128;
import astralx.weight.WeightTable;
import java.io.BufferedReader;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Native ASTRAL-X local transitions and inference with external tagged weights. */
public final class MulticopyBridge {
    private record Key(BigInteger left, BigInteger right) {
        static Key of(BigInteger a, BigInteger b) {
            if (a.signum() <= 0 || b.signum() <= 0 || a.and(b).signum() != 0) {
                throw new IllegalArgumentException("Expected disjoint nonempty split sides");
            }
            return new Key(a.min(b), a.max(b));
        }
    }

    private static final class TaggedWeights extends WeightTable {
        private final Map<BipartitionSplit, Int128> weights;

        TaggedWeights(ClusterTable clusters, PrefixHashArrays prefix,
                      Map<BipartitionSplit, Int128> weights) {
            // An empty transition graph gives the base class no single-copy work.
            super(new DPTable(List.of(), prefix, clusters), null, clusters, List.of(), List.of());
            this.weights = weights;
        }

        @Override public boolean isInt128() { return true; }
        @Override public boolean isDouble() { return false; }
        @Override public Mode getMode() { return Mode.INT128; }

        @Override public Int128 getScoreI(BipartitionSplit split) {
            Int128 value = weights.get(split);
            if (value == null) throw new IllegalStateException("Missing tagged split weight");
            return value;
        }
    }

    private static Map<Key, Int128> loadWeights(Path source) throws Exception {
        Map<Key, Int128> result = new HashMap<>();
        BigInteger bound = BigInteger.ZERO;
        try (BufferedReader file = Files.newBufferedReader(source)) {
            String row;
            while ((row = file.readLine()) != null) {
                String[] f = row.split("\t", -1);
                if (f.length != 3) throw new IllegalArgumentException("Invalid weight record");
                Key k = Key.of(new BigInteger(f[0], 16), new BigInteger(f[1], 16));
                // Inference reports half its objective on resolved trees.
                BigInteger value = new BigInteger(f[2]).shiftLeft(1);
                if (value.signum() < 0) throw new IllegalArgumentException("Negative score");
                bound = bound.add(value);
                if (bound.bitLength() > 127) {
                    throw new ArithmeticException("The conservative signed Int128 bound failed");
                }
                Int128 w = new Int128(value.shiftRight(64).longValueExact(), value.longValue());
                if (!value.equals(w.toBigInteger())) throw new ArithmeticException("Score encoding");
                if (result.put(k, w) != null) throw new IllegalArgumentException("Repeated split");
            }
        }
        return result;
    }

    private static BigInteger membership(Cluster c, List<Tree> guides, TaxonRegistry names,
                                         BigInteger full) {
        if (c.isMultiRange()) throw new IllegalStateException("Expected a single guide interval");
        BigInteger mask = BigInteger.ZERO;
        int[] order = guides.get(c.treeIndex).postorderArray;
        for (int i = c.left; i < c.right; i++) {
            String leaf = names.getName(order[i]);
            int index = Integer.parseInt(leaf.substring(1));
            if (index < 0 || index >= names.size() || !leaf.equals("t" + index)) {
                throw new IllegalArgumentException("Bad guide identifier");
            }
            mask = mask.setBit(index);
        }
        return c.complement ? full.xor(mask) : mask;
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 2) throw new IllegalArgumentException("Expected guide and weight files");
        Config config = Config.getInstance();
        config.setComputeMode(Config.ComputeMode.CPU);
        config.setAnchorOutgroup(false);
        TaxonRegistry names = new TaxonRegistry();
        List<Tree> guides = TreeParser.parseGeneTrees(args[0], names, true);
        if (names.size() < 4 || guides.isEmpty()) throw new IllegalArgumentException("Empty search");
        for (Tree guide : guides) {
            if (guide.hasPolytomy || !guide.isComplete || guide.leafCount != names.size()) {
                throw new IllegalArgumentException("Expected a complete binary guide");
            }
        }
        TaxonHasher hasher = new TaxonHasher(names.size(), 4, 70295L);
        PrefixHashArrays prefix = new PrefixHashArrays(guides, hasher);
        ClusterTable clusters = new ClusterTable(guides, prefix, names.size());
        DPTable transitions = new DPTable(guides, prefix, clusters);
        BigInteger full = BigInteger.ONE.shiftLeft(names.size()).subtract(BigInteger.ONE);
        Map<ClusterHash, BigInteger> bits = new HashMap<>();
        bits.put(transitions.getRootHash(), full);
        for (ClusterTable.Entry item : clusters.entries()) {
            BigInteger set = membership(item.exemplar, guides, names, full);
            if (set.bitCount() != item.hash.size) throw new IllegalStateException("Cluster size");
            bits.put(item.hash, set);
        }
        Map<Key, Int128> expected = loadWeights(Path.of(args[1]));
        Map<BipartitionSplit, Int128> weights = new HashMap<>();
        for (var parent : transitions.entries()) {
            for (var split : parent.getValue()) {
                Key k = Key.of(bits.get(split.lo), bits.get(split.hi));
                if (!k.left.or(k.right).equals(bits.get(parent.getKey()))) {
                    throw new IllegalStateException("Native parent differs from the exact union");
                }
                if ((split.lo.size > 1 && !transitions.hasSplits(split.lo)) ||
                    (split.hi.size > 1 && !transitions.hasSplits(split.hi))) {
                    throw new IllegalStateException("Unresolved child");
                }
                Int128 w = expected.remove(k);
                if (w == null) throw new IllegalStateException("Unexpected or duplicate transition");
                weights.put(split, w);
            }
        }
        if (!expected.isEmpty()) throw new IllegalStateException("Missing native transitions");
        Inference engine = new Inference();
        String newick = engine.run(transitions, new TaggedWeights(clusters, prefix, weights),
                                   clusters, guides, names, hasher);
        if (engine.isLastTreeUnresolved()) throw new IllegalStateException("Unresolved solution");
        System.out.println("TAGGED_RESULT\t" + engine.getLastQuartetScore() + "\t" + newick);
    }
}
