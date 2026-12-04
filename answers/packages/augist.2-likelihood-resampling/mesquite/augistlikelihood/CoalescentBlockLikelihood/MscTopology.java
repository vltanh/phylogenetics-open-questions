package mesquite.augistlikelihood.CoalescentBlockLikelihood;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Gene topology likelihood under a no-migration multispecies coalescent. */
public final class MscTopology {
    private static final double ZERO = Double.NEGATIVE_INFINITY;

    public record Vertex(String label, double time, List<Vertex> children) {
        public Vertex {
            children = List.copyOf(children);
            if ((children.isEmpty() && (label == null || label.isEmpty()))
                    || (!children.isEmpty() && (label != null || children.size() != 2))) {
                throw new IllegalArgumentException("expected a labeled tip or a binary join");
            }
            if (!Double.isFinite(time) || time < 0) {
                throw new IllegalArgumentException("expected a finite nonnegative coalescent length");
            }
        }

        public static Vertex tip(String label, double time) {
            return new Vertex(label, time, List.of());
        }

        public static Vertex join(double time, Vertex a, Vertex b) {
            return new Vertex(null, time, List.of(a, b));
        }

        public boolean tip() {
            return children.isEmpty();
        }
    }

    /** Log mass of an unranked rooted gene topology. The root population is unbounded. */
    public static double logProbability(Vertex species, Vertex gene, Map<String, String> association) {
        Map<String, BigInteger> leaves = new HashMap<>();
        collectSpecies(species, leaves);
        var state = new Evaluation(leaves, association);
        state.geneRoot = state.register(gene);
        state.kernel = new CountKernel(state.tipCount);
        return state.atRoot(species);
    }

    private static void collectSpecies(Vertex v, Map<String, BigInteger> leaves) {
        if (v.tip()) {
            if (leaves.putIfAbsent(v.label(), BigInteger.ZERO) != null) {
                throw new IllegalArgumentException("duplicate species: " + v.label());
            }
        } else {
            for (var child : v.children()) {
                collectSpecies(child, leaves);
            }
        }
    }

    static double logAdd(double first, double second) {
        if (first == ZERO) return second;
        if (second == ZERO) return first;
        var high = Math.max(first, second);
        return high + Math.log1p(Math.exp(Math.min(first, second) - high));
    }

    private static double pairs(int size) {
        return ((double) size) * (size - 1) / 2.0;
    }

    private record Merge(int left, int right, int parent) { }

    private static final class Evaluation {
        private final Map<String, BigInteger> retained;
        private final Map<String, String> association;
        private final Map<String, Integer> geneTips = new HashMap<>();
        private final List<Merge> merges = new ArrayList<>();
        private final Map<BigInteger, Map<BigInteger, Double>> histories = new HashMap<>();
        private int nextId, tipCount, geneRoot;
        private CountKernel kernel;

        private Evaluation(Map<String, BigInteger> retained, Map<String, String> association) {
            this.retained = retained;
            this.association = association;
        }

        private int register(Vertex node) {
            if (node.tip()) {
                int id = nextId++;
                if (geneTips.putIfAbsent(node.label(), id) != null) {
                    throw new IllegalArgumentException("duplicate gene lineage: " + node.label());
                }
                String label = association.get(node.label());
                if (label == null || !retained.containsKey(label)) {
                    throw new IllegalArgumentException("unmatched gene lineage: " + node.label());
                }
                retained.put(label, retained.get(label).setBit(id));
                tipCount++;
                return id;
            }
            int left = register(node.children().get(0));
            int right = register(node.children().get(1));
            int root = nextId++;
            merges.add(new Merge(left, right, root));
            return root;
        }

        private Map<BigInteger, Double> conditionalHistories(BigInteger start) {
            return histories.computeIfAbsent(start, this::enumerateConditional);
        }

        private Map<BigInteger, Double> enumerateConditional(BigInteger start) {
            Map<BigInteger, Double> all = new HashMap<>();
            Map<BigInteger, Double> level = Map.of(start, 0.0);
            for (int count = start.bitCount(); count >= 0 && !level.isEmpty(); count--) {
                all.putAll(level);
                if (count < 2) break;
                var next = new HashMap<BigInteger, Double>();
                double penalty = Math.log(pairs(count));
                for (var entry : level.entrySet()) {
                    var lineages = entry.getKey();
                    for (var merge : merges) {
                        if (lineages.testBit(merge.left()) && lineages.testBit(merge.right())) {
                            var target = lineages.clearBit(merge.left()).clearBit(merge.right())
                                    .setBit(merge.parent());
                            next.merge(target, entry.getValue() - penalty, MscTopology::logAdd);
                        }
                    }
                }
                level = next;
            }
            return all;
        }

        private Map<BigInteger, Double> mergeAtSpecies(Vertex node) {
            if (node.tip()) {
                return Map.of(retained.get(node.label()), 0.0);
            }
            var left = advance(node.children().get(0));
            var right = advance(node.children().get(1));
            Map<BigInteger, Double> merged = new HashMap<>();
            for (var l : left.entrySet()) {
                for (var r : right.entrySet()) {
                    merged.merge(l.getKey().or(r.getKey()), l.getValue() + r.getValue(),
                            MscTopology::logAdd);
                }
            }
            return merged;
        }

        private Map<BigInteger, Double> advance(Vertex node) {
            var entering = mergeAtSpecies(node);
            if (node.time() == 0) return entering;
            var transition = kernel.forTime(node.time());
            var leaving = new HashMap<BigInteger, Double>();
            for (var entry : entering.entrySet()) {
                var row = transition[entry.getKey().bitCount()];
                for (var target : conditionalHistories(entry.getKey()).entrySet()) {
                    var logCount = row[target.getKey().bitCount()];
                    if (logCount != ZERO) {
                        double mass = entry.getValue() + target.getValue() + logCount;
                        leaving.merge(target.getKey(), mass, MscTopology::logAdd);
                    }
                }
            }
            return leaving;
        }

        private double atRoot(Vertex species) {
            var allMerged = BigInteger.ZERO.setBit(geneRoot);
            double likelihood = ZERO;
            for (var entry : mergeAtSpecies(species).entrySet()) {
                double finish = conditionalHistories(entry.getKey()).getOrDefault(allMerged, ZERO);
                likelihood = logAdd(likelihood, entry.getValue() + finish);
            }
            return likelihood;
        }
    }

    /** Stable lineage-count transition matrices by log-space uniformization. */
    private static final class CountKernel {
        private final int n;
        private final Map<Double, double[][]> cache = new HashMap<>();

        CountKernel(int n) {
            this.n = n;
        }

        double[][] forTime(double time) {
            return cache.computeIfAbsent(time, this::calculate);
        }

        private double[][] blank() {
            var matrix = new double[n + 1][n + 1];
            for (var row : matrix) java.util.Arrays.fill(row, ZERO);
            return matrix;
        }

        private double[][] identity() {
            var matrix = blank();
            for (int k = 0; k <= n; k++) matrix[k][k] = 0;
            return matrix;
        }

        private double[][] calculate(double time) {
            if (n < 2 || time == 0) return identity();
            double rate = pairs(n);
            int scale = 0;
            while (time > 1 / rate) {
                time *= 0.5;
                scale++;
            }
            double logMean = Math.log(rate) + Math.log(time);
            double term = -rate * time;
            var logStay = new double[n + 1];
            var logDeath = new double[n + 1];
            for (int i = 0; i <= n; i++) {
                var ratio = pairs(i) / rate;
                logStay[i] = Math.log1p(-ratio);
                logDeath[i] = Math.log(ratio);
            }
            var powers = identity();
            var result = blank();
            // With Poisson mean at most one, the added 32 terms give a very
            // small tail even after conditioning on the largest jump count.
            for (int step = 0; step <= n + 32; step++) {
                for (int i = 0; i <= n; i++) {
                    for (int j = 0; j <= i; j++) {
                        result[i][j] = logAdd(result[i][j], term + powers[i][j]);
                    }
                }
                var next = blank();
                for (int i = 0; i <= n; i++) {
                    for (int j = 0; j <= i; j++) {
                        next[i][j] = powers[i][j] + logStay[j];
                        if (j < i) {
                            next[i][j] = logAdd(next[i][j], powers[i][j + 1] + logDeath[j + 1]);
                        }
                    }
                }
                powers = next;
                term += logMean - Math.log(step + 1);
            }
            normalize(result);
            while (scale-- > 0) {
                var squared = blank();
                for (int i = 0; i <= n; i++) {
                    for (int j = 0; j <= i; j++) {
                        for (int k = j; k <= i; k++) {
                            squared[i][j] = logAdd(squared[i][j], result[i][k] + result[k][j]);
                        }
                    }
                }
                normalize(squared);
                result = squared;
            }
            return result;
        }

        private void normalize(double[][] matrix) {
            for (int i = 0; i <= n; i++) {
                double total = ZERO;
                for (int j = 0; j <= i; j++) total = logAdd(total, matrix[i][j]);
                for (int j = 0; j <= i; j++) matrix[i][j] -= total;
            }
        }
    }

    private MscTopology() {
    }
}
