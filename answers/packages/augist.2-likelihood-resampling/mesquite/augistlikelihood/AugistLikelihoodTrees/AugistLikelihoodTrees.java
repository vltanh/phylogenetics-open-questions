package mesquite.augistlikelihood.AugistLikelihoodTrees;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;

import mesquite.augistlikelihood.CoalescentBlockLikelihood.CoalescentBlockLikelihood;
import mesquite.lib.MesquiteDouble;
import mesquite.lib.MesquiteInteger;
import mesquite.lib.MesquiteNumber;
import mesquite.lib.MesquiteString;
import mesquite.lib.ResultCodes;
import mesquite.lib.duties.NumberForTree;
import mesquite.lib.duties.TreeBlockFiller;
import mesquite.lib.duties.TreeBlockSource;
import mesquite.lib.duties.TreesManager;
import mesquite.lib.taxa.Taxa;
import mesquite.lib.tree.Tree;
import mesquite.lib.tree.TreeVector;

/** Mesquite tree block containing weighted, replicate-wise finite-panel optima. */
public final class AugistLikelihoodTrees extends TreeBlockFiller {
    private TreeBlockSource panels;
    private CoalescentBlockLikelihood scorer;

    @Override
    public String getName() {
        return "AUGIST likelihood winners (stored panel)";
    }

    @Override
    public String getExplanation() {
        return "Scores every model in the first stored species block on each stored gene block. "
                + "Shares one vote per replicate among distinct winning rooted topologies.";
    }

    @Override
    public void getEmployeeNeeds() {
        registerEmployeeNeed(TreeBlockSource.class, "Supplies the stored species panel.", "");
        registerEmployeeNeed(NumberForTree.class, "Scores one stored gene block.", "");
    }

    @Override
    public boolean startJob(String arguments, Object condition, boolean hiredByName) {
        panels = (TreeBlockSource) hireNamedEmployee(TreeBlockSource.class, "#StoredTreeBlocks");
        scorer = (CoalescentBlockLikelihood) hireNamedEmployee(NumberForTree.class,
                "#mesquite.augistlikelihood.CoalescentBlockLikelihood.CoalescentBlockLikelihood",
                "AUGIST stored panel");
        return panels != null && scorer != null;
    }

    @Override
    public boolean hasLimitedTrees(Taxa taxa) {
        return true;
    }

    @Override
    public boolean permitSeparateThreadWhenFilling() {
        return false;
    }

    @Override
    public void initialize(Taxa taxa) {
        if (taxa == null || panels == null || scorer == null) return;
        panels.initialize(taxa);
        scorer.initializeTaxa(taxa);
    }

    /** A canonical rooted topology key independent of lengths and child order. */
    private static String shape(Tree tree, int node) {
        if (node != tree.getRoot() && !MesquiteDouble.isCombinable(tree.getBranchLength(node))) {
            throw new IllegalArgumentException("assign a coalescent length to every panel edge");
        }
        if (tree.nodeIsTerminal(node)) return Integer.toString(tree.taxonNumberOfNode(node));
        if (tree.numberOfDaughtersOfNode(node) != 2) {
            throw new IllegalArgumentException("a panel member is nonbinary");
        }
        String a = shape(tree, tree.firstDaughterOfNode(node));
        String b = shape(tree, tree.lastDaughterOfNode(node));
        return a.compareTo(b) < 0 ? "(" + a + "," + b + ")" : "(" + b + "," + a + ")";
    }

    /** NEXUS attachment serialization uses toString. Preserve the binary64 tie share. */
    private static final class VoteWeight extends MesquiteDouble {
        VoteWeight(int tied) {
            super(1.0 / tied);
            setName(TreesManager.WEIGHT);
        }

        @Override
        public String toString() {
            return Double.toString(getValue());
        }
    }

    private record Model(Tree tree, String shape, int index) { }
    private record Choice(Model model, double score) { }
    private record Vote(int replicate, Choice winner, int tied) { }

    private static List<Model> candidates(Taxa taxa, TreeVector panel) {
        if (panel == null || panel.getTaxa() != taxa || panel.size() == 0) {
            throw new IllegalArgumentException("expected a stored species panel");
        }
        var models = new ArrayList<Model>();
        for (int i = 0; i < panel.size(); i++) {
            Tree tree = panel.getTree(i);
            if (tree == null || tree.getTaxa() != taxa || !tree.getRooted() || tree.hasReticulations()) {
                throw new IllegalArgumentException("expected rooted species trees on the chosen taxa");
            }
            for (int t = 0; t < taxa.getNumTaxa(); t++) {
                if (!tree.taxonInTree(t)) throw new IllegalArgumentException("incomplete panel member");
            }
            models.add(new Model(tree, shape(tree, tree.getRoot()), i));
        }
        return models;
    }

    private List<Vote> evaluate(Taxa taxa) {
        initialize(taxa);
        if (panels.getNumberOfTreeBlocks(taxa) < 1) {
            throw new IllegalArgumentException("no species panel for these taxa");
        }
        var models = candidates(taxa, panels.getBlock(taxa, 0));
        long last = scorer.getMax();
        if (last < 0 || last >= Integer.MAX_VALUE || !MesquiteInteger.isCombinable((int) last + 1)) {
            throw new IllegalArgumentException("expected a finite nonempty collection of gene blocks");
        }
        var votes = new ArrayList<Vote>();
        int loci = 0;
        var value = new MesquiteNumber();
        var message = new MesquiteString();
        for (int r = 0; r <= last; r++) {
            scorer.setCurrent(r);
            if (r == 0) loci = scorer.locusCount();
            if (loci != scorer.locusCount()) {
                throw new IllegalArgumentException("replicates have different locus counts");
            }
            var byShape = new LinkedHashMap<String, Choice>();
            double peak = Double.NEGATIVE_INFINITY;
            for (var model : models) {
                if (abort) throw new IllegalArgumentException("search cancelled");
                scorer.calculateNumber(model.tree(), value, message);
                double score = value.getDoubleValue();
                if (!value.isCombinable() || !Double.isFinite(score)) {
                    throw new IllegalArgumentException("block " + (r+1) + ", model " + (model.index()+1)
                            + " failed: " + message.getValue());
                }
                peak = Math.max(peak, score);
                var previous = byShape.get(model.shape());
                if (previous == null || previous.score() < score) {
                    byShape.put(model.shape(), new Choice(model, score));
                }
            }
            double threshold = peak - (1e-10 + 32 * Math.ulp(peak));
            var winners = byShape.values().stream().filter(v -> v.score() >= threshold).toList();
            for (var choice : winners) votes.add(new Vote(r, choice, winners.size()));
        }
        return votes;
    }

    @Override
    public int fillTreeBlock(TreeVector output, int ignored, boolean verbose) {
        if (output == null || output.getTaxa() == null) return ResultCodes.INPUT_NULL;
        if (output.size() > 0) return ResultCodes.INCOMPATIBLE_DATA;
        try {
            var votes = evaluate(output.getTaxa());
            if (abort) return ResultCodes.USER_STOPPED;
            for (var vote : votes) {
                var model = vote.winner().model();
                var tree = model.tree().cloneTree();
                tree.detachAllObjectsOfName(TreesManager.WEIGHT);
                tree.attach(new VoteWeight(vote.tied()));
                tree.setName("AUGIST " + (vote.replicate()+1) + " model " + (model.index()+1)
                        + " ties " + vote.tied());
                output.addElement(tree, false);
            }
            output.setWriteWeights(true);
            output.setName(getName());
            output.setAnnotation(getExplanation(), false);
            return ResultCodes.SUCCEEDED;
        } catch (IllegalArgumentException error) {
            if (getEmployer() != null) logln("AUGIST likelihood: " + error.getMessage());
            return abort ? ResultCodes.USER_STOPPED : ResultCodes.INCOMPATIBLE_DATA;
        }
    }
}
