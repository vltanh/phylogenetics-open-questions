package mesquite.augistlikelihood.CoalescentBlockLikelihood;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

import mesquite.augistlikelihood.AugistLikelihoodTrees.AugistLikelihoodTrees;
import mesquite.lib.Attachable;
import mesquite.lib.MesquiteDouble;
import mesquite.lib.ResultCodes;
import mesquite.lib.duties.TreesManager;
import mesquite.assoc.lib.AssociationSource;
import mesquite.assoc.lib.TaxaAssociation;
import mesquite.lib.MesquiteNumber;
import mesquite.lib.MesquiteString;
import mesquite.lib.duties.TreeBlockSource;
import mesquite.lib.taxa.Taxa;
import mesquite.lib.tree.MesquiteTree;
import mesquite.lib.tree.TreeVector;

import static mesquite.augistlikelihood.CoalescentBlockLikelihood.MscTopology.Vertex;

public class VerifyMesquite {
    static void near(double actual, double expected) {
        if (!Double.isFinite(actual) || Math.abs(actual - expected) > 1e-10) {
            throw new AssertionError("actual=" + actual + ", expected=" + expected);
        }
    }

    static Vertex tip(String name) {
        return Vertex.tip(name, 0);
    }

    static Vertex join(Vertex a, Vertex b) {
        return Vertex.join(0, a, b);
    }

    static Vertex speciesTriplet(double length) {
        return join(Vertex.join(length, tip("A"), tip("B")), tip("C"));
    }

    static List<Vertex> topologies(List<String> labels) {
        if (labels.size() == 1) return List.of(tip(labels.get(0)));
        List<Vertex> result = new ArrayList<>();
        int all = (1 << labels.size()) - 1;
        for (int mask = 1; mask < all; mask += 2) {
            List<String> left = new ArrayList<>(), right = new ArrayList<>();
            for (int i = 0; i < labels.size(); i++) {
                ((mask & (1 << i)) != 0 ? left : right).add(labels.get(i));
            }
            for (var a : topologies(left)) {
                for (var b : topologies(right)) result.add(join(a, b));
            }
        }
        return result;
    }

    static void rejected(Runnable operation) {
        try {
            operation.run();
        } catch (IllegalArgumentException expected) {
            return;
        }
        throw new AssertionError("malformed input accepted");
    }

    static void verifyKernel() {
        var maps = Map.of("a", "A", "b", "B", "c", "C");
        var good = join(join(tip("a"), tip("b")), tip("c"));
        var bad = join(join(tip("a"), tip("c")), tip("b"));
        double t = Math.log(2);
        near(Math.exp(MscTopology.logProbability(speciesTriplet(t), good, maps)), 2.0 / 3.0);
        near(Math.exp(MscTopology.logProbability(speciesTriplet(t), bad, maps)), 1.0 / 6.0);
        near(MscTopology.logProbability(speciesTriplet(10_000), bad, maps), -10_000 - Math.log(3));

        var two = join(Vertex.tip("A", t), tip("B"));
        near(Math.exp(MscTopology.logProbability(two, good, Map.of("a", "A", "b", "A", "c", "B"))),
                2.0 / 3.0);

        var quartet = join(Vertex.join(0.6, tip("A"), tip("B")), Vertex.join(0.4, tip("C"), tip("D")));
        double sum = 0;
        for (var topology : topologies(List.of("a", "b", "c", "d"))) {
            sum += Math.exp(MscTopology.logProbability(quartet, topology,
                    Map.of("a", "A", "b", "B", "c", "C", "d", "D")));
        }
        near(sum, 1);
        var mapping = Map.of("a", "A", "b", "A", "c", "B", "d", "C", "e", "D");
        for (double v : new double[]{0, 1e-14, 0.5, 100}) {
            var model = join(Vertex.join(v, Vertex.tip("A", t), tip("B")),
                    Vertex.join(2*v, tip("C"), tip("D")));
            double total = 0;
            for (var tree : topologies(List.of("a", "b", "c", "d", "e"))) {
                total += Math.exp(MscTopology.logProbability(model, tree, mapping));
            }
            near(total, 1);
        }
        rejected(() -> MscTopology.logProbability(two, good, Map.of()));
        rejected(() -> MscTopology.logProbability(two, join(tip("a"), tip("a")), maps));
        rejected(() -> MscTopology.logProbability(join(tip("A"), tip("A")), good, maps));
        rejected(() -> speciesTriplet(Double.NaN));
        rejected(() -> speciesTriplet(-1));
        rejected(() -> speciesTriplet(Double.POSITIVE_INFINITY));
        near(Math.exp(MscTopology.logProbability(quartet, good, maps)),
                1 - 2 * Math.exp(-0.6) / 3);
    }

    static Taxa taxa(String... names) {
        Taxa taxa = new Taxa(names.length);
        for (int i = 0; i < names.length; i++) taxa.setTaxonNameNoWarnNoNotify(i, names[i]);
        return taxa;
    }

    static MesquiteTree parse(Taxa taxa, String newick) {
        MesquiteTree tree = new MesquiteTree(taxa);
        if (!tree.readTree(newick)) throw new AssertionError("could not read " + newick);
        tree.setRooted(true, false);
        return tree;
    }

    static class Association extends AssociationSource {
        private final TaxaAssociation association;
        Association(TaxaAssociation association) { this.association = association; }
        public String getName() { return "Fixture association"; }
        public boolean startJob(String args, Object condition, boolean byName) { return true; }
        public int getNumberOfAssociations(Taxa taxa) { return 1; }
        public int getNumberOfAssociations(Taxa first, Taxa second) { return 1; }
        public TaxaAssociation getAssociation(Taxa taxa, int i) { return association; }
        public TaxaAssociation getAssociation(Taxa first, Taxa second, int i) { return association; }
        public TaxaAssociation getCurrentAssociation(Taxa taxa) { return association; }
    }

    static class Blocks extends TreeBlockSource {
        final TreeVector first, second;
        int requests;
        Blocks(TreeVector first, TreeVector second) {
            this.first = first;
            this.second = second;
        }
        public String getName() { return "Fixture blocks"; }
        public boolean startJob(String args, Object condition, boolean byName) { return true; }
        public void initialize(Taxa taxa) { }
        public void setPreferredTaxa(Taxa taxa) { }
        public TreeVector getFirstBlock(Taxa taxa) { return first; }
        public TreeVector getBlock(Taxa taxa, int index) {
            requests++;
            return index == 0 ? first : second;
        }
        public TreeVector getNextBlock(Taxa taxa) { return second; }
        public TreeVector getCurrentBlock(Taxa taxa) { return first; }
        public int getNumberOfTreeBlocks(Taxa taxa) { return 2; }
        public String getTreeBlockNameString(Taxa taxa, int i) { return "Block " + i; }
    }

    static void inject(Object plugin, String field, Object value)
            throws ReflectiveOperationException {
        var target = plugin.getClass().getDeclaredField(field);
        target.setAccessible(true);
        target.set(plugin, value);
    }

    static void verifyActualTrees() throws ReflectiveOperationException {
        Taxa species = taxa("A", "B", "C");
        Taxa genes = taxa("a", "b", "c");
        var association = new TaxaAssociation();
        association.setTaxa(species, 0);
        association.setTaxa(genes, 1);
        for (int i = 0; i < 3; i++) association.setAssociation(species.getTaxon(i), genes.getTaxon(i), true);

        var first = new TreeVector(genes);
        first.addElement(parse(genes, "((a,b),c);"), false);
        first.addElement(parse(genes, "((a,b),c);"), false);
        var second = new TreeVector(genes);
        second.addElement(parse(genes, "((a,c),b);"), false);
        var blocks = new Blocks(first, second);

        var plugin = new CoalescentBlockLikelihood();
        inject(plugin, "associations", new Association(association));
        inject(plugin, "source", blocks);
        String length = Double.toString(Math.log(2));
        var ab = parse(species, "((A:0,B:0):" + length + ",C:0);");
        var ac = parse(species, "((A:0,C:0):" + length + ",B:0);");
        var result = new MesquiteNumber();
        var message = new MesquiteString();
        plugin.initialize(ab);
        if (plugin.getMax() != 1 || plugin.getMin() != 0 || plugin.getCurrent() != 0 || !plugin.biggerIsBetter()) {
            throw new AssertionError("replicate bounds or score direction");
        }
        plugin.calculateNumber(ab, result, message);
        near(result.getDoubleValue(), 2 * Math.log(2.0 / 3.0));
        plugin.calculateNumber(ac, result, message);
        near(result.getDoubleValue(), 2 * Math.log(1.0 / 6.0));
        if (blocks.requests != 1) throw new AssertionError("block changed within a search");
        plugin.setCurrent(1);
        plugin.calculateNumber(ac, result, message);
        near(result.getDoubleValue(), Math.log(2.0 / 3.0));
        if (blocks.requests != 2) throw new AssertionError("next block was not loaded");
        plugin.calculateNumber(parse(species, "(A,B);"), result, message);
        near(result.getDoubleValue(), 0);
        plugin.setCurrent(2);
        plugin.calculateNumber(ab, result, message);
        if (!result.isUnassigned() || blocks.requests != 2) throw new AssertionError("replicate wrapped");
        rejected(() -> plugin.setCurrent(-1));
        rejected(() -> plugin.setCurrent(Long.MAX_VALUE));
        plugin.setCurrent(0);
        plugin.calculateNumber(parse(species, "(A,B,C);"), result, message);
        if (!result.isUnassigned()) throw new AssertionError("accepted nonbinary species tree");
        var unrooted = ab.cloneTree();
        unrooted.setRooted(false, false);
        plugin.calculateNumber(unrooted, result, message);
        if (!result.isUnassigned()) throw new AssertionError("accepted unrooted species tree");
        var invalid = ab.cloneTree();
        int branch = invalid.firstDaughterOfNode(invalid.getRoot());
        invalid.setBranchLength(branch, MesquiteDouble.infinite, false);
        plugin.calculateNumber(invalid, result, message);
        if (!result.isUnassigned()) throw new AssertionError("accepted Mesquite infinity");

        var panel = new TreeVector(species);
        var prior = new MesquiteDouble(3);
        prior.setName(TreesManager.WEIGHT);
        ab.attach(prior);
        panel.addElement(ab, false);
        panel.addElement(parse(species, "(C:0,(B:0,A:0):" + length + ");"), false);
        panel.addElement(ac, false);
        var fill = new AugistLikelihoodTrees();
        inject(fill, "panels", new Blocks(panel, panel));
        inject(fill, "scorer", plugin);
        var output = new TreeVector(species);
        if (fill.fillTreeBlock(output, 0) == ResultCodes.SUCCEEDED || output.size() != 0) {
            throw new AssertionError("partial result on unequal locus counts");
        }
        second.addElement(parse(genes, "((a,b),c);"), false);
        if (fill.fillTreeBlock(output, 0) != ResultCodes.SUCCEEDED || output.size() != 3) {
            throw new AssertionError("incorrect panel winner block");
        }
        for (int i = 0; i < 3; i++) {
            var weight = (MesquiteDouble) ((Attachable) output.getTree(i)).getAttachment(TreesManager.WEIGHT);
            near(weight.getValue(), i == 0 ? 1 : 0.5);
        }
        near(((MesquiteDouble) ab.getAttachment(TreesManager.WEIGHT)).getValue(), 3);
        var shortPanel = new TreeVector(species);
        shortPanel.addElement(parse(species, "(A:0,B:0);"), false);
        inject(fill, "panels", new Blocks(shortPanel, panel));
        if (fill.fillTreeBlock(new TreeVector(species), 0) == ResultCodes.SUCCEEDED) {
            throw new AssertionError("accepted partial candidate in full search");
        }
    }

    public static void main(String[] args) throws Exception {
        MesquiteTree.dialects = new mesquite.lib.ListableVector();
        verifyKernel();
        verifyActualTrees();
        System.out.println("PASS MSC triplets, multiple alleles, extreme logs and normalization.");
        System.out.println("PASS frozen blocks, index bounds, invalid input rejection and distinct topology ties.");
    }
}
