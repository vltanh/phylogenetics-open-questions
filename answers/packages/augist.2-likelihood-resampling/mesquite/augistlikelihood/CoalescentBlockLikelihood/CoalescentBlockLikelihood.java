package mesquite.augistlikelihood.CoalescentBlockLikelihood;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import mesquite.assoc.lib.AssociationSource;
import mesquite.assoc.lib.TaxaAssociation;
import mesquite.lib.CommandChecker;
import mesquite.lib.Incrementable;
import mesquite.lib.MesquiteDouble;
import mesquite.lib.MesquiteFile;
import mesquite.lib.MesquiteInteger;
import mesquite.lib.MesquiteModule;
import mesquite.lib.MesquiteNumber;
import mesquite.lib.MesquiteString;
import mesquite.lib.Notification;
import mesquite.lib.Snapshot;
import mesquite.lib.duties.NumberForTree;
import mesquite.lib.duties.TreeBlockSource;
import mesquite.lib.taxa.Taxa;
import mesquite.lib.tree.Tree;

import static mesquite.augistlikelihood.CoalescentBlockLikelihood.MscTopology.Vertex;

/** Mesquite species-tree score for one fixed replicate block of rooted gene trees. */
public final class CoalescentBlockLikelihood extends NumberForTree implements Incrementable {
    private record Block(List<Vertex> genes, Map<String, String> association) { }

    private AssociationSource associations;
    private TreeBlockSource source;
    private Taxa speciesTaxa;
    private Taxa geneTaxa;
    private int currentBlock;
    private double defaultLength = 0.5;
    private Block frozenBlock;

    @Override
    public void getEmployeeNeeds() {
        registerEmployeeNeed(AssociationSource.class, "Maps gene copies to species.", "");
        registerEmployeeNeed(TreeBlockSource.class, "Supplies one rooted genealogy per locus in each block.", "");
    }

    @Override
    public boolean startJob(String arguments, Object condition, boolean hiredByName) {
        associations = (AssociationSource) hireEmployee(AssociationSource.class, "Gene-to-species association");
        source = (TreeBlockSource) hireEmployee(TreeBlockSource.class, "Source of replicate gene tree blocks");
        if (associations == null || source == null) return false;
        addMenuItem("Select replicate block...", makeCommand("chooseBlock", this));
        addMenuItem("Set unassigned coalescent branch length...", makeCommand("setDefaultLength", this));
        return true;
    }

    @Override
    public boolean biggerIsBetter() {
        return true;
    }

    @Override
    public String getName() {
        return "MSC topology log likelihood (gene tree block)";
    }

    @Override
    public String getExplanation() {
        return "Sums MSC rooted-topology log probabilities for the gene trees in one fixed replicate block.";
    }

    @Override
    public Snapshot getSnapshot(MesquiteFile file) {
        var snapshot = new Snapshot();
        snapshot.addLine("setSource ", source);
        snapshot.addLine("setContained " + toExternal(currentBlock));
        snapshot.addLine("setDefaultLength " + defaultLength);
        return snapshot;
    }

    @Override
    public Object doCommand(String name, String arguments, CommandChecker checker) {
        if (checker.compare(getClass(), "Specifies the gene tree block source", "[module]",
                name, "setSource")) {
            var replaced = (TreeBlockSource) replaceEmployee(TreeBlockSource.class, arguments,
                    "Source of replicate gene tree blocks", source);
            if (replaced != null) {
                source = replaced;
                if (geneTaxa != null) source.initialize(geneTaxa);
                frozenBlock = null;
                parametersChanged();
            }
            return source;
        }
        if (checker.compare(getClass(), "Selects a replicate block", "[one-based number]",
                name, "setContained")) {
            int number = MesquiteInteger.fromFirstToken(arguments, new MesquiteInteger());
            if (MesquiteInteger.isCombinable(number) && number > 0) {
                setCurrent(toInternal(number));
                parametersChanged();
            }
            return null;
        }
        if (checker.compare(getClass(), "Selects a replicate block interactively", "",
                name, "chooseBlock")) {
            if (geneTaxa != null) {
                int index = source.queryUserChoose(geneTaxa, "Gene tree replicate block");
                if (MesquiteInteger.isCombinable(index) && index >= 0) {
                    setCurrent(index);
                    parametersChanged();
                }
            }
            return null;
        }
        if (checker.compare(getClass(), "Sets the length used when an edge length is absent",
                "[coalescent units]", name, "setDefaultLength")) {
            double length = arguments == null || arguments.isBlank()
                    ? MesquiteDouble.queryDouble(containerOfModule(), "Unassigned branch length",
                            "Default length in coalescent units", defaultLength)
                    : MesquiteDouble.fromString(arguments);
            if (MesquiteDouble.isCombinable(length) && Double.isFinite(length) && length >= 0) {
                defaultLength = length;
                parametersChanged();
            }
            return null;
        }
        return super.doCommand(name, arguments, checker);
    }

    @Override
    public void employeeParametersChanged(MesquiteModule employee, MesquiteModule changed,
            Notification notification) {
        frozenBlock = null;
        super.employeeParametersChanged(employee, changed, notification);
    }

    @Override
    public void employeeQuit(MesquiteModule employee) {
        if (employee == associations || employee == source) iQuit();
    }

    @Override
    public void initialize(Tree tree) {
        if (tree == null) return;
        var taxa = tree.getTaxa();
        if (speciesTaxa != taxa) {
            frozenBlock = null;
            speciesTaxa = taxa;
            geneTaxa = null;
        }
    }

    @Override
    public long getCurrent() {
        return currentBlock;
    }

    @Override
    public void setCurrent(long index) {
        if (index < 0 || index > Integer.MAX_VALUE) {
            throw new IllegalArgumentException("invalid replicate index");
        }
        if (index != currentBlock) {
            currentBlock = (int) index;
            frozenBlock = null;
        }
    }

    @Override
    public long getMin() {
        return 0;
    }

    @Override
    public long getMax() {
        if (geneTaxa == null) return 0;
        int blocks = source.getNumberOfTreeBlocks(geneTaxa);
        return MesquiteInteger.isCombinable(blocks) ? blocks - 1L : Integer.MAX_VALUE;
    }

    @Override
    public long toInternal(long index) {
        return index - 1;
    }

    @Override
    public long toExternal(long index) {
        return index + 1;
    }

    @Override
    public String getItemTypeName() {
        return "Gene tree replicate";
    }

    private Block getBlock() {
        if (frozenBlock != null) return frozenBlock;
        TaxaAssociation association = associations.getCurrentAssociation(speciesTaxa);
        if (association == null) association = associations.getAssociation(speciesTaxa, 0);
        if (association == null || (association.getTaxa(0) != speciesTaxa && association.getTaxa(1) != speciesTaxa)) {
            throw new IllegalArgumentException("no gene association for the candidate species taxa");
        }
        var containedTaxa = association.getTaxa(0) == speciesTaxa
                ? association.getTaxa(1) : association.getTaxa(0);
        if (geneTaxa != containedTaxa) {
            geneTaxa = containedTaxa;
            source.initialize(geneTaxa);
        }
        var raw = source.getBlock(geneTaxa, currentBlock);
        if (raw == null || raw.size() == 0) {
            throw new IllegalArgumentException("replicate block is empty or unavailable");
        }
        List<Vertex> genes = new ArrayList<>();
        Map<String, String> labels = new HashMap<>();
        for (int i = 0; i < raw.size(); i++) {
            var gene = raw.getTree(i);
            if (gene == null || gene.getTaxa() != geneTaxa || !gene.getRooted() || gene.hasReticulations()) {
                throw new IllegalArgumentException("gene trees must be rooted and share the associated taxa block");
            }
            genes.add(readGene(gene, gene.getRoot(), association, labels));
        }
        frozenBlock = new Block(List.copyOf(genes), Map.copyOf(labels));
        return frozenBlock;
    }

    private Vertex readGene(Tree tree, int node, TaxaAssociation association, Map<String, String> labels) {
        if (tree.nodeIsTerminal(node)) {
            var allele = tree.getTaxa().getTaxon(tree.taxonNumberOfNode(node));
            var mapped = association.getAssociates(allele);
            if (mapped == null || mapped.length != 1 || mapped[0].getTaxa() != speciesTaxa) {
                throw new IllegalArgumentException("each observed gene lineage requires exactly one species association");
            }
            var previous = labels.put(allele.getName(), mapped[0].getName());
            if (previous != null && !previous.equals(mapped[0].getName())) {
                throw new IllegalArgumentException("conflicting associations for gene label " + allele.getName());
            }
            return Vertex.tip(allele.getName(), 0);
        }
        if (tree.numberOfDaughtersOfNode(node) != 2) {
            throw new IllegalArgumentException("gene tree must be binary");
        }
        return Vertex.join(0, readGene(tree, tree.firstDaughterOfNode(node), association, labels),
                readGene(tree, tree.lastDaughterOfNode(node), association, labels));
    }

    static Vertex readSpecies(Tree tree, int node, double fallback, Set<String> labels) {
        double length = node == tree.getRoot() ? 0 : tree.getBranchLength(node, fallback);
        if (tree.nodeIsTerminal(node)) {
            String label = tree.getTaxa().getTaxon(tree.taxonNumberOfNode(node)).getName();
            if (!labels.add(label)) throw new IllegalArgumentException("duplicate species label " + label);
            return Vertex.tip(label, length);
        }
        if (tree.numberOfDaughtersOfNode(node) != 2) {
            throw new IllegalArgumentException("candidate species tree must be binary");
        }
        return Vertex.join(length, readSpecies(tree, tree.firstDaughterOfNode(node), fallback, labels),
                readSpecies(tree, tree.lastDaughterOfNode(node), fallback, labels));
    }

    static Vertex projectGene(Vertex gene, Set<String> included, Map<String, String> association) {
        if (gene.tip()) {
            return included.contains(association.get(gene.label())) ? gene : null;
        }
        var left = projectGene(gene.children().get(0), included, association);
        var right = projectGene(gene.children().get(1), included, association);
        if (left == null) return right;
        if (right == null) return left;
        return Vertex.join(0, left, right);
    }

    @Override
    public void calculateNumber(Tree tree, MesquiteNumber result, MesquiteString resultString) {
        if (result == null) return;
        clearResultAndLastResult(result);
        try {
            if (tree == null || !tree.getRooted() || tree.hasReticulations()) {
                throw new IllegalArgumentException("candidate species tree must be rooted");
            }
            initialize(tree);
            var block = getBlock();
            Set<String> species = new HashSet<>();
            var candidate = readSpecies(tree, tree.getRoot(), defaultLength, species);
            double score = 0;
            for (var gene : block.genes()) {
                var projection = projectGene(gene, species, block.association());
                if (projection != null) {
                    score += MscTopology.logProbability(candidate, projection, block.association());
                }
            }
            result.setValue(score);
            if (resultString != null) resultString.setValue("MSC log likelihood for block " + toExternal(currentBlock)
                    + " (" + block.genes().size() + " supplied gene trees): " + score);
            saveLastResult(result);
            saveLastResultString(resultString);
        } catch (IllegalArgumentException error) {
            if (resultString != null) resultString.setValue("MSC likelihood unassigned: " + error.getMessage());
        }
    }
}
