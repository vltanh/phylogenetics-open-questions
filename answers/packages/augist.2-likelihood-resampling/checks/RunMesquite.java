import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;

import mesquite.Mesquite;
import mesquite.lib.CommandChecker;
import mesquite.lib.CommandRecord;
import mesquite.lib.MesquiteDouble;
import mesquite.lib.MesquiteThread;
import mesquite.lib.MesquiteTrunk;
import mesquite.lib.duties.TreeBlockFiller;
import mesquite.lib.duties.TreesManager;
import mesquite.lib.tree.TreeVector;
import mesquite.lib.Incrementable;
import mesquite.lib.MesquiteNumber;
import mesquite.lib.MesquiteString;
import mesquite.lib.NameReference;
import mesquite.lib.duties.NumberForTree;
import mesquite.lib.tree.Tree;
import mesquite.consensus.MajRuleTree.MajRuleTree;

/** Exercise the release's NEXUS reader, module loader, scorer and weighted consensus. */
public class RunMesquite {
    private static String clades(Tree tree, int node) {
        if (tree.nodeIsTerminal(node)) {
            return tree.getTaxa().getTaxon(tree.taxonNumberOfNode(node)).getName();
        }
        String names = "";
        for (int child = tree.firstDaughterOfNode(node); tree.nodeExists(child);
                child = tree.nextSisterOfNode(child)) {
            names += (names.isEmpty() ? "" : ",") + clades(tree, child);
        }
        if (node != tree.getRoot()) {
            double support = tree.getAssociatedDouble(NameReference.getNameReference("consensusFrequency"), node);
            System.out.println("CLADE " + names + " " + support);
        }
        return names;
    }

    private static void run(String[] inputs) throws IOException {
        MesquiteTrunk.startedAsLibrary = true;
        MesquiteThread.suppressInteractionAsLibrary = true;
        var app = new Mesquite(new String[]{"-w", "-b", "-nv", "-ne", "-nb"});
        for (int n = 0; n < inputs.length; n++) {
            System.out.println("INPUT " + n);
            process(app, inputs[n]);
        }
    }

    private static void process(Mesquite app, String input) throws IOException {
        MesquiteThread.setCurrentCommandRecord(new CommandRecord(true));
        var project = app.newProject(input, 1, true);
        if (project == null) throw new AssertionError("could not load NEXUS");
        var species = project.getTaxa(0);
        var manager = (TreesManager) project.getCoordinatorModule().findElementManager(TreeVector.class);
        System.out.println("AUGIST inputs " + project.getNumberTaxas() + " " + species.getName()
                + " " + manager.getNumberTreeBlocks(species)
                + " " + manager.getNumberTreeBlocks(project.getTaxa(1)));
        var filler = (TreeBlockFiller) manager.doCommand("setTreeSource",
                "#mesquite.augistlikelihood.AugistLikelihoodTrees.AugistLikelihoodTrees",
                CommandChecker.defaultChecker);
        if (filler == null) throw new AssertionError("module unavailable");
        var output = (TreeVector) manager.doCommand("newFilledTreeBlockIntS", "SpeciesTaxa home Winners",
                CommandChecker.defaultChecker);
        if (output == null || output.size() == 0 || manager.getTreeBlock(species, 1) != output) {
            throw new AssertionError("no stored winner block");
        }
        var scorer = (NumberForTree) filler.findEmployeeWithDuty(NumberForTree.class);
        var index = (Incrementable) scorer;
        var models = manager.getTreeBlock(species, 0);
        var value = new MesquiteNumber();
        for (int r = 0; r <= index.getMax(); r++) {
            index.setCurrent(r);
            for (int j = 0; j < models.size(); j++) {
                scorer.calculateNumber(models.getTree(j), value, new MesquiteString());
                if (!value.isCombinable()) throw new AssertionError("invalid score");
                System.out.println("SCORE " + (r+1) + " " + (j+1) + " " + value.getDoubleValue());
            }
        }
        for (int i = 0; i < output.size(); i++) {
            var tree = output.getTree(i);
            var weight = (MesquiteDouble) ((mesquite.lib.Attachable) tree).getAttachment(TreesManager.WEIGHT);
            System.out.println("VOTE " + tree.getName() + " " + weight.getValue());
        }
        var saved = Path.of(input + ".winners.nex");
        var serialized = manager.getNEXUSTreeBlock(output, null, true, true, true, true);
        Files.writeString(saved, Files.readString(Path.of(input)) + "\n" + serialized,
                StandardOpenOption.CREATE_NEW);
        var reopened = app.newProject(saved.toString(), 1, true);
        var reread = (TreesManager) reopened.getCoordinatorModule().findElementManager(TreeVector.class);
        var stored = reread.getTreeBlock(reopened.getTaxa(0), 1);
        if (stored == null || stored.size() != output.size()) throw new AssertionError("round trip");
        for (int i = 0; i < output.size(); i++) {
            Object weight = ((mesquite.lib.Attachable) stored.getTree(i)).getAttachment(TreesManager.WEIGHT);
            var original = (MesquiteDouble) ((mesquite.lib.Attachable) output.getTree(i))
                    .getAttachment(TreesManager.WEIGHT);
            if (!(weight instanceof MesquiteDouble w) || w.getValue() != original.getValue()) {
                throw new AssertionError("weight on reload " + weight + " vs " + original);
            }
        }
        var rule = new MajRuleTree();
        rule.setUseWeights(true);
        var consensus = rule.consense(stored);
        System.out.println("CONSENSUS " + consensus.writeTreeSimpleByNames());
        clades(consensus, consensus.getRoot());
    }

    public static void main(String[] args) {
        try {
            run(args);
            System.exit(0);
        } catch (Throwable error) {
            error.printStackTrace();
            System.exit(1);
        }
    }
}
