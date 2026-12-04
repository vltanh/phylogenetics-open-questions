package mesquite.augistlikelihood.aAugistLikelihoodIntro;

import mesquite.lib.duties.PackageIntro;

/** Registers the independent AUGIST likelihood extension in Mesquite. */
public final class aAugistLikelihoodIntro extends PackageIntro {
    @Override
    public boolean startJob(String arguments, Object condition, boolean hiredByName) {
        return true;
    }

    @Override
    public String getName() {
        return "AUGIST Likelihood Package Introduction";
    }

    @Override
    public String getPackageName() {
        return "AUGIST Gene-topology Likelihood";
    }

    @Override
    public String getPackageVersion() {
        return "0.1";
    }

    @Override
    public String getExplanation() {
        return "Multispecies-coalescent likelihood scoring for fixed blocks of rooted gene trees.";
    }
}
