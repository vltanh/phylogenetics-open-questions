module
public import QuartetApprox.TreeWordInstallForkTail
public import QuartetApprox.TreeWordInstallRun
@[expose] public section
namespace QuartetApprox.TreeWordInstall.FixedProgram

/-- The actual save/pop/build/plug controller discharges the installer
composition contract; the final static interpreter needs no fork oracle. -/
theorem tail_correct : TailCorrect := forkTail_runs

end QuartetApprox.TreeWordInstall.FixedProgram
