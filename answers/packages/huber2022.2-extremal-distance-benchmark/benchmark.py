"""Paired trials for the graph panel declared in protocol.md."""
import argparse
import csv
import gc
import json
import os
import platform
import subprocess
from itertools import permutations
from pathlib import Path
from time import perf_counter_ns, process_time_ns

from experiment import (CASES, MODES, Counter, Random, encode, factors, host,
                        isomorphic, nx, prod, reconstruct, sys)

def timed(f, *args):
    wall, cpu = perf_counter_ns(), process_time_ns()
    obj = f(*args)
    return obj, perf_counter_ns()-wall, process_time_ns()-cpu

def fields(file, names):
    writer = csv.DictWriter(file, names.split())
    writer.writeheader()
    return writer

def read(path):
    p = Path(path)
    return p.read_text().strip() if p.exists() else None

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path("data"))
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True)
    rng = Random(297)
    if os.getenv("PYTHONHASHSEED") != "0" or len(os.sched_getaffinity(0)) != 1:
        raise SystemExit("run with taskset -c 2 env PYTHONHASHSEED=0")
    core, = os.sched_getaffinity(0)
    root = f"/sys/devices/system/cpu/cpu{core}"
    meta = dict(python=sys.version, executable=sys.executable, platform=platform.platform(),
                nx=nx.__version__, affinity=sorted(os.sched_getaffinity(0)), hashseed=os.getenv("PYTHONHASHSEED"),
                governor=read(root+"/cpufreq/scaling_governor"), siblings=read(root+"/topology/thread_siblings_list"),
                turbo_disabled=read("/sys/devices/system/cpu/intel_pstate/no_turbo"), gc="disabled in trials",
                lscpu=subprocess.check_output(["lscpu"],text=True), memory=read("/proc/meminfo").splitlines()[0],
                start_utc=subprocess.check_output(["date","-u","-Iseconds"],text=True).strip())
    (args.out/"machine.json").write_text(json.dumps(meta,indent=2)+"\n")
    with (args.out/"trials.csv").open("w",newline="") as tf, (args.out/"cases.csv").open("w",newline="") as cf:
        trials = fields(tf, "family size replicate position mode encode_ns encode_cpu_ns recon_ns recon_cpu_ns select_ns update_ns assembly_ns")
        cases = fields(cf, "family size status leaves vertices total_occ max_occ input_bins max_bins graph_ns graph_cpu_ns factors_ns factors_cpu_ns updates occ_read occ_written bins_read bins_written")
        for family,size in CASES:
            g_n, gw, gcpu = timed(host, family,size)
            g,n = g_n
            table, fw, fcpu = timed(factors, g,n)
            occ = [prod(len(f) for f in cell) for cell in table.values()]
            row = dict(family=family,size=size,leaves=n,vertices=len(g),total_occ=sum(occ),max_occ=max(occ),
                       graph_ns=gw,graph_cpu_ns=gcpu,factors_ns=fw,factors_cpu_ns=fcpu)
            if sum(occ)>1_000_000 or max(occ)>262_144:
                cases.writerow(dict(row,status="size cap"))
                cf.flush()
                continue
            counters = Counter()
            baseline = None
            for mode in MODES:
                prepared = encode(table,n,mode)
                if baseline is None:
                    baseline = prepared[:2]
                assert baseline == prepared[:2]
                output, _ = reconstruct(prepared,mode,counters if mode=="histogram" else None)
                assert isomorphic(g,output,n)
                if mode=="histogram":
                    bins = [len(cell) for cell in prepared[2].values()]
                    row.update(input_bins=sum(bins),max_bins=max(bins))
                del prepared,output
            cases.writerow(dict(row,status="measured",**counters))
            cf.flush()
            orders = []
            for _ in range(2):
                block = list(permutations(MODES))
                rng.shuffle(block)
                orders += block
            for rep,order in enumerate(orders,1):
                for pos,mode in enumerate(order,1):
                    gc.collect()
                    gc.disable()
                    try:
                        prepared,ew,ec = timed(encode,table,n,mode)
                        (output,(sw,uw,aw)),rw,rc = timed(reconstruct,prepared,mode)
                    finally:
                        gc.enable()
                    # Inputs, outputs and survivor checks stay outside trials.
                    assert baseline == prepared[:2] and isomorphic(g,output,n)
                    del prepared,output
                    trials.writerow(dict(family=family,size=size,replicate=rep,position=pos,mode=mode,
                                         encode_ns=ew,encode_cpu_ns=ec,recon_ns=rw,recon_cpu_ns=rc,
                                         select_ns=sw,update_ns=uw,assembly_ns=aw))
            tf.flush()
            print(family,size,"complete",flush=True)

if __name__ == "__main__":
    main()
