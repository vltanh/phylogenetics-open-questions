# Maximum width divided by height

**Claimed for fischer2023-balance.53.** The height-marked recurrences compute both the expectation and variance of the maximum-width/maximum-depth index for every leaf count (nge2) under both uniform labelled sampling and Yule growth. At four leaves these moments are (14/15,64/225) under uniform sampling and (10/9,32/81) under Yule. The uniform limiting law has mean greater than one half and positive variance. Under Yule the mean grows as (n/(c\sqrt{\pi}(\log n)^{3/2})) with (c\approx4.31107). [Original question, pp. 311–312](https://doi.org/10.1007/978-3-031-39800-1_23) · [Companion width PR](https://github.com/vltanh/phylogenetics-open-questions/pull/607)

Read the [manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), [research and verification audit](docs/REPORT.md) or [compared Lean statements](lean/palomar/WidthHeight/Challenge.lean). The [Palomar source metadata](lean/palomar/WidthHeight/formalization.yaml) identifies the literature inputs. The twelve implementation targets currently have twelve explicit proof holes. Lean compilation and kernel checks were deferred.

```sh
python3 checks/ratio.py 48 uniform
python3 checks/ratio.py 26 yule
python3 checks/verify.py
```
