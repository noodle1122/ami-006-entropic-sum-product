# Reproduction guide

## Manuscript

With a standard TeX Live installation, run `pdflatex -halt-on-error -interaction=nonstopmode main.tex` twice in the paper directory. Alternative: `tectonic main.tex` (the first run may download the public TeX bundle; after caching, `tectonic --only-cached main.tex`). The included PDF is built from the included source. A build only verifies typesetting.

## Finite regression tests

From the repository root, use Python 3.12 or compatible (standard library only; do not use Python's `-O` option, since these tests use assertions).

```sh
python -B verification/python/adversarial_checks.py --check
python -B verification/python/independent.py
```

The first prints `MATCH`; it checks its included reference JSON. Compare the second JSON output with `verification/python/independent-expected.json` by values. These programs exercise posterior sampling, label bounds, finite lines and entropy identities on selected rational examples. They do not prove an inequality for arbitrary laws or prove the incidence theorem. Some entropy sanity checks use numerical arithmetic.

## Partial Lean verification

Install Elan/Git. From `verification/lean`, the included toolchain pins Lean 4.36.0 and the Lake files pin Mathlib and its dependencies. On a new checkout, fetching public dependencies and precompiled cache requires internet access. Do not run `lake update` when reproducing the locked snapshot.

```sh
lake exe cache get
lake env lean -DwarningAsError=true Geometry.lean
```

Inspect the `#print axioms` output. The expected axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`; none should contain `sorryAx` or a new custom axiom. Verified statements cover anchor geometry, injectivity, grid counts and finite moment inequalities. The conditional cubic bound takes the rich-line estimate as a hypothesis. The Szemerédi–Trotter theorem, entropy/layer arguments and final 14/11 inequality are not formalized here.


## File integrity

From the repository root, run `sha256sum -c SHA256SUMS` on a system that provides GNU coreutils. The manifest hashes the distributed files byte for byte (excluding itself); it does not authenticate a publisher or imply mathematical correctness. Rebuilding the PDF may change its bytes without changing its mathematical content.
