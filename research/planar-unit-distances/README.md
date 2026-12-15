# Planar unit distances at every sufficiently large cardinality

Let $u(n)$ be the maximum number of unordered pairs at distance one
among $n$ distinct points in the Euclidean plane. We prove

$$
\lim_{n\to\infty}\frac{u(n)}{n^{651/625}}=+\infty.
$$

[UnitDistanceAll.lean](UnitDistanceAll.lean) states the existence result
as `OddLayers.all_size_unit_distance_651_625`. For every real $T$ there is
an $N$ such that each integer $n\ge N$ admits a set of exactly $n$ complex
numbers with at least $Tn^{651/625}$ unordered unit pairs. The theorem
uses Euclidean distance and divides the number of ordered pairs by two.
Reversal pairs the two orientations and the diagonal has distance zero.
[AuditUnitDistance.lean](AuditUnitDistance.lean) proves the limit directly
as `OddLayers.unit_distance_growth_all_sizes` using a supremum over natural
counts bounded by $n^2$.

The exponent is $1.0416$. [Chen and Wang, Corollary 1.5](https://hexagonmath.org/pdf/2611.00452v1)
give $1.041169920$ for every sufficiently large size. Stronger lower
bounds along subsequences answer a different question. The sharp
[unit-distance exponent](https://teorth.github.io/optimizationproblems/constants/84a.html)
remains open. This is a research contribution related to
[Erdős 90](https://lefttosolve.com/p/Erdos90.erdos_90), whose original
conjecture was previously disproved.

## Proof outline

The log sizes accessible in one tower leave gaps when the degree
doubles. Interleave degrees $2^k$ and $3\cdot 2^k$ and choose a separate
range of local parameters in each family. For example, before the
discriminant adjustment, the dyadic interval runs from $17.67905$ to
$30.395$ in log size per degree. The cubic interval, rescaled by $3/2$,
runs from $29.961$ to $35.4288$. It overlaps the first interval and
reaches past $2\cdot17.67905$. [ShiftedCover](ShiftedCover.lean)
checks coverage with the actual discriminant allowance.

1. [ExactIndex41](ExactIndex41.lean) specializes the tower at exact
   indices. [TowerCritical](TowerCritical.lean) gives both families of
   arithmetic levels, including the required relative residue bound.
   The proof uses a critical-line estimate instead of assuming a
   numerical zeta certificate from the literature.
2. Each place contributes a counting weight and an edge weight.
   [PlaneCosts](PlaneCosts.lean) and [CatalogCosts](CatalogCosts.lean)
   compute the respective costs. The cubic family drops the
   contribution over 29. [CatalogSums](CatalogSums.lean) verifies
   this empty slot and the integer allocations.
3. [FieldModel](FieldModel.lean) constructs a weighted window on the
   actual diagonal S-integers. [FieldDensity](FieldDensity.lean)
   converts the estimates to a planar unit-distance graph.
   [CatalogVariance](CatalogVariance.lean) supplies a common threshold
   for the variance condition. [CatalogGeometry](CatalogGeometry.lean)
   discharges the geometric estimates from the checked tables.
4. [GraphBand](GraphBand.lean) and [UnitTransfer](UnitTransfer.lean)
   pass to every sufficiently large cardinality. The available surplus
   in the pair count gives divergence at the stated exponent.

## Reproduction

The proof was compiled with Lean 4.35.0-rc2, commit
`11acb17ec6b07a8f9e9173e6845197929540936b`, and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. Each headline theorem
reports only `propext`, `Classical.choice` and `Quot.sound`. Local
`leanchecker -v UnitDistanceAll` and `leanchecker -v AuditUnitDistance`
replayed the named modules against their imports. These checks are
separate from Left to Solve's single-file checker.

Use Python 3.11 or later with assertions enabled. Prepare two source
checkouts at the following revisions and retain their licenses and notices.

- **N** — [Eric Naslund's unit-distance development](https://github.com/enaslund/unit-distance-bound-0.0427/tree/b43f0c5bfd7a3276597c6a47ad99b9e5b8d3d21f),
  revision `b43f0c5bfd7a3276597c6a47ad99b9e5b8d3d21f`. The tower,
  S-integer, and geometric arguments build on this work.
  [ExactTower.py](ExactTower.py) and [WindowProvider.py](WindowProvider.py)
  specialize eight source modules from this revision, tagged **D**.
- **P** — [spiderduckpig's planar-unit-distances development](https://github.com/spiderduckpig/planar-unit-distances/tree/ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85),
  revision `ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85`. This supplies
  the OAI analytic library and the critical-line transfer modules.
  The build uses the package revisions in this checkout's
  [manifest](https://github.com/spiderduckpig/planar-unit-distances/blob/ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85/lake-manifest.json).

[modules.txt](modules.txt) gives the dependency order, with **L** for
the 198 Lean files in this directory. The driver reconstructs the
3,463-module source tree from the three locations, normalizes line
endings to LF and verifies a SHA-256 digest of the ordered names and
individual source hashes. It leaves both upstream checkouts unchanged.

From this directory, substitute absolute paths for the example paths
below. The work directory must be new. For source verification only,
replace the last two options with `--prepare-only`.

```sh
python3 -X utf8 verify.py --git /usr/bin/git \
  --naslund /path/to/unit-distance-bound-0.0427 \
  --planar /path/to/planar-unit-distances \
  --work /path/to/new-work-directory \
  --lean /path/to/lean-4.35.0-rc2/bin/lean \
  --packages /path/to/planar-unit-distances/.lake/packages
```

For compilation the package directory must already contain the pinned
Git checkouts with matching compiled Mathlib and support libraries.
The driver makes no network requests. It builds one module at a time,
writes per-module logs, and checks both final axiom reports. A complete
source build is substantial. No change to the site's checker is needed.

Submitted by @kimihiro64 with OpenAI Codex. The new proof builds on
the cited work and is contributed under the repository's Apache-2.0 terms.
