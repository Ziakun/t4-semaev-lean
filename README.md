# Counting zero sums on elliptic curves by valuations of Semaev polynomials

Lean formalization of three results from the manuscript by **Oleg Ziakun**.
The local valuation bound supplies the collision estimate for the factorial
theorem. The Lambert specialization then applies that theorem at an explicit
order. `T4Complete` is the public import for the complete development.

## Results

| Manuscript | Proof declaration | Compared declaration |
| --- | --- | --- |
| Theorem 1, inequality (1) | `T4.Geometric.semaev_V2` | `T4.Palomar.valuationBound` |
| Theorem 3 | `T4.Final.theorem_factorial_unconditional_good_primes4` | `T4.Palomar.factorialAsymptotic` |
| Corollary 7, Lambert specialization and failure of the base-sixteen criterion | `T4.Final.theorem_lambert4_unconditional` | `T4.Palomar.lambertSpecialization` |

**Local bound.** For integral curve coefficients and any good prime `p > 3`,
consider `n ≥ 3` prescribed integer abscissas `x` and their nonzero Semaev value
`N = Sₙ(x; A, B)`. The number of ordered affine tuples with those residue
abscissas and sum zero is at most `2 · ordₚ(|N|)`. The count allows repeated
abscissas. A point with ordinate zero is counted once in a given slot.
`S₃` has leading coefficient `(x₁ − x₂)²` in the third abscissa. The higher
polynomials use fixed-degree Sylvester resultants over the integral
multivariate coefficient ring, eliminating the intermediate abscissa before
substituting `x`, `A` and `B`.

In the local proof, p-adic lifts have distinct signed sums. The reduction of
the lifts gives a fibre count, and a Galois orbit estimate cancels the factor
from redundant sign choices on points of order two. A root-valuation bound
then controls the count by the valuation of the original specialization.

**Factorial theorem.** Given `K > 0` and any reserve `v(p) → ∞`, the proof
chooses one set of good primes of relative natural density one before the
error tolerance is specified. The integer order `m` ranges from `2` to
`K log log p`. Let `F` consist of the affine points above the interval from
`1` to `⌊p^(1/m)⌋`. Under `m! ≥ v(p) 4^m log(2p)`, the cardinality of `mF`
is asymptotic both to `|F|^m/m!` and to `p/m!`. Both uniqueness fractions
tend to one, one among size-`m` multisets and one among represented targets.
For order `r = m − 1` on the same interval, the asymptotic to `|F|^r/r!`
and both uniqueness conclusions hold throughout the entire stated range
of `m`. The reserve may be nonmonotone.

**Lambert specialization.** With `Λ = log log p`, the chosen order is the
ceiling of `Λ / W₀(Λ/(4e))`, where `W₀` is the nonnegative inverse of
`w ↦ w exp w`. Lean uses `m(0) = m(1) = m(2) = 2` to make the definition total.
The factorial and uniqueness conclusions hold at that order and one order
lower on the same interval and density-one set. At the rounded order, for
every reserve tending to infinity along the naturals, the criterion with
`16^m` eventually fails.

The coefficient two controls the local count. The base four occurs in a
sufficient global condition. The manuscript proves sharpness of the local
coefficient with explicit examples, a divisibility consequence in Corollary 2,
the unrestricted estimate (8) in Proposition 6, the broader comparisons and
rounded-order difference in Corollary 7, and Corollary 8. The table defines
the scope of this submission. The optimal global exponential base remains open.

## Reproduction

Use Linux with a working `bwrap`, Lean **4.35.0** at
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and the Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Lake resolves the exact Git
revisions recorded in `lake-manifest.json`. The Mathlib cache provides
compiled Mathlib objects. The project build compiles the bundled prerequisites
and T4 from source in a fresh checkout. Allow ample disk space for Lean,
Mathlib, and the project build. Python 3 and Ruby run the verification scripts.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake build Challenge Solution
ruby scripts/validate-formalization.rb
lake env lean T4Audit.lean > /tmp/t4-axioms.log
python3 scripts/checkAxioms.py /tmp/t4-axioms.log
python3 scripts/checkStatementAgreement.py
LEAN_NUM_THREADS=2 lake env leanchecker --verbose T4 T4Complete Solution
./scripts/verify-comparator.sh
```

`Challenge.lean` imports only Mathlib and contains three deliberate proof
holes. `Solution.lean` imports the full proof project. The axiom audit
covers twenty original declarations and the three public statements.
The definition audit checks equality of the independent definitions with the
implementation in Lean. Comparator checks the exported theorem statements and
the types of the definitions explicitly listed in `comparator.json`. The
Comparator script uses the project's Lean toolchain and the upstream sandbox.
Its independent kernel checks are distinct from `leanchecker`.
Local verification establishes properties of the tested Lean declarations.
Palomar registration and mathematical peer review are separate processes.

To reproduce the original single-unit version, check out `t4-source-v1` in a
separate checkout. Follow that revision's README and run its `reproduce.py`
with an unused output directory outside the checkout. The tag preserves the
entire original formal source tree, including its version and hash inventory.

## Verification status

The modular build covers the full T4 proof and the three public statements.
The Lean audit reports only `propext`, `Classical.choice` and `Quot.sound` for
the three public statements. The definition audit checks the sixteen entries
listed in `comparator.json`, including the two independently elaborated
versions of the Semaev recursion. Use the reproduction commands to check the
exact revision selected for submission and obtain the kernel verdicts.

## Provenance

T4 adapts the interval-sum development by Diana Sulmone at the exact
commit listed in [NOTICE](NOTICE). The adaptation uses the valuation bound
in the dyadic collision argument, keeps the two endpoint floors in the tail
estimate, and replaces the previously published base-64 criterion by a base-four
criterion. Sulmone's earlier theorem also includes the order-one-lower case.
[EllipticCoverage paper](https://hexagonmath.org/2612.00647v1)

[NOTICE](NOTICE) and [provenance](provenance/) retain the licences and source
credits for EllipticCoverage, CCDN, Tau Ceti and the Burgess development.
The [port record](provenance/patches/modulePort.md) maps the original sections
to the new modules. The Lean source is under [Apache-2.0](LICENSE).
OpenAI ChatGPT assisted with mathematics, proof engineering and drafting.
OpenAI Codex prepared and checked the module port and submission files.

The submission layout follows PalomarTemplate
`2891de4c48955af824969a263d31b25e7a9a1406`, PalomarPolicy
`948d98a183daabdf3936c9524d3900ebe896d790` and the toolchain requirements
from PalomarSubmission `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.
[Submission instructions](https://palomar-registry.org/how-to-submit)
