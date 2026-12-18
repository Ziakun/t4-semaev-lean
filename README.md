# Can a sum on an elliptic curve tell us which points were added?

An elliptic curve has a rule for adding points. Adding points in a
different order always gives the same answer. What happens if we change
the points themselves?

Different choices can give the same sum. This research shows that such
coincidences become rare when we restrict the x-coordinates to a short
interval and choose the number of points as described below. In that
setting, **almost every sum we can make determines the points that went
into it**, up to their order.

This repository contains the paper *Counting zero sums on elliptic curves
by valuations of Semaev polynomials* by **Oleg Ziakun** and machine-checked
proofs of three results. Lean 4 is a proof assistant that checks each
step of a mathematical argument against its definitions and assumptions.

[Read the paper (PDF)](docs/T4%20Paper.pdf) · [LaTeX source](docs/T4Paper.tex) · [The three statements in Lean](Solution.lean) · [Reproduce the checks](#reproduction)

- **Preprint** on [Hexagon (2612.02823v1)](https://hexagonmath.org/2612.02823v1)
- **Lean proof archive** on [Zenodo (DOI 10.5281/zenodo.25372243)](https://doi.org/10.5281/zenodo.25372243)

## Two pairs, one sum

Take the curve $y^2 = x^3 - x + 1$ and do arithmetic modulo 19. This means
that we keep only the remainder after division by 19. Using the curve's
addition rule, we can write the four-point example in the paper as two sums.

| First point | Second point | Sum on the curve |
| --- | --- | --- |
| (1, 1) | (2, 11) | **(2, 8)** |
| (3, 14) | (4, 17) | **(2, 8)** |

All four points have x-coordinates between 1 and 4. Even in that short
interval, at least two different pairs give the answer (2, 8).
We call this a **collision**. Swapping the two points in a pair does
not count as a collision.

This is why counting pairs can overestimate the number of distinct sums.
The same problem arises with three or more points. To predict how many
different sums we can make, we need to know how often collisions occur.

## What the paper shows

**How many sums are there?** Work modulo a prime $p$. Choose $m$ points,
allowing repeats, from the part of the curve where the x-coordinates run
from 1 to $\lfloor p^{1/m}\rfloor$. Under the conditions below, the number
of distinct sums is approximately $p/m!$. The factorial $m!$ counts the
ways to reorder $m$ distinct points. Three distinct points have six possible
orders, and all six give the same sum.

**How often is the answer unique?** As $p$ grows, two proportions approach
100%. Almost every unordered choice of points gives a sum that no other
choice gives. And among the sums we can actually make, almost every one
comes from a single unordered choice. These conclusions hold along a set
of primes of *density one*, meaning that the fraction of primes covered
tends to 100% as we look further out.

**What changed from earlier work?** Diana Sulmone proved these conclusions
under a condition involving $64^m$. This paper replaces that factor with
$4^m$, so the condition is easier to satisfy. It also gives an explicit
choice of $m$ for which the conclusions hold even though a condition using
$16^m$ eventually fails. Whether 4 is the best possible base remains open.

## Why zero sums appear in the title

A collision $P + Q = R + S$ can be rewritten as
$P + Q + (-R) + (-S) = O$, where $O$ is the zero point of the curve.
Negating a point keeps its x-coordinate. This turns the collision problem
into a counting question. **If we fix the x-coordinates, how many ways
can we choose the y-coordinates so that the points add up to zero?**

A Semaev summation polynomial takes the prescribed x-coordinates and the
curve coefficients and produces an integer $N$. When $N$ is nonzero, the
exponent of $p$ in the prime factorization of $|N|$ is called the *valuation*.
The first theorem bounds the number of ordered solutions by **twice
that exponent** for every good prime.

In the example above, the four x-coordinates give $N = -258096$.
It is divisible by 19 exactly once, so the bound allows at most **two**
ordered zero sums with those x-coordinates in that order. The collision
gives one. Negating all four points gives the other. The proof uses this
kind of bound across many primes to control how often sums coincide.

## The three results proved in Lean

The proofs form one development. The local bound feeds into the counting
theorem, which then applies to an explicit choice of the number of summands.

### 1. A bound for fixed x-coordinates (Theorem 1, inequality (1))

Fix integers $A,B$ and the curve $y^2=x^3+Ax+B$. A good prime here is a
prime $p>3$ that does not divide $4A^3+27B^2$. Fix $n\ge 3$ integer
x-coordinates $\mathbf{x}=(x_1,\ldots,x_n)$.

Let $R_p(\mathbf{x})$ count the ordered tuples of affine points modulo $p$ with
these x-coordinates in the prescribed order and sum $O$. If the integer
$N=S_n(x_1,\ldots,x_n;A,B)$ is nonzero, then

$$
R_p(\mathbf{x}) \le 2 \cdot \mathrm{ord}_p(|N|).
$$

Here $\mathrm{ord}_p(|N|)$ is the exponent of $p$ in the prime factorization
of $|N|$. For example, if $p$ divides $N$ but $p^2$ does not, there are
at most two such tuples.

Repeated x-coordinates are allowed. A point with $y=0$ counts once in
its position, since it is its own negative.

### 2. Counting distinct sums and unique representations (Theorem 3)

Fix a nonsingular curve as above, a constant $K>0$ and any function
$v(p)\to\infty$, which need not be monotone. One density-one set of good
primes works for every error tolerance, uniformly for integers
$2\le m\le K\log\log p$.

Let $F$ contain all affine points with $1\le x\le\lfloor p^{1/m}\rfloor$.
Write $mF$ for the set of sums of $m$ points from $F$, allowing repetitions.
When $m!\ge v(p) \cdot 4^m\log(2p)$, we have

$$
|mF|\sim\frac{|F|^m}{m!}\sim\frac{p}{m!}.
$$

Here $\sim$ means the ratio tends to one. Both uniqueness proportions
described above tend to one as well. For $r=m-1$ on the **same interval**,
we get $|rF|\sim |F|^r/r!$ and both uniqueness limits throughout the full
range of $m$, without the factorial condition.

### 3. An explicit number of summands (part of Corollary 7)

For $\Lambda=\log\log p$, choose

$$
m=\left\lceil\frac{\Lambda}{W_0(\Lambda/(4e))}\right\rceil,
$$

where $W_0$ inverts $w\mapsto w e^w$ for $w\ge 0$. The conclusions of
Theorem 3 hold for $m$ and $m-1$ on the same interval and density-one set.
At this $m$, the inequality $m!\ge v(p) \cdot 16^m\log(2p)$ eventually fails
for every $v(p)\to\infty$. Lean sets $m(0)=m(1)=m(2)=2$ to define the
function on all natural numbers.

## From the paper to the proofs

Import [`T4Complete`](T4Complete.lean) to use the full development.
The last column links to the statements checked by Comparator in
[`Solution.lean`](Solution.lean), using their short names.

| Paper | Proof in Lean | Compared declaration |
| --- | --- | --- |
| Theorem 1, inequality (1) | [`T4.Geometric.semaev_V2`](T4/LocalValuation.lean#L174) | [`valuationBound`](Solution.lean#L19) |
| Theorem 3 | [`T4.Final.theorem_factorial_unconditional_good_primes4`](T4/Factorial.lean#L28) | [`factorialAsymptotic`](Solution.lean#L27) |
| Corollary 7, Lambert order and failure of the base-16 criterion | [`T4.Final.theorem_lambert4_unconditional`](T4/Lambert.lean#L26) | [`lambertSpecialization`](Solution.lean#L53) |

**Scope of the formalization.** The paper also proves that the coefficient
2 in the local bound is best possible. This sharpness result and its
examples are outside the three Lean statements, as are Corollary 2,
the unrestricted estimate (8) in Proposition 6, the general comparison
of bases and the rounded-order difference in Corollary 7, and Corollary 8.

<details>
<summary>How the local proof works</summary>

The normalization of $S_3$ gives leading coefficient $(x_1-x_2)^2$ in
the third variable. Higher polynomials use fixed-degree Sylvester
resultants over the integral multivariate coefficient ring. The recursion
eliminates the intermediate x-coordinate before substituting the integer
coordinates and curve coefficients.

The proof chooses p-adic lifts so that distinct sign choices give distinct
sums. Reduction can merge sign choices when a point is its own negative.
A bound on the size of a Galois orbit compensates for that overcount.
A root-valuation estimate then bounds the number of tuples in terms of
the original integer $N$.

</details>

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
These checks verify the formal proofs. Independent mathematical peer
review is a separate process.

To reproduce the original single-unit version, check out `t4-source-v1` in a
separate checkout. Follow that revision's README and run its `reproduce.py`
with an unused output directory outside the checkout. The tag preserves the
entire original formal source tree, including its version and hash inventory.

## Verification status

A clean clone of [commit `49e416f`](https://github.com/Ziakun/t4-semaev-lean/commit/49e416f2f09751c74791e493b7c0c582c2512117)
passed the build, source and metadata checks, axiom and definition audits,
`leanchecker` and Comparator for all three statements.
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
