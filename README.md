# Exactly 42 fixed probes distinguish 360 rotations

**One wheel, 360 possible rotations, and a fixed row of sensors.** Can the row tell every rotation apart? The wheel has 40 lights. Number positions from 0 through 359 and turn on exactly the multiples of 20, 24, 36 or 45. A sensor at position $i$ reads the state of $i+h$ for an unknown shift $h$, with wraparound. The same sensors must work for all shifts.

The pattern comes from the crossing sites of a four-arm spiral. The problem here is self-contained. If a particular rotation is proposed, a few probes might certify it. Here the observer starts without a proposed rotation. A single collection of observations must separate all 64,620 unordered pairs.

## A construction you can check

Read every position in these six inclusive intervals.

| Start | 0 | 12 | 24 | 33 | 39 | 51 |
|---|---:|---:|---:|---:|---:|---:|
| End | 8 | 20 | 26 | 35 | 47 | 59 |
| Count | 9 | 9 | 3 | 3 | 9 | 9 |

The following independent calculation checks the upper bound. The Lean proof also checks separation by exact computation.

```python
intervals = [(0,8), (12,20), (24,26), (33,35), (39,47), (51,59)]
probes = [i for a, b in intervals for i in range(a, b + 1)]
def bit(i):
    return any(i % d == 0 for d in (20, 24, 36, 45))
words = {tuple(bit(i + h) for i in probes) for h in range(360)}
assert len(probes) == 42 and len(words) == 360
```

## Why 41 can never work

Fix a residue $r$ modulo 3. Compare six shifts $-r+3(z+20k)$ modulo 360 for a fixed $z$ and $k=0,\ldots,5$. Every probe outside class $r$ gives the same bit across these six shifts. The tests for divisibility by 24, 36 and 45 fail there, and the test for 20 is unchanged by a 60-step move.

Write each probe inside the class as $r+3j$. Group the indices $j$ by remainder modulo 4 and color them by remainder modulo 5. Varying $z$ selects any group and color. The six-state argument shows that every group needs at least three probes. Under a budget of 13, each of the five colors must occur in a group of size three, and every such color must occur at least three times in the class. That requires 15 probes, contradicting the budget. Thus each of the three classes needs at least 14. The intervals above attain 42 in total.

## What Lean checks

- `ElasticSpiral.Uniform.minimum` proves that 42 is the least cardinality of a fixed separating set.

The shifts are integers from 0 through 359. Probe indices can be any natural numbers. This concerns exact noiseless bits, a fixed set chosen in advance and pairwise separation. Nonempty signatures are not required. Adaptive search and continuous shifts are outside this theorem.

[Read the independent statements](Challenge.lean) · [Inspect the proofs](Solution.lean) · [Review the comparison](comparator.json)

## Reproduce

The project pins Lean and Mathlib v4.37.1. From a fresh checkout with elan installed, run the following commands. The cache step is optional.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Comparator uses Linux and bubblewrap. The deliberate `sorry` placeholders in the independent Challenge mark the statements to compare. The Solution and its proof dependencies have no holes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Origin

This result appears in *Forty-two fixed probes are necessary and sufficient* by Cassandra Gustafson (ElasticSpiral02/Uniform42.md, upper and lower bounds, and Elastic_Spiral_02.pdf, p. 5, 19 December 2026). The private source is cited for provenance. This repository contains the full definitions and proofs needed to read and check the claims.

Cassandra Gustafson directed the work in natural language. AI systems developed the mathematical arguments and generated the Lean statements, proofs, examples and exposition. The work has had no independent human peer review. Historical priority remains open. See [sources and methods](formalization.yaml).

[Apache License 2.0](LICENSE)
