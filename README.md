# Erdős problem 1035 in Lean

[Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000201) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1035.lean) · [Erdős problem 1035](https://www.erdosproblems.com/1035)

**Solved. The answer is yes.** This is a complete Lean proof of
[Erdős problem 1035](https://www.erdosproblems.com/1035).

The theorem is due to Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
[*Spanning hypercubes in graphs of high minimum degree*](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.pdf)
(Theorem 1, 2026), who also wrote the [first Lean proof](https://github.com/Ghuffy1/erdos-1035/tree/c57dc858acc3aa88cf3f04f3a9c6166065d920a5).
The Lean proof here is independent of theirs and follows their paper.

The theorem [`Erdos1035.erdos_1035`](Spanning.lean) says the following.

There is a constant $c>0$ such that for every natural number $n$, every
simple graph on $2^n$ vertices with minimum degree strictly greater than
$(1-c)2^n$ contains a spanning copy of the $n$-dimensional hypercube.
Its vertices are the $n$-bit words, and two words are adjacent exactly
when they differ in one coordinate. The copy need not be induced.

The [statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1035.lean)
and [cube definition](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean)
come from Formal Conjectures under Apache 2.0. The project pins Lean
4.36.0 and the Mathlib revision of that snapshot.

## The proof in brief

The paper proves that $c=1/(2\cdot 10^{250})$ works. Here the existential
statement lets us take a smaller constant. Put $D=2^{64}$ and $N=D^{16}$.
The [reduction](Spanning/Main.lean) takes

$$c=\min\left(\frac{1}{2D^{10}},\,2^{-N}\right).$$

For dimension $r\le N$, the hypothesis would force every degree to
exceed $2^r-1$. This removes the separate finite-dimensional argument.
For $r=n+1>N$, split the host into equal parts. Deleting one coordinate
identifies each parity class of the cube with the $n$-bit words. A row
needs edges to its own word and the words differing in one bit.

1. [Shared samples](Spanning/Windows.lean) and [nested column sets](Spanning/Reservoir.lean)
   give each row a list of prescribed neighbors. After fixing the
   [heights](Spanning/Heights.lean), [selection](Spanning/Selection.lean)
   draws the level-zero sample again. Each position of height zero or
   one uses the whole level-one window to cover all nearby samples.
2. [Greedy assignment and uniform completion](Spanning/Switching.lean)
   give a distribution on the first permutation. [Comparison with independent labels](Spanning/Comparison.lean)
   and [separated moments](Spanning/Moment.lean) bound the probability of
   failure even when rows are dependent.
3. [Interpolation](Spanning/Selection.lean) combines the test estimates
   at all heights. [Matching](Spanning/Comparison.lean) produces the two
   permutations, using [Hall's theorem](Spanning/Hall.lean) for the second.

## Checking the proof

With the pinned dependencies available, run `lake --wfail build Spanning`.
The following two lines in a separate Lean file check the final declaration.

```lean
import Spanning
#print axioms Erdos1035.erdos_1035
```

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
[Verification notes](VERIFICATION.md) explain the kernel replay and the
separate [Comparator statement](Challenge.lean). The proof has no placeholders.

## Authorship and license

OpenAI Codex wrote and checked the Lean development under the direction
of Tokengrinder. The [formalization record](formalization.yaml) describes
the sources, adaptations and review.
This project is licensed under the [GNU General Public License, version 3](LICENSE), and the Formal Conjectures statement and hypercube code remain under the [Apache License 2.0](LICENSES/Apache-2.0.txt). See [NOTICE](NOTICE) for the portions from Formal
Conjectures.
