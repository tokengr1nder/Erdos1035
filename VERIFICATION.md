# Verifying Erdős Problem 1035

The solution is [`Erdos1035.erdos_1035`](Spanning.lean). Its imports are
the modules under `Spanning/` and their Mathlib dependencies. The comparison
target in [`Challenge.lean`](Challenge.lean) is a separate library.
Its single `sorry` marks the theorem to be proved for Comparator. The
solution never imports that library.

## Reproduce the checks

Use the committed Lean 4.36.0 toolchain and Lake manifest. The Mathlib
revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With the
dependencies available, run the following commands from the project root.

```sh
lake --wfail build Spanning
lake env leanchecker --fresh --verbose Spanning
```

To inspect the result in Lean, put the following in a separate file
and run `lake env lean` on that file.

```lean
import Spanning

#check Erdos1035.erdos_1035
#print axioms Erdos1035.erdos_1035
```

The axiom list is `[propext, Classical.choice, Quot.sound]`.

## Statement and kernel checks

The release check compared the theorem header and the entire
`SimpleGraph` block with the [problem statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1035.lean)
and [hypercube source](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean)
at the same Formal Conjectures commit. The theorem header is identical.
The only difference inside the graph block is the proof of symmetry.
A direct use of `Finset.filter_congr` and `ne_comm` avoids a private
simplifier lemma whose name would otherwise differ between modules.

To check the definition and the theorem independently, we renamed the
original graph to `officialCube` and used it in the original proposition,
called `OfficialTarget`. Lean accepted both checks.

```lean
theorem verifiedCube (n : Nat) : SimpleGraph.hypercube n = SimpleGraph.officialCube n := rfl
theorem verifiedOfficial : OfficialTarget := Erdos1035.erdos_1035
```

The release build used precompiled dependencies checked against the manifest.
A fresh kernel replay of this type check and its imports succeeded.
The proof, the large-dimension placement theorem and the type check each
use only the three axioms above.

The [Comparator configuration](comparator.json) compares just
`Erdos1035.erdos_1035`, with the same three permitted axioms.
The cube definition is present in full on both sides. The
[preflight workflow](.github/workflows/preflight.yml) pins the Palomar
verification pipeline and can be run manually on the commit to be checked.
