# A Proof of the Flexible Atom Conjecture

[Paul Winkler](https://orcid.org/0009-0002-7080-4875)

[Read the paper (PDF)](flexible_atom.pdf) · [LaTeX source](flexible_atom.tex) · [Lean 4 formalisation](FlexibleAtomConjecture.lean)

**Theorem.** Every finite integral relation algebra with a flexible atom has a square representation on a finite set.

The proof adapts [Carter's construction of finite $k$-existentially complete triangle-free graphs](https://arxiv.org/abs/2611.38718v2) for $k=2$. For each vertex $z$ we distinguish two disjoint sets of out-neighbours, given by $z\to_1 x$ and $z\to_2 x$. We prescribe a diversity atom for each set.

## From the paper to Lean

[`FAC.RA`](FlexibleAtomConjecture.lean#L17-L45) defines a finite integral relation algebra. The fields `cycleL` and `cycleR` state the cycle law for arbitrary elements of the algebra. [`FAC.RA.Rep`](FlexibleAtomConjecture.lean#L561-L569) defines a square representation on a nonempty set $A$ as an embedding into the algebra of all binary relations on $A$.

| Paper | Lean declaration |
| --- | --- |
| Flexible atom | [`FAC.RA.Flexible`](FlexibleAtomConjecture.lean#L51-L55) |
| The relations $\to_1$ and $\to_2$ in (2) | [`FAC.X.Hit`](FlexibleAtomConjecture.lean#L228-L229) |
| The set $A$ in (3) | [`FAC.RA.Labels.Good`](FlexibleAtomConjecture.lean#L410-L411) |
| Every triangle in $A$ realises an allowed triple | [`FAC.RA.Labels.sound`](FlexibleAtomConjecture.lean#L445-L458) |
| The claim in the proof | [`FAC.RA.Labels.witness`](FlexibleAtomConjecture.lean#L461-L484) |
| Construction of the representation | [`FAC.RA.represent`](FlexibleAtomConjecture.lean#L571-L636) |
| Main theorem | [`FAC.RA.flexibleAtom`](FlexibleAtomConjecture.lean#L639-L658) |

## Checking the formalisation

The formalisation uses only the standard library of Lean 4.33.0. With [Elan](https://lean-lang.org/install/) installed, run the following commands in the repository root. Elan selects the version specified in [`lean-toolchain`](lean-toolchain).

```sh
lean --version
lean FlexibleAtomConjecture.lean
```

The last line of the Lean file prints the axioms used in the proof. The expected output is

```text
'FAC.RA.flexibleAtom' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Use of AI

ChatGPT 6.3 Astra generated the first version of the proof, which the author subsequently revised. ChatGPT generated the entire Lean formalisation.
