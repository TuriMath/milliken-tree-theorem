# Milliken's tree theorem

For a finitely splitting rooted tree T of height ω and a positive integer n, if the collection of all strongly embedded subtrees of T of height n is split into finitely many colour classes, then some strongly embedded infinite subtree R of T has all its own height-n strongly embedded subtrees inside a single colour class.

**Source:** Wikipedia, "Milliken's tree theorem"; K. R. Milliken, *A Ramsey theorem for trees*, J. Combin. Theory Ser. A 26 (1979).
**Status:** verified, Tier 3. First Lean proof as far as the lab's prior-work search found (Mathlib, Freek's lists, GitHub).

## What is checked

`Theorems/MillikenTree/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

| File | What it is |
|---|---|
| [`Theorems/MillikenTree/A.lean`](Theorems/MillikenTree/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/MillikenTree/B.lean`](Theorems/MillikenTree/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/MillikenTree/Equiv.lean`](Theorems/MillikenTree/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/MillikenTree/Proof.lean`](Theorems/MillikenTree/Proof.lean) | The proof of the theorem, assembled from `Lemmas/` |
| [`Theorems/HalpernLauchli/`](Theorems/HalpernLauchli) | The verified Halpern–Läuchli development, copied in verbatim (see its `PROVENANCE.md`) |
| [`data/tasks/MillikenTree.json`](data/tasks/MillikenTree.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## Proof

Induction on n (Todorcevic, *Introduction to Ramsey Spaces*, §6.1), built on the Halpern–Läuchli theorem. The statement is first transferred to a model where the tree is a set of lists of naturals, using the locked A↔B equivalence. Then n = 1 follows from finite strong subtrees. For the step n → n+1, one end-homogeneity step is obtained from Halpern–Läuchli and a gluing lemma, and these steps are fused along a sequence of finite approximations. The induction is stated relative to a strong subtree of T, so the hypothesis for n applies directly inside the fused tree.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
