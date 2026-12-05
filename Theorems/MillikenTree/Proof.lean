import Theorems.MillikenTree.Lemmas.Induction

/-!
# Milliken's tree theorem: proof

The proof is in the `List ℕ` model of the copied Halpern–Läuchli development, by induction on `n`
(Todorcevic, *Introduction to Ramsey Spaces*, §6.1):

* Lemma 1 (`Lemmas/Transfer.lean`, `A_of_MT`): statement A follows from `MT n` for all `n ≥ 1`,
  by coding the tree as a set of lists and the locked A↔B equivalence;
* Lemma 2 (`Lemmas/Finite.lean`, `Lemmas/Bridge.lean`): finite strong subtrees, `MT 1`;
* Lemma 3 (`Lemmas/Homog.lean`, `homog_step`): one end-homogeneity step, from Halpern–Läuchli
  (`singleStep`, `SS d`), and gluing;
* Lemma 4 (`Lemmas/Induction.lean`): the fusion of the steps and the induction `MTrel n → MTrel (n+1)`,
  proved relative to a strong subtree so that `MT n` applies inside the fused tree.
-/

namespace TuriMath.MillikenTree

/-- **Milliken's tree theorem**, statement A. -/
theorem main : A.Statement := Lemmas.A_of_MT Lemmas.mt_all

end TuriMath.MillikenTree
