import Theorems.HalpernLauchli.Lemmas.Assembly
import Theorems.HalpernLauchli.Lemmas.SDSucc

/-!
# Halpern–Läuchli theorem: proof

The proof follows S. Unger, *A short proof of the Halpern–Läuchli theorem*, in statement B's
`List ℕ` model (`Lemmas/`), and is transported to statement A with `TuriMath.HalpernLauchli.equiv`:

* `sd_one` (Claim 1), and `sd_succ : SD d → SD (d+1)` (Claims 5–6), give `SD d` for all `d ≥ 1`;
* `ss_of_sd` (Claims 3–4) turns `SD d` into strong subtrees with a monochromatic level product;
* `bridge` turns those into B's conclusion; `d = 0` is direct (`statement_dim_zero`);
* `statement_of_succ` assembles this and applies `equiv`.
-/

namespace TuriMath.HalpernLauchli

/-- **Halpern–Läuchli theorem** (HLLP form), statement A. -/
theorem main : A.Statement :=
  Lemmas.statement_of_succ (fun _ h => Lemmas.sd_succ h)

end TuriMath.HalpernLauchli
