-- Every file under Theorems/ must be imported here, or `lake build` skips it (the gate checks this).
import Theorems.MillikenTree.A
import Theorems.MillikenTree.B
import Theorems.MillikenTree.Equiv
-- Theorems/HalpernLauchli/ (and data/tasks/HalpernLauchli.json) copied verbatim from
-- TuriMath/halpern-lauchli-theorem@e2caf641bcf674db6a8e661fae7faa3f26ec2a5e (verified, issue #1 there).
import Theorems.HalpernLauchli.A
import Theorems.HalpernLauchli.B
import Theorems.HalpernLauchli.Equiv
import Theorems.HalpernLauchli.Lemmas.Basic
import Theorems.HalpernLauchli.Lemmas.Level
import Theorems.HalpernLauchli.Lemmas.SDtoDS
import Theorems.HalpernLauchli.Lemmas.DStoSS
import Theorems.HalpernLauchli.Lemmas.BranchColour
import Theorems.HalpernLauchli.Lemmas.Strong
import Theorems.HalpernLauchli.Lemmas.Fusion
import Theorems.HalpernLauchli.Lemmas.SDSucc
import Theorems.HalpernLauchli.Lemmas.Assembly
import Theorems.HalpernLauchli.Proof
import Theorems.MillikenTree.Lemmas.Finite
import Theorems.MillikenTree.Lemmas.Bridge
import Theorems.MillikenTree.Lemmas.Transfer
import Theorems.MillikenTree.Lemmas.Homog
import Theorems.MillikenTree.Lemmas.Induction
import Theorems.MillikenTree.Proof
