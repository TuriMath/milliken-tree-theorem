import Theorems.HalpernLauchli.Equiv
import Theorems.HalpernLauchli.Lemmas.DStoSS

/-!
# Halpern–Läuchli: assembly, conditional on Lemma 5

`statement_of_succ`: from `SD d → SD (d+1)` (Lemma 5d, #14, still to be proved), `sd_one` (#4)
and `ss_of_sd` (#5, #6), `A.Statement` follows: `SS d` for every `d ≥ 1` by induction, `d = 0` directly, then the bridge
(#3) gives `B.Statement`, and `equiv` transports it to `A.Statement`.
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

/-- B's conclusion in dimension `0`: the empty family, any colour of the empty tuple. -/
theorem statement_dim_zero (r : ℕ) (T : Fin 0 → Set (List ℕ))
    (c : (Fin 0 → List ℕ) → Fin r) :
    ∃ (S : Fin 0 → Set (List ℕ)) (f : ℕ → ℕ),
      (∀ i, IsOmegaTree (S i) ∧ StronglyEmbedded (S i) (T i) f) ∧
      ∃ k : Fin r, ∀ n : ℕ, ∀ x : Fin 0 → List ℕ, (∀ i, x i ∈ SLevel (S i) n) → c x = k :=
  ⟨T, id, fun i => i.elim0, c Fin.elim0, fun _ x _ => by
    rw [show x = Fin.elim0 from funext fun i => i.elim0]⟩

theorem ss_all (hsucc : ∀ d, SD d → SD (d + 1)) : ∀ d, 1 ≤ d → SS d := by
  have hsd : ∀ d, 1 ≤ d → SD d := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exact sd_one
      · exact hsucc d (ih hpos)
  exact fun d hd => ss_of_sd (hsd d hd)

theorem bStatement_of_succ (hsucc : ∀ d, SD d → SD (d + 1)) : B.Statement := by
  intro d r T hT c
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact statement_dim_zero r T c
  obtain ⟨S, A, hA, hS, hmono⟩ := ss_all hsucc d hd r T hT c
  obtain ⟨f, hf, k, hk⟩ := bridge hT hA hS c hmono
  exact ⟨S, f, hf, k, hk⟩

/-- **Assembly.** Halpern–Läuchli (statement A) from `SD d → SD (d+1)` (Lemma 5d, #14). -/
theorem statement_of_succ (hsucc : ∀ d, SD d → SD (d + 1)) : A.Statement :=
  TuriMath.HalpernLauchli.equiv.2 (bStatement_of_succ hsucc)

end TuriMath.HalpernLauchli.Lemmas
