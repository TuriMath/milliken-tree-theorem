import Theorems.HalpernLauchli.Lemmas.Basic

/-!
# Halpern–Läuchli, Lemma 5(a): branch colouring (Unger Claim 6)

For a tree `T` with no maximal node and a colouring `g : (ℕ → ℕ) → ℕ` of its branches, there are
`t ∈ T`, a set `D` dense in the cone `T↾t` and a colour `j` such that every `s ∈ D` lies on a
branch of colour `j`. (Any countable number of colours is allowed.)
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

/-- The initial segment of length `n` of a branch. -/
def pre (b : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map b

/-- `b` is a branch of `T`: all its initial segments lie in `T`. -/
def IsBranch (T : Set (List ℕ)) (b : ℕ → ℕ) : Prop := ∀ n, pre b n ∈ T

theorem pre_prefix {b : ℕ → ℕ} {m n : ℕ} (h : m ≤ n) : pre b m <+: pre b n := by
  have : pre b m = (pre b n).take m := by
    simp [pre, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rw [this]; exact List.take_prefix _ _

theorem pre_length (b : ℕ → ℕ) (n : ℕ) : (pre b n).length = n := by simp [pre]

/-- `s` lies on the branch `b`. -/
def OnBranch (b : ℕ → ℕ) (s : List ℕ) : Prop := s <+: pre b s.length ∧ pre b s.length = s

theorem claim6 {T : Set (List ℕ)} (hT : IsFSTree T) (g : (ℕ → ℕ) → ℕ) :
    ∃ t ∈ T, ∃ D : Set (List ℕ), (∀ s ∈ D, s ∈ T ∧ t <+: s) ∧
      (∀ s, s ∈ T → t <+: s → ∃ s' ∈ D, s <+: s') ∧
      ∃ j : ℕ, ∀ s ∈ D, ∃ b, IsBranch T b ∧ pre b s.length = s ∧ g b = j := by
  by_contra hcon
  push Not at hcon
  -- for every t ∈ T and colour j there is t' above t, longer, with no j-branch through t'
  have step : ∀ (j : ℕ) (t : List ℕ), t ∈ T → ∃ t' ∈ T, t <+: t' ∧ t.length < t'.length ∧
      ∀ b, IsBranch T b → pre b t'.length = t' → g b ≠ j := by
    intro j t ht
    obtain ⟨a, ha⟩ := hT.no_max t ht
    have hu : t ++ [a] ∈ T := ha
    by_contra hne
    push Not at hne
    -- D = nodes above t on a j-branch is dense
    obtain ⟨s, hs, hD⟩ := hcon t ht {s | s ∈ T ∧ t <+: s ∧ ∃ b, IsBranch T b ∧ pre b s.length = s ∧ g b = j}
      (fun s hs => ⟨hs.1, hs.2.1⟩) (by
        intro s hsT hts
        by_cases hlen : t.length < s.length
        · obtain ⟨b, hb1, hb2, hb3⟩ := hne s hsT hts hlen
          exact ⟨s, ⟨hsT, hts, b, hb1, hb2, hb3⟩, List.prefix_refl _⟩
        · have hst : s = t := (hts.eq_of_length (by have := hts.length_le; omega)).symm
          subst hst
          obtain ⟨b, hb1, hb2, hb3⟩ := hne (s ++ [a]) hu (List.prefix_append _ _) (by simp)
          refine ⟨s ++ [a], ⟨hu, List.prefix_append _ _, b, hb1, hb2, hb3⟩, List.prefix_append _ _⟩)
      j
    obtain ⟨b, hb1, hb2, hb3⟩ := hs.2.2
    exact hD b hb1 hb2 hb3
  choose! nx hnxT hnxp hnxl hnxb using step
  let seq : ℕ → List ℕ := fun n => Nat.rec [] (fun k t => nx k t) n
  have seq_succ : ∀ n, seq (n + 1) = nx n (seq n) := fun n => rfl
  have seqT : ∀ n, seq n ∈ T := by
    intro n; induction n with
    | zero => exact hT.root
    | succ n ih => rw [seq_succ]; exact hnxT n _ ih
  have seqlen : ∀ n, n ≤ (seq n).length := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [seq_succ]; have := hnxl n _ (seqT n); omega
  have seqmono : ∀ m n, m ≤ n → seq m <+: seq n := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => rw [seq_succ]; exact ih.trans (hnxp n _ (seqT n))
  let b : ℕ → ℕ := fun k => (seq (k + 1)).getD k 0
  have hpre : ∀ n, pre b (seq n).length = seq n := by
    intro n
    refine List.ext_getElem (by simp [pre_length]) fun i h1 h2 => ?_
    have hi : i < (seq n).length := h2
    simp only [pre, List.getElem_map, List.getElem_range, b]
    have hq1 := seqmono n (max n (i + 1)) (le_max_left _ _)
    have hq2 := seqmono (i + 1) (max n (i + 1)) (le_max_right _ _)
    have hi1 : i < (seq (i + 1)).length := by have := seqlen (i + 1); omega
    rw [List.getD_eq_getElem _ _ hi1]
    have := (hq2.getElem hi1).trans (hq1.getElem hi).symm
    simpa using this
  have hbr : IsBranch T b := by
    intro n
    have := seqlen n
    exact hT.prefix_closed _ (seqT n) _ (by
      have := (pre_prefix (b := b) this)
      rw [hpre n] at this; exact this)
  exact hnxb (g b) (seq (g b)) (seqT _) b hbr (by rw [← seq_succ]; exact hpre (g b + 1)) rfl

end TuriMath.HalpernLauchli.Lemmas
