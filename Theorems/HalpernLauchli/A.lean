import Mathlib

/-!
# Halpern–Läuchli theorem: statement A (Noether)

Trees are subsets `P` of a partially ordered type, carrying the induced order (Wikipedia,
"Tree (set theory)"). All tree notions below are taken relative to `P`, so a subtree `S ⊆ T`
gets its own levels, successors and immediate successors computed in `S`.
-/

namespace TuriMath.HalpernLauchli.A

variable {α : Type} [PartialOrder α]

/-- The predecessors of `t` inside `P`: `{s ∈ P : s < t}`. -/
def pred (P : Set α) (t : α) : Set α := {s ∈ P | s < t}

/-- `P` (with the induced order) is a tree: the predecessors of each node are well ordered
(a chain on which `<` is well founded). -/
def IsTree (P : Set α) : Prop :=
  ∀ t ∈ P, IsChain (· ≤ ·) (pred P t) ∧ (pred P t).WellFoundedOn (· < ·)

/-- The `n`-th level `P(n)`: the nodes of `P` with exactly `n` predecessors in `P`. -/
def level (P : Set α) (n : ℕ) : Set α := {t ∈ P | (pred P t).encard = n}

/-- `Succ(p, P) = {q ∈ P : q ≥ p}`. -/
def Succ (P : Set α) (p : α) : Set α := {q ∈ P | p ≤ q}

/-- `IS(p, P)`: the immediate successors of `p` in `P`, i.e. `q ∈ P` with `p < q` and no node
of `P` strictly between them. -/
def IS (P : Set α) (p : α) : Set α := {q ∈ P | p < q ∧ ¬ ∃ u ∈ P, p < u ∧ u < q}

/-- `P` is an ω-tree of height ω: a non-empty tree in which every node has finitely many
predecessors (so `P` is the union of its levels `P(n)`, `n < ω`) and no node is maximal.
Equivalently every branch (maximal chain) has order type ω, hence cardinality ω. -/
def IsOmegaTree (P : Set α) : Prop :=
  IsTree P ∧ P.Nonempty ∧ (∀ t ∈ P, (pred P t).Finite) ∧ (∀ t ∈ P, ∃ u ∈ P, t < u)

/-- `P` is rooted: its level `0` is a single node. -/
def IsRooted (P : Set α) : Prop := ∃ root, level P 0 = {root}

/-- `P` is finitely splitting: every node has finitely many immediate successors. -/
def FinitelySplitting (P : Set α) : Prop := ∀ p ∈ P, (IS P p).Finite

/-- `S` is strongly embedded in `T` (Wikipedia, "Milliken's tree theorem", with α = β = ω):
* `S ⊆ T` (the order on `S` is the induced one by construction);
* if `s ∈ S` is nonmaximal in `S` and `t ∈ IS(s, T)`, then `|Succ(t, T) ∩ IS(s, S)| = 1`;
* there is a strictly increasing `f : ω → ω` with `S(n) ⊆ T(f n)` for all `n`. -/
def StronglyEmbedded (S T : Set α) : Prop :=
  S ⊆ T ∧
  (∀ s ∈ S, (∃ s' ∈ S, s < s') → ∀ t ∈ IS T s, (Succ T t ∩ IS S s).encard = 1) ∧
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, level S n ⊆ level T (f n)

/-- The level product `⋃_{n ∈ ω} ∏_{i<d} P_i(n)`, as a set of tuples. -/
def levelProduct {d : ℕ} {β : Fin d → Type} [∀ i, PartialOrder (β i)]
    (P : (i : Fin d) → Set (β i)) : Set ((i : Fin d) → β i) :=
  ⋃ n : ℕ, Set.univ.pi (fun i => level (P i) n)

/-- **Halpern–Läuchli theorem** (HLLP form).

Source line → Lean:
* "Let d, r < ω" → `d r : ℕ`; "i ∈ d" is `i : Fin d`. The case `d = 0` is included.
* "⟨T_i : i ∈ d⟩ a sequence of trees" → `T i : Set (α i)`, a subset of a partial order `α i`
  with the induced order, satisfying `IsTree` (inside `IsOmegaTree`). Each tree has its own
  ambient type. `α i : Type` loses nothing: such trees are countable.
* "finitely splitting" → `FinitelySplitting (T i)`.
* "of height ω" → `IsOmegaTree (T i)`: every node at a finite level, no maximal node, non-empty.
  Rootedness of the `T_i` (Milliken's setting, per the issue notes) → `IsRooted (T i)`.
* "⋃_{n∈ω} ∏_{i<d} T_i(n) = C_1 ∪ ⋯ ∪ C_r" → `levelProduct T = ⋃ j, C j` with
  `C : Fin r → Set (∀ i, α i)`; `C j` here is `C_{j+1}` in the source. Set equality, as quoted;
  the pieces need not be disjoint.
* "a sequence of subtrees ⟨S_i⟩ strongly embedded in ⟨T_i⟩" → `S i : Set (α i)` with
  `IsOmegaTree (S i)` (an ω-tree, as in the strong-embedding definition with α = ω) and
  `StronglyEmbedded (S i) (T i)`. Each `S i` gets its own `f`; that the tuple lies on a common
  level of the `T_i` is forced by the conclusion, since each `C k` sits inside `levelProduct T`.
* "⋃_{n∈ω} ∏_{i<d} S_i(n) ⊂ C_k for some k ≤ r" → `∃ k : Fin r, levelProduct S ⊆ C k`
  (`⊂` read as `⊆`; `k : Fin r` is `1 ≤ k + 1 ≤ r`). `S_i(n)` is the level in `S_i`'s own order. -/
def Statement : Prop :=
  ∀ (d r : ℕ) (α : Fin d → Type) [∀ i, PartialOrder (α i)] (T : (i : Fin d) → Set (α i)),
    (∀ i, IsOmegaTree (T i) ∧ IsRooted (T i) ∧ FinitelySplitting (T i)) →
    ∀ C : Fin r → Set ((i : Fin d) → α i),
    levelProduct T = ⋃ j, C j →
    ∃ S : (i : Fin d) → Set (α i),
      (∀ i, IsOmegaTree (S i) ∧ StronglyEmbedded (S i) (T i)) ∧
      ∃ k : Fin r, levelProduct S ⊆ C k

/-! ## Sanity section

The hypotheses can all hold at once: `d = r = 1`, the single tree is `ℕ` itself (a chain,
level `n` is `{n}`), and the single colour `C 0` is the whole level product. -/

section Sanity

lemma nat_pred (t : ℕ) : pred (Set.univ : Set ℕ) t = Set.Iio t := by
  ext s; simp [pred]

example :
    ∃ (d r : ℕ) (α : Fin d → Type) (_ : ∀ i, PartialOrder (α i)) (T : (i : Fin d) → Set (α i)),
      (∀ i, IsOmegaTree (T i) ∧ IsRooted (T i) ∧ FinitelySplitting (T i)) ∧
      ∃ C : Fin r → Set ((i : Fin d) → α i), levelProduct T = ⋃ j, C j := by
  refine ⟨1, 1, fun _ => ℕ, fun _ => inferInstance, fun _ => Set.univ, fun _ => ?_,
    fun _ => levelProduct (β := fun _ : Fin 1 => ℕ) (fun _ => Set.univ), ?_⟩
  · refine ⟨⟨fun t _ => ⟨?_, ?_⟩, ⟨0, trivial⟩, fun t _ => ?_, fun t _ => ⟨t + 1, trivial, Nat.lt_succ_self t⟩⟩,
      ⟨0, ?_⟩, fun p _ => ?_⟩
    · intro x _ y _ _; exact le_total x y
    · exact wellFounded_lt.wellFoundedOn
    · rw [nat_pred]; exact Set.finite_Iio t
    · ext t
      simp only [level, nat_pred, Set.mem_ofPred_eq, Set.mem_univ, true_and,
        Set.mem_singleton_iff, Nat.cast_zero, Set.encard_eq_zero]
      constructor
      · intro h; by_contra h0
        have : 0 ∈ Set.Iio t := by simp; omega
        rw [h] at this; exact this
      · rintro rfl; simp
    · apply (Set.finite_Iic (p + 1)).subset
      rintro q ⟨_, hpq, hno⟩
      simp only [Set.mem_Iic]
      by_contra h
      exact hno ⟨p + 1, trivial, Nat.lt_succ_self p, Nat.lt_of_not_le h⟩
  · exact (Set.iUnion_const _).symm

end Sanity

end TuriMath.HalpernLauchli.A
