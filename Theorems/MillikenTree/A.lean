import Mathlib

/-!
# Milliken's tree theorem — statement A (Noether)

Source: Wikipedia, "Milliken's tree theorem" (K. R. Milliken, *A Ramsey theorem for trees*,
J. Combin. Theory Ser. A 26 (1979)), quoted in TuriMath/milliken-tree-theorem#1.

Modelling choices:
* The tree `T` is a whole type `α` with a `PartialOrder`; subtrees are sets `S : Set α` carrying the
  induced order. Every notion (predecessors, levels, immediate successors, branches) is taken
  *relative to a set* `P`, so `S(k)` is the `k`-th level of `S` in its own induced order.
* `α : Type` (universe 0): a finitely splitting rooted tree of height ω is countable, so no generality
  is lost.
* "α-tree, each branch has cardinality α": a branch is a maximal chain of `P`; its size is
  `Set.encard` in `ℕ∞`, with `n` for an `n`-tree and `⊤` for an ω-tree. Inside `T` every chain is
  countable (it injects into ℕ by level), so `⊤` is exactly cardinality ω.
* Members of `𝕊ⁿ_T` and the subtree `R` are rooted (one node at their own level 0), as in Milliken.
* The colours are `C : Fin r → Set (Set α)` with `⋃ i, C i = 𝕊ⁿ_T`; `Fin r` is `1 ≤ i ≤ r`
  shifted to `0 ≤ i < r`. `r ≥ 1` is not assumed separately: `𝕊ⁿ_T` is non-empty, so `r = 0`
  contradicts the cover.
-/

namespace TuriMath.MillikenTree.A

variable {α : Type} [PartialOrder α]

/-- The predecessors of `p` in `P`: `{q ∈ P : q < p}`. -/
def pred (P : Set α) (p : α) : Set α := {q | q ∈ P ∧ q < p}

/-- `P` is a tree: the predecessors of each node are well ordered (a well-founded chain). -/
def IsTree (P : Set α) : Prop :=
  ∀ p ∈ P, IsChain (· ≤ ·) (pred P p) ∧ (pred P p).WellFoundedOn (· < ·)

/-- `P(k)`: the nodes of `P` with exactly `k` predecessors in `P`. -/
def level (P : Set α) (k : ℕ) : Set α := {p | p ∈ P ∧ (pred P p).encard = k}

/-- `IS(p, P)`: the immediate successors of `p` in `P`. -/
def IS (p : α) (P : Set α) : Set α := {q | q ∈ P ∧ p < q ∧ ∀ r ∈ P, p < r → ¬ r < q}

/-- `Succ(p, P) = {q ∈ P : q ≥ p}`. -/
def Succ (p : α) (P : Set α) : Set α := {q | q ∈ P ∧ p ≤ q}

/-- `c` is a branch of `P`: a maximal chain among the subsets of `P`. -/
def IsBranch (P c : Set α) : Prop :=
  c ⊆ P ∧ IsChain (· ≤ ·) c ∧ ∀ d, d ⊆ P → IsChain (· ≤ ·) d → c ⊆ d → d = c

/-- `P` is an `a`-tree: a tree each of whose branches has cardinality `a`
(`a = n` for an `n`-tree, `a = ⊤` for an ω-tree). -/
def IsATree (P : Set α) (a : ℕ∞) : Prop := IsTree P ∧ ∀ c, IsBranch P c → c.encard = a

/-- `P` is rooted: exactly one node at level 0. -/
def IsRooted (P : Set α) : Prop := (level P 0).encard = 1

/-- `S` is strongly embedded in the ω-tree `P`, with `S` an `a`-tree (`a ≤ ω`):
* `S ⊆ P` (the order on `S` is the induced one by construction);
* if `s ∈ S` is nonmaximal in `S` and `t ∈ IS(s, P)`, then `|Succ(t, P) ∩ IS(s, S)| = 1`;
* there is a strictly increasing `f` from `a` to `ω` with `S(k) ⊆ P(f k)` for all `k < a`. -/
def StronglyEmbedded (S P : Set α) (a : ℕ∞) : Prop :=
  S ⊆ P ∧ IsATree S a ∧
  (∀ s ∈ S, (∃ s' ∈ S, s < s') → ∀ t ∈ IS s P, (Succ t P ∩ IS s S).encard = 1) ∧
  ∃ f : ℕ → ℕ, StrictMonoOn f {k : ℕ | (k : ℕ∞) < a} ∧
    ∀ k : ℕ, (k : ℕ∞) < a → level S k ⊆ level P (f k)

/-- `𝕊ⁿ_P`: the rooted strongly embedded subtrees of `P` of height `n` (the `n`-trees). -/
def strongSubtrees (n : ℕ) (P : Set α) : Set (Set α) :=
  {S | StronglyEmbedded S P n ∧ IsRooted S}

/-- **Milliken's tree theorem.** Line by line against the source quote:
* "T a finitely splitting rooted tree of height ω": `α` with `≤` is a tree (`IsTree univ`), rooted
  (`IsRooted univ`), every node has finitely many immediate successors (`(IS p univ).Finite`), and
  height ω: every node has finitely many predecessors and every level `T(k)` is non-empty.
  T is also an ω-tree (every branch infinite), which the strong-embedding definition
  ("T is a β-tree, β ≤ ω", here β = ω) requires.
* "n a positive integer": `n : ℕ`, `0 < n`.
* "𝕊ⁿ_T the collection of all strongly embedded subtrees of T of height n": `strongSubtrees n univ`.
* "𝕊ⁿ_T = C₁ ∪ ... ∪ C_r": `C : Fin r → Set (Set α)` with `⋃ i, C i = strongSubtrees n univ`.
* "for some strongly embedded infinite subtree R of T": `R` strongly embedded in `T` as an ω-tree
  (`a = ⊤`), rooted.
* "𝕊ⁿ_R ⊂ C_i for some i ≤ r": `∃ i, strongSubtrees n R ⊆ C i`, with `𝕊ⁿ_R` taken inside `R`. -/
def Statement : Prop :=
  ∀ (α : Type) [PartialOrder α],
    IsTree (Set.univ : Set α) →
    IsRooted (Set.univ : Set α) →
    (∀ p : α, (IS p Set.univ).Finite) →
    (∀ p : α, (pred Set.univ p).Finite) →
    (∀ k : ℕ, (level (Set.univ : Set α) k).Nonempty) →
    IsATree (Set.univ : Set α) ⊤ →
    ∀ n : ℕ, 0 < n →
    ∀ (r : ℕ) (C : Fin r → Set (Set α)),
      (⋃ i, C i) = strongSubtrees n (Set.univ : Set α) →
      ∃ R : Set α, StronglyEmbedded R Set.univ ⊤ ∧ IsRooted R ∧
        ∃ i, strongSubtrees n R ⊆ C i

/-! ## Sanity section

All hypotheses hold at once for `T = ℕ` with its usual order (a single infinite branch),
`n = 1`, `r = 1`, `C 0 = 𝕊¹_T`. We also check the conclusion's shape is satisfiable
(`R = ℕ` is a rooted strongly embedded ω-subtree) and that `𝕊¹_ℕ` is non-empty (`{0}` is in it),
so the definitions are not vacuous. -/

section Sanity

lemma nat_pred (p : ℕ) : pred (Set.univ : Set ℕ) p = Set.Iio p := by
  ext q; simp [pred]

lemma nat_pred_encard (p : ℕ) : (pred (Set.univ : Set ℕ) p).encard = p := by
  rw [nat_pred, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

lemma nat_level (k : ℕ) : level (Set.univ : Set ℕ) k = {k} := by
  ext p; simp [level, nat_pred_encard]

lemma nat_IS (p : ℕ) : IS p (Set.univ : Set ℕ) = {p + 1} := by
  ext q
  simp only [IS, Set.mem_univ, true_and, forall_const, Set.mem_singleton_iff]
  show (p < q ∧ ∀ r, p < r → ¬ r < q) ↔ q = p + 1
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact h2 (p + 1) (Nat.lt_succ_self p) (by omega)
  · rintro rfl; exact ⟨Nat.lt_succ_self p, fun r h1 h2 => by omega⟩

lemma nat_branch (c : Set ℕ) (hc : IsBranch Set.univ c) : c = Set.univ :=
  (hc.2.2 Set.univ (Set.subset_univ _) (isChain_of_trichotomous _) (Set.subset_univ _)).symm

lemma nat_isTree : IsTree (Set.univ : Set ℕ) := fun _ _ =>
  ⟨isChain_of_trichotomous _, wellFounded_lt.wellFoundedOn⟩

lemma nat_omegaTree : IsATree (Set.univ : Set ℕ) ⊤ :=
  ⟨nat_isTree, fun c hc => by rw [nat_branch c hc, Set.encard_eq_top_iff]; exact Set.infinite_univ⟩

lemma nat_rooted : IsRooted (Set.univ : Set ℕ) := by
  simp [IsRooted, nat_level]

/-- All hypotheses of `Statement` hold together. -/
example :
    IsTree (Set.univ : Set ℕ) ∧
    IsRooted (Set.univ : Set ℕ) ∧
    (∀ p : ℕ, (IS p Set.univ).Finite) ∧
    (∀ p : ℕ, (pred Set.univ p).Finite) ∧
    (∀ k : ℕ, (level (Set.univ : Set ℕ) k).Nonempty) ∧
    IsATree (Set.univ : Set ℕ) ⊤ ∧
    0 < 1 ∧
    (⋃ _ : Fin 1, strongSubtrees 1 (Set.univ : Set ℕ)) = strongSubtrees 1 (Set.univ : Set ℕ) := by
  refine ⟨nat_isTree, nat_rooted, fun p => ?_, fun p => ?_, fun k => ?_, nat_omegaTree,
    Nat.one_pos, ?_⟩
  · rw [nat_IS]; exact Set.finite_singleton _
  · rw [nat_pred]; exact Set.finite_Iio p
  · rw [nat_level]; exact Set.singleton_nonempty k
  · exact Set.iUnion_const _

/-- The conclusion's subtree can exist: `ℕ` is a rooted strongly embedded ω-subtree of itself. -/
example : StronglyEmbedded (Set.univ : Set ℕ) Set.univ ⊤ ∧ IsRooted (Set.univ : Set ℕ) := by
  refine ⟨⟨subset_rfl, nat_omegaTree, fun s _ _ t ht => ?_,
    ⟨id, strictMono_id.strictMonoOn _, fun k _ => subset_rfl⟩⟩, nat_rooted⟩
  rw [nat_IS, Set.mem_singleton_iff] at ht
  subst ht
  have : Succ (s + 1) (Set.univ : Set ℕ) ∩ IS s Set.univ = {s + 1} := by
    rw [nat_IS]; ext q; simp [Succ]
  rw [this, Set.encard_singleton]

lemma zero_pred : pred ({0} : Set ℕ) 0 = ∅ := by
  ext q; simp [pred]

lemma zero_level : level ({0} : Set ℕ) 0 = {0} := by
  ext p; simp only [level, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, by rw [zero_pred, Set.encard_empty]; rfl⟩

/-- `𝕊¹_ℕ` is non-empty: `{0}` is a rooted strongly embedded 1-subtree. -/
example : ({0} : Set ℕ) ∈ strongSubtrees 1 (Set.univ : Set ℕ) := by
  refine ⟨⟨Set.subset_univ _, ⟨fun p hp => ?_, fun c hc => ?_⟩, fun s hs ⟨s', hs', hlt⟩ => ?_,
    ⟨id, strictMono_id.strictMonoOn _, fun k hk => ?_⟩⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at hp; subst hp; rw [zero_pred]
    exact ⟨IsChain.empty, Set.wellFoundedOn_empty _⟩
  · have hc' : ({0} : Set ℕ) = c := hc.2.2 {0} subset_rfl IsChain.singleton hc.1
    rw [← hc', Set.encard_singleton]; rfl
  · rw [Set.mem_singleton_iff] at hs hs'; subst hs; subst hs'; exact absurd hlt (lt_irrefl _)
  · have hk0 : k = 0 := by exact_mod_cast Order.lt_one_iff.mp hk
    subst hk0; rw [zero_level, nat_level]; rfl
  · rw [IsRooted, zero_level, Set.encard_singleton]

end Sanity

end TuriMath.MillikenTree.A
