import Mathlib

/-!
# Halpern–Läuchli theorem (HLLP form), statement B (Gauss)

Source (Wikipedia, "Halpern–Läuchli theorem", after Milliken 1979):
> Let d, r < ω, ⟨Tᵢ : i ∈ d⟩ be a sequence of finitely splitting trees of height ω. Let
> ⋃_{n ∈ ω} (∏_{i<d} Tᵢ(n)) = C₁ ∪ ⋯ ∪ C_r,
> then there exists a sequence of subtrees ⟨Sᵢ : i ∈ d⟩ strongly embedded in ⟨Tᵢ : i ∈ d⟩ such that
> ⋃_{n ∈ ω} (∏_{i<d} Sᵢ(n)) ⊂ C_k for some k ≤ r.

Strong embedding (Wikipedia, "Milliken's tree theorem"): S ⊂ T with the induced order; if
s ∈ S is nonmaximal in S and t ∈ IS(s,T) then |Succ(t,T) ∩ IS(s,S)| = 1; and there is a
strictly increasing f with S(n) ⊂ T(f(n)).

## Elementary phrasing

* A tree is a set `T : Set (List ℕ)` of finite sequences, ordered by "is an initial segment of"
  (`p <+: q`). `T` contains the empty sequence (the root) and every initial segment of each of its
  members. The predecessors of `x ∈ T` are then exactly its proper initial segments, so the
  `n`-th level `T(n)` is `{x ∈ T | x.length = n}`. Every rooted, finitely splitting tree of
  height ω (countable, since each level is finite) is isomorphic to such a set: label the
  children of each node by distinct naturals. The theorem does not change under isomorphism, so
  this is no loss.
* The pieces `C₁, …, C_r` that cover the level product become a colouring
  `c : (Fin d → List ℕ) → Fin r`. A cover gives a colouring by choosing a piece for each tuple,
  and a colouring gives the cover `C_k = c⁻¹(k) ∩ level product`. Colours of tuples that are not
  in the level product are never used.
* A subtree `S ⊆ T` carries the induced order. Its own `n`-th level `S(n)` is the set of `s ∈ S`
  with exactly `n` proper initial segments in `S` (`SLevel`), which is *not* the length.

## Line-by-line mapping

* "d, r < ω"                                ↦ `∀ d r : ℕ`.
* "⟨Tᵢ : i ∈ d⟩"                            ↦ `T : Fin d → Set (List ℕ)`.
* "finitely splitting trees of height ω"    ↦ `∀ i, IsFSTree (T i)`: rooted at `[]`, closed under
                                               initial segments, every node has a child
                                               (`x ++ [a]`), and only finitely many children.
* "Tᵢ(n)"                                   ↦ `TLevel (T i) n = {x ∈ T i | x.length = n}`.
* "⋃ₙ ∏ᵢ Tᵢ(n) = C₁ ∪ ⋯ ∪ C_r"              ↦ `∀ c : (Fin d → List ℕ) → Fin r` (colour `k+1` of
                                               the source is `k : Fin r`).
* "there exists ⟨Sᵢ : i ∈ d⟩"               ↦ `∃ S : Fin d → Set (List ℕ)`.
* "subtrees" (each an ω-tree, every branch
   of cardinality ω)                        ↦ `IsOmegaTree (S i)`: nonempty, no maximal element.
                                               `S i` need not be rooted (the quote does not ask
                                               it); its cone above any one root is again a
                                               strongly embedded ω-tree, so nothing changes.
* "strongly embedded in ⟨Tᵢ⟩"               ↦ `StronglyEmbedded (S i) (T i) f` for each `i`:
  - "S ⊂ T, order induced"                  ↦ `S ⊆ T` (the order on both is `<+:`).
  - "s nonmaximal in S, t ∈ IS(s,T) ⇒
     |Succ(t,T) ∩ IS(s,S)| = 1"             ↦ `∃! q, q ∈ T ∧ t <+: q ∧ IsImmSucc S s q`.
  - "strictly increasing f, S(n) ⊂ T(f(n))" ↦ `StrictMono f ∧ ∀ n, SLevel S n ⊆ TLevel T (f n)`.
  One `f` serves every `i`. This is forced by the source: each tuple of `∏ᵢ Sᵢ(n)` must lie in
  `C_k ⊆ ⋃ₘ ∏ᵢ Tᵢ(m)`, i.e. on one common level of the `Tᵢ` (see the issue's notes).
* "⋃ₙ ∏ᵢ Sᵢ(n) ⊂ C_k for some k ≤ r"        ↦ `∃ k : Fin r, ∀ n x, (∀ i, x i ∈ SLevel (S i) n) → c x = k`.

Edge cases (decided, not excluded):
* `d = 0`: the only tuple is the empty one; any colour of it wins (take `S` empty-indexed).
* `r = 0`: there is no colouring into `Fin 0` (the domain is nonempty), and likewise no cover of
  the nonempty level product by zero pieces; the statement holds vacuously, as in the source.
-/

namespace TuriMath.HalpernLauchli.B

/-- `p` is a proper initial segment of `q` (strictly below `q` in the tree order). -/
def StrictPrefix (p q : List ℕ) : Prop := p <+: q ∧ p ≠ q

/-- `T` is a rooted, finitely splitting tree of height ω, as a set of finite sequences
ordered by initial segment. -/
structure IsFSTree (T : Set (List ℕ)) : Prop where
  root : [] ∈ T
  prefix_closed : ∀ x ∈ T, ∀ y, y <+: x → y ∈ T
  no_max : ∀ x ∈ T, ∃ a : ℕ, x ++ [a] ∈ T
  fin_split : ∀ x ∈ T, {a : ℕ | x ++ [a] ∈ T}.Finite

/-- The `n`-th level of a tree `T` as in `IsFSTree`: nodes with exactly `n` predecessors,
which are the sequences of length `n`. -/
def TLevel (T : Set (List ℕ)) (n : ℕ) : Set (List ℕ) := {x | x ∈ T ∧ x.length = n}

/-- The `n`-th level of an arbitrary subset `S` in its own (induced) order: the nodes of `S`
with exactly `n` predecessors in `S`. -/
def SLevel (S : Set (List ℕ)) (n : ℕ) : Set (List ℕ) :=
  {s | s ∈ S ∧ {p | p ∈ S ∧ StrictPrefix p s}.ncard = n}

/-- `q` is an immediate successor of `p` in `P`: `q ∈ P`, `p < q`, nothing of `P` in between. -/
def IsImmSucc (P : Set (List ℕ)) (p q : List ℕ) : Prop :=
  q ∈ P ∧ StrictPrefix p q ∧ ¬ ∃ r ∈ P, StrictPrefix p r ∧ StrictPrefix r q

/-- `S` is an ω-tree in its induced order: nonempty with no maximal node (equivalently, every
branch is a maximal chain of cardinality ω). -/
def IsOmegaTree (S : Set (List ℕ)) : Prop :=
  S.Nonempty ∧ ∀ s ∈ S, ∃ q ∈ S, StrictPrefix s q

/-- `S` is strongly embedded in `T`, with level function `f`. -/
def StronglyEmbedded (S T : Set (List ℕ)) (f : ℕ → ℕ) : Prop :=
  S ⊆ T ∧
  (∀ s ∈ S, (∃ q ∈ S, StrictPrefix s q) →
    ∀ t, IsImmSucc T s t → ∃! q, q ∈ T ∧ t <+: q ∧ IsImmSucc S s q) ∧
  StrictMono f ∧
  ∀ n, SLevel S n ⊆ TLevel T (f n)

/-- The Halpern–Läuchli theorem (HLLP form). -/
def Statement : Prop :=
  ∀ (d r : ℕ) (T : Fin d → Set (List ℕ)), (∀ i, IsFSTree (T i)) →
    ∀ c : (Fin d → List ℕ) → Fin r,
      ∃ (S : Fin d → Set (List ℕ)) (f : ℕ → ℕ),
        (∀ i, IsOmegaTree (S i) ∧ StronglyEmbedded (S i) (T i) f) ∧
        ∃ k : Fin r, ∀ n : ℕ, ∀ x : Fin d → List ℕ, (∀ i, x i ∈ SLevel (S i) n) → c x = k

/-! ## Sanity section -/

/-- The full binary tree: all finite 0/1 sequences. -/
def bin : Set (List ℕ) := {x | ∀ a ∈ x, a < 2}

/-- The hypotheses can hold: the binary tree is a rooted, finitely splitting tree of height ω. -/
theorem bin_isFSTree : IsFSTree bin where
  root := by simp [bin]
  prefix_closed := fun x hx y hy a ha => hx a (hy.subset ha)
  no_max := fun x hx => ⟨0, by
    simp only [bin, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx ⊢
    rintro a (ha | rfl)
    · exact hx a ha
    · norm_num⟩
  fin_split := fun x _ => (Set.finite_lt_nat 2).subset (by
    intro a ha
    simp only [bin, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at ha
    exact ha a (Or.inr rfl))

/-- All hypotheses at once: d = 2, r = 3, both trees binary, a colouring by the sum of lengths
mod 3. -/
example : ∃ (T : Fin 2 → Set (List ℕ)) (_ : ∀ i, IsFSTree (T i)) (c : (Fin 2 → List ℕ) → Fin 3),
    c ![[0], [1]] = 2 :=
  ⟨fun _ => bin, fun _ => bin_isFSTree, fun x => ⟨((x 0).length + (x 1).length) % 3,
    Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- Concrete: level 1 of the binary tree is `{[0], [1]}`. -/
example : TLevel bin 1 = {[0], [1]} := by
  ext x
  simp only [TLevel, bin, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hl⟩
    match x, hl with
    | [a], _ =>
      have : a < 2 := hx a (by simp)
      interval_cases a <;> simp
  · rintro (rfl | rfl) <;> simp

/-- Strict prefixes of `s` are the `take j` for `j < s.length`, so there are `s.length` of them. -/
theorem ncard_strictPrefix (s : List ℕ) :
    {p | StrictPrefix p s}.ncard = s.length := by
  have : {p | StrictPrefix p s} = (fun j => s.take j) '' Set.Iio s.length := by
    ext p
    simp only [StrictPrefix, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hp, hne⟩
      refine ⟨p.length, ?_, (List.prefix_iff_eq_take.1 hp).symm⟩
      rcases (hp.length_le).lt_or_eq with h | h
      · exact h
      · exact absurd (hp.eq_of_length h) hne
    · rintro ⟨j, hj, rfl⟩
      refine ⟨List.take_prefix _ _, fun h => ?_⟩
      have := congrArg List.length h
      simp at this
      omega
  rw [this, Set.InjOn.ncard_image, Set.ncard_Iio_nat]
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  have := congrArg List.length hij
  simp only [List.length_take] at this
  omega

/-- In a tree as in `IsFSTree`, the predecessors of `s ∈ T` are all its proper initial
segments, so the induced-order level of `s` is its length. -/
theorem sLevel_eq_tLevel {T : Set (List ℕ)} (hT : IsFSTree T) (n : ℕ) :
    SLevel T n = TLevel T n := by
  ext s
  simp only [SLevel, TLevel, Set.mem_ofPred_eq]
  refine and_congr_right fun hs => ?_
  have : {p | p ∈ T ∧ StrictPrefix p s} = {p | StrictPrefix p s} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hT.prefix_closed s hs p h.1, h⟩⟩
  rw [this, ncard_strictPrefix]

/-- The conclusion is not vacuous in shape: every tree is an ω-tree strongly embedded in itself,
with `f = id`. -/
theorem self_stronglyEmbedded {T : Set (List ℕ)} (hT : IsFSTree T) :
    IsOmegaTree T ∧ StronglyEmbedded T T id := by
  refine ⟨⟨⟨[], hT.root⟩, fun s hs => ?_⟩, subset_rfl, ?_, strictMono_id, fun n => ?_⟩
  · obtain ⟨a, ha⟩ := hT.no_max s hs
    refine ⟨s ++ [a], ha, List.prefix_append _ _, fun h => ?_⟩
    have := congrArg List.length h
    simp at this
  · intro s _ _ t ht
    refine ⟨t, ⟨ht.1, List.prefix_refl t, ht⟩, ?_⟩
    rintro q ⟨_, htq, hq⟩
    by_contra hne
    exact hq.2.2 ⟨t, ht.1, ht.2.1, htq, Ne.symm hne⟩
  · rw [sLevel_eq_tLevel hT]
    exact subset_rfl

/-- Concrete: the even-length nodes of the binary tree do *not* form a strongly embedded
subtree. Above `t = [0]` (an immediate successor of the root in `bin`) there are two immediate
successors of the root in `S`, namely `[0, 0]` and `[0, 1]`, not one. So condition 2 has teeth. -/
example : ¬ StronglyEmbedded {x | x ∈ bin ∧ Even x.length} bin (fun n => 2 * n) := by
  rintro ⟨-, h2, -, -⟩
  have hS : ∀ x : List ℕ, x ∈ {x | x ∈ bin ∧ Even x.length} ↔ (∀ a ∈ x, a < 2) ∧ Even x.length :=
    fun x => Iff.rfl
  have hsp : ∀ p q : List ℕ, StrictPrefix p q ↔ p <+: q ∧ p.length < q.length := by
    intro p q
    refine ⟨fun h => ⟨h.1, h.1.length_le.lt_of_ne fun e => h.2 (h.1.eq_of_length e)⟩,
      fun h => ⟨h.1, fun e => by rw [e] at h; exact lt_irrefl _ h.2⟩⟩
  have imm : ∀ b, b < 2 → IsImmSucc {x | x ∈ bin ∧ Even x.length} [] [0, b] := by
    intro b hb
    refine ⟨(hS _).2 ⟨by simp; omega, ⟨1, rfl⟩⟩, (hsp _ _).2 ⟨List.nil_prefix, by simp⟩, ?_⟩
    rintro ⟨r, hr, h1, h2⟩
    rw [hsp] at h1 h2
    have hr' := ((hS r).1 hr).2
    simp only [List.length_nil, List.length_cons] at h1 h2
    have : r.length = 1 := by omega
    rw [this] at hr'
    exact absurd hr' (by decide)
  obtain ⟨q, -, huniq⟩ := h2 [] ((hS _).2 ⟨by simp, by decide⟩) ⟨[0, 0], (imm 0 (by norm_num)).1,
      (imm 0 (by norm_num)).2.1⟩ [0]
    ⟨by simp [bin], (hsp _ _).2 ⟨List.nil_prefix, by simp⟩, by
      rintro ⟨r, -, h1, h2⟩
      rw [hsp] at h1 h2
      simp only [List.length_nil, List.length_cons] at h1 h2
      omega⟩
  have e0 := huniq [0, 0] ⟨by simp [bin], by simp, imm 0 (by norm_num)⟩
  have e1 := huniq [0, 1] ⟨by simp [bin], by simp, imm 1 (by norm_num)⟩
  rw [← e1] at e0
  simp at e0

/-- Concrete: with one colour (r = 1) the conclusion is met by `Sᵢ = Tᵢ`, `f = id`, `k = 0`,
for any d and any trees. So the conclusion can be satisfied; it is not contradictory. -/
example (d : ℕ) (T : Fin d → Set (List ℕ)) (hT : ∀ i, IsFSTree (T i))
    (c : (Fin d → List ℕ) → Fin 1) :
    ∃ (S : Fin d → Set (List ℕ)) (f : ℕ → ℕ),
      (∀ i, IsOmegaTree (S i) ∧ StronglyEmbedded (S i) (T i) f) ∧
      ∃ k : Fin 1, ∀ n : ℕ, ∀ x : Fin d → List ℕ, (∀ i, x i ∈ SLevel (S i) n) → c x = k :=
  ⟨T, id, fun i => self_stronglyEmbedded (hT i), 0, fun _ _ _ => Subsingleton.elim _ _⟩

end TuriMath.HalpernLauchli.B
