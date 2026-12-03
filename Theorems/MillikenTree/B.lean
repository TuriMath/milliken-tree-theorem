import Mathlib

/-!
# Milliken's tree theorem, statement B (Gauss)

Source (Wikipedia, "Milliken's tree theorem"; K. R. Milliken, J. Combin. Theory Ser. A 26 (1979)):

> Let T be a finitely splitting rooted tree of height ω, n a positive integer, and 𝕊ⁿ_T the
> collection of all strongly embedded subtrees of T of height n. [...] if 𝕊ⁿ_T = C₁ ∪ ... ∪ C_r
> then for some strongly embedded infinite subtree R of T, 𝕊ⁿ_R ⊂ C_i for some i ≤ r.

Phrasing chosen here: the tree T is a whole type with a partial order; subtrees are `Set T` with
the induced order; levels are counted by hand as "number of predecessors inside the subtree"
(`Set.ncard`); "each branch has n elements" is spelled out as "every node sits at level < n, and
every node below level n - 1 has something above it".

## Line-by-line mapping

* "T ... tree" — `IsTreeOmega` parts 1, 2: below every node there are finitely many nodes and
  they form a chain (a finite chain is well ordered, and finitely many predecessors is what
  "height ω" forces: no node sits at an infinite level).
* "rooted" — `IsTreeOmega` part 3: exactly one node has nothing below it.
* "of height ω" — `IsTreeOmega` part 4: no maximal node (with the root, every level is non-empty).
* "finitely splitting" — `IsTreeOmega` part 5: every node has finitely many immediate successors.
* "T(n), the n-th level", "S(n) in its own order" — `lvl S s`, the number of `x ∈ S` with `x < s`.
* "IS(p, P), immediate successors" — `IsImmSucc P p q`.
* "Succ(t, T) = {q ≥ t}" — the clause `t ≤ u` in `StrongEmb`.
* "S ⊂ T, order induced" — `S ⊆ P` (a `Set` carries the induced order automatically).
* "s nonmaximal in S, t ∈ IS(s,T) ⇒ |Succ(t,T) ∩ IS(s,S)| = 1" — `StrongEmb` part 2, with `∃!`.
* "strictly increasing f from α to β with S(n) ⊂ T(f(n))" — `StrongEmb` part 3,
  `f : ℕ → ℕ` strictly monotone with `lvl P s = f (lvl S s)` for `s ∈ S` (a strictly monotone
  map on `{0, …, n-1}` extends to one on `ℕ`, so nothing is lost).
* "subtree of height n" (an n-tree: every branch has exactly n elements) — `HeightN S n`.
* "infinite subtree" (an ω-tree: every branch is infinite) — `HeightOmega R`.
* members of 𝕊ⁿ_T and R are rooted (Milliken 1979, issue notes) — `Rooted`.
* "𝕊ⁿ_T" — `Sub P n` with `P = Set.univ`; "𝕊ⁿ_R" — `Sub R n` (strong embedding *into R*).
* "𝕊ⁿ_T = C₁ ∪ ... ∪ C_r" — `C : Fin r → Set (Set T)` covering `Sub univ n` (the `C i` may
  overlap; only the covering inclusion matters for the conclusion). `r = 0` is harmless: then
  the cover hypothesis is false because `Sub univ n` is non-empty.
* "for some strongly embedded infinite subtree R of T" — `∃ R, StrongEmb R univ ∧ HeightOmega R ∧ Rooted R`.
* "𝕊ⁿ_R ⊂ C_i for some i ≤ r" — `∃ i : Fin r, Sub R n ⊆ C i` (`Fin r` is `1 ≤ i ≤ r` shifted by one).
-/

namespace TuriMath.MillikenTree.B

variable {T : Type} [PartialOrder T]

/-- Level of `t` inside the subtree `P`: how many elements of `P` lie strictly below `t`. -/
noncomputable def lvl (P : Set T) (t : T) : ℕ := {x | x ∈ P ∧ x < t}.ncard

/-- `u` is an immediate successor of `s` inside `P`. -/
def IsImmSucc (P : Set T) (s u : T) : Prop :=
  u ∈ P ∧ s < u ∧ ∀ x ∈ P, s < x → ¬ x < u

/-- `S` has exactly one node at its own level `0`. -/
def Rooted (S : Set T) : Prop := ∃! s, s ∈ S ∧ lvl S s = 0

/-- `S` is an `n`-tree: every branch has exactly `n` elements. -/
def HeightN (S : Set T) (n : ℕ) : Prop :=
  (∀ s ∈ S, lvl S s < n) ∧ (∀ s ∈ S, lvl S s + 1 < n → ∃ u ∈ S, s < u)

/-- `S` is an `ω`-tree: non-empty and no node of `S` is maximal in `S`. -/
def HeightOmega (S : Set T) : Prop := S.Nonempty ∧ ∀ s ∈ S, ∃ u ∈ S, s < u

/-- `S` is strongly embedded in `P` (the ambient `P` is an `ω`-tree in every use below). -/
def StrongEmb (S P : Set T) : Prop :=
  S ⊆ P ∧
  (∀ s ∈ S, (∃ u ∈ S, s < u) → ∀ t, IsImmSucc P s t → ∃! u, IsImmSucc S s u ∧ t ≤ u) ∧
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ s ∈ S, lvl P s = f (lvl S s)

/-- `𝕊ⁿ_P`: the rooted strongly embedded `n`-trees of `P`. -/
def Sub (P : Set T) (n : ℕ) : Set (Set T) :=
  {S | StrongEmb S P ∧ HeightN S n ∧ Rooted S}

variable (T) in
/-- `T` is a finitely splitting rooted tree of height `ω`. -/
def IsTreeOmega : Prop :=
  (∀ t : T, (Set.Iio t).Finite) ∧
  (∀ t : T, IsChain (· ≤ ·) (Set.Iio t)) ∧
  (∃! t : T, ∀ x : T, ¬ x < t) ∧
  (∀ t : T, ∃ u, t < u) ∧
  (∀ t : T, {u | IsImmSucc Set.univ t u}.Finite)

/-- Milliken's tree theorem. -/
def Statement : Prop :=
  ∀ (T : Type) [PartialOrder T], IsTreeOmega T →
    ∀ n : ℕ, 0 < n →
    ∀ (r : ℕ) (C : Fin r → Set (Set T)),
      (∀ S ∈ Sub (Set.univ : Set T) n, ∃ i, S ∈ C i) →
      ∃ R : Set T, StrongEmb R Set.univ ∧ HeightOmega R ∧ Rooted R ∧
        ∃ i, Sub R n ⊆ C i

/-! ## Sanity section

The tree `ℕ` (one branch, each node `k` at level `k`) satisfies every hypothesis, the family
`𝕊ⁿ_ℕ` is non-empty (so the cover hypothesis is not vacuous for `r = 0`), and a cover with
`r = 1` exists. -/

section Sanity

/-- `ℕ` is a finitely splitting rooted tree of height `ω`. -/
theorem nat_isTreeOmega : IsTreeOmega ℕ := by
  refine ⟨fun t => Set.finite_Iio t, fun t => isChain_of_trichotomous _, ?_, fun t => ⟨t + 1, by omega⟩, ?_⟩
  · refine ⟨0, fun x hx => absurd hx (Nat.not_lt_zero x), fun y hy => ?_⟩
    by_contra h
    exact hy 0 (Nat.pos_of_ne_zero h)
  · intro t
    refine (Set.finite_singleton (t + 1)).subset ?_
    rintro u ⟨-, htu, hmin⟩
    simp only [Set.mem_singleton_iff]
    by_contra h
    exact hmin (t + 1) trivial (by omega) (by omega)

theorem lvl_univ_nat (s : ℕ) : lvl (Set.univ : Set ℕ) s = s := by
  have : {x | x ∈ (Set.univ : Set ℕ) ∧ x < s} = Set.Iio s := by ext; simp
  rw [lvl, this, Set.ncard_Iio_nat]

theorem lvl_Iio_nat {n s : ℕ} (hs : s < n) : lvl (Set.Iio n) s = s := by
  have : {x | x ∈ Set.Iio n ∧ x < s} = Set.Iio s := by
    ext x; simp only [Set.mem_Iio, Set.mem_ofPred_eq]; omega
  rw [lvl, this, Set.ncard_Iio_nat]

/-- The initial segment `{0, …, n-1}` is a rooted strongly embedded `n`-tree of `ℕ`. -/
theorem Iio_mem_Sub (n : ℕ) (hn : 0 < n) : Set.Iio n ∈ Sub (Set.univ : Set ℕ) n := by
  refine ⟨⟨Set.subset_univ _, ?_, id, strictMono_id, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro s hs ⟨u, hu, hsu⟩ t ⟨-, hst, ht⟩
    have ht1 : t = s + 1 := by
      by_contra h; exact ht (s + 1) trivial (by omega) (by omega)
    subst ht1
    simp only [Set.mem_Iio] at hs hu
    refine ⟨s + 1, ⟨⟨by simp; omega, by omega, fun x _ h1 h2 => by omega⟩, le_rfl⟩, ?_⟩
    rintro v ⟨⟨-, hv, hmin⟩, hv'⟩
    by_contra h
    exact hmin (s + 1) (by simp only [Set.mem_Iio]; omega) (by omega) (by omega)
  · intro s hs; rw [lvl_univ_nat, lvl_Iio_nat hs]; rfl
  · intro s hs; rw [lvl_Iio_nat hs]; exact hs
  · intro s hs h
    rw [lvl_Iio_nat hs] at h
    exact ⟨s + 1, by simp only [Set.mem_Iio]; omega, by omega⟩
  · refine ⟨0, ⟨hn, lvl_Iio_nat hn⟩, fun y ⟨hy, h0⟩ => ?_⟩
    rwa [lvl_Iio_nat hy] at h0

/-- All hypotheses hold at once: `T = ℕ`, `n = 2`, `r = 1`, `C₁` = everything. -/
example : IsTreeOmega ℕ ∧ 0 < 2 ∧
    ∀ S ∈ Sub (Set.univ : Set ℕ) 2, ∃ i : Fin 1, S ∈ (fun _ => Set.univ : Fin 1 → Set (Set ℕ)) i :=
  ⟨nat_isTreeOmega, by norm_num, fun _ _ => ⟨0, trivial⟩⟩

/-- With `r = 0` the cover hypothesis fails, since `𝕊ⁿ_ℕ` is non-empty. -/
example (C : Fin 0 → Set (Set ℕ)) : ¬ ∀ S ∈ Sub (Set.univ : Set ℕ) 1, ∃ i, S ∈ C i := by
  intro h
  obtain ⟨i, -⟩ := h _ (Iio_mem_Sub 1 (by norm_num))
  exact i.elim0

/-! ### Concrete checks on `ℕ`

For `n = 2`: `{0, 2}` is a strongly embedded 2-tree (`f 0 = 0`, `f 1 = 2`), while `{0, 1, 2}`
is not a 2-tree (the node `2` sits at level 2). -/

theorem lvl_02 (s : ℕ) (hs : s ∈ ({0, 2} : Set ℕ)) : lvl ({0, 2} : Set ℕ) s = s / 2 := by
  rcases hs with rfl | rfl
  · have : {x | x ∈ ({0, 2} : Set ℕ) ∧ x < 0} = ∅ := by ext x; simp
    rw [lvl, this, Set.ncard_empty]
  · have : {x | x ∈ ({0, 2} : Set ℕ) ∧ x < 2} = {0} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]; omega
    rw [lvl, this, Set.ncard_singleton]

example : ({0, 2} : Set ℕ) ∈ Sub (Set.univ : Set ℕ) 2 := by
  refine ⟨⟨Set.subset_univ _, ?_, fun k => 2 * k, fun a b h => by simp only; omega, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro s hs hnm t ⟨-, hst, ht⟩
    have ht1 : t = s + 1 := by
      by_contra h; exact ht (s + 1) trivial (by omega) (by omega)
    subst ht1
    rcases hs with rfl | rfl
    · refine ⟨2, ⟨⟨by simp, by norm_num, fun x hx h1 h2 => ?_⟩, by norm_num⟩, ?_⟩
      · rcases hx with rfl | rfl <;> omega
      · rintro v ⟨⟨hv, h0v, -⟩, -⟩
        rcases hv with rfl | rfl <;> omega
    · exfalso
      obtain ⟨u, hu, h2u⟩ := hnm
      rcases hu with rfl | rfl <;> omega
  · intro s hs
    rw [lvl_univ_nat, lvl_02 s hs]
    rcases hs with rfl | rfl <;> rfl
  · intro s hs; rw [lvl_02 s hs]; rcases hs with rfl | rfl <;> norm_num
  · intro s hs h
    rw [lvl_02 s hs] at h
    rcases hs with rfl | rfl
    · exact ⟨2, by simp, by norm_num⟩
    · norm_num at h
  · refine ⟨0, ⟨by simp, by rw [lvl_02 0 (by simp)]⟩, fun y ⟨hy, h0⟩ => ?_⟩
    rw [lvl_02 y hy] at h0
    rcases hy with rfl | rfl
    · rfl
    · norm_num at h0

example : ({0, 1, 2} : Set ℕ) ∉ Sub (Set.univ : Set ℕ) 2 := by
  rintro ⟨-, ⟨h, -⟩, -⟩
  have hl : lvl ({0, 1, 2} : Set ℕ) 2 = 2 := by
    have : {x | x ∈ ({0, 1, 2} : Set ℕ) ∧ x < 2} = {0, 1} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]; omega
    rw [lvl, this, Set.ncard_pair (by norm_num)]
  have := h 2 (by simp)
  omega

/-! ### Concrete checks on a branching tree

`Fork`: a root with two infinite branches `node true 0 < node true 1 < …` and
`node false 0 < node false 1 < …`. Taking both level-1 nodes gives a strongly embedded 2-tree;
taking only one of them breaks clause 2 at the root (the immediate successor `node false 0`
has no node of `S` above it). -/

inductive Fork
  | root
  | node (b : Bool) (m : ℕ)
  deriving DecidableEq

def Fork.le : Fork → Fork → Prop
  | .root, _ => True
  | .node _ _, .root => False
  | .node b m, .node b' m' => b = b' ∧ m ≤ m'

instance : PartialOrder Fork where
  le := Fork.le
  le_refl := by rintro (_ | ⟨b, m⟩) <;> simp [Fork.le]
  le_trans := by
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) (_ | ⟨c, k⟩) <;> simp only [Fork.le, imp_self, implies_true,
      true_imp_iff, IsEmpty.forall_iff, and_imp]
    rintro rfl h1 rfl h2; exact ⟨rfl, h1.trans h2⟩
  le_antisymm := by
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) <;> simp only [Fork.le, imp_self,
      true_imp_iff, IsEmpty.forall_iff, and_imp, Fork.node.injEq]
    rintro rfl h1 - h2; exact ⟨rfl, le_antisymm h1 h2⟩

theorem Fork.root_le (x : Fork) : Fork.root ≤ x := trivial

theorem Fork.not_lt_root (x : Fork) : ¬ x < Fork.root := by
  rcases x with _ | ⟨b, m⟩
  · exact lt_irrefl _
  · intro h; exact h.1

theorem Fork.root_lt_node (b : Bool) (m : ℕ) : Fork.root < Fork.node b m :=
  lt_of_le_of_ne trivial (by simp)

theorem Fork.node_lt_node {b b' : Bool} {m m' : ℕ} :
    Fork.node b m < Fork.node b' m' ↔ b = b' ∧ m < m' := by
  rw [lt_iff_le_not_ge]
  change (b = b' ∧ m ≤ m') ∧ ¬ (b' = b ∧ m' ≤ m) ↔ _
  constructor
  · rintro ⟨⟨rfl, h⟩, h'⟩; exact ⟨rfl, lt_of_le_of_ne h (fun e => h' ⟨rfl, e.ge⟩)⟩
  · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.le⟩, fun ⟨_, h'⟩ => absurd h' (not_le.2 h)⟩

theorem Fork.immSucc_root {t : Fork} (ht : IsImmSucc Set.univ Fork.root t) :
    ∃ b, t = Fork.node b 0 := by
  obtain ⟨-, hlt, hmin⟩ := ht
  rcases t with _ | ⟨b, m⟩
  · exact absurd hlt (lt_irrefl _)
  · refine ⟨b, ?_⟩
    rcases m with _ | m
    · rfl
    · exact absurd (Fork.node_lt_node.2 ⟨rfl, Nat.zero_lt_succ m⟩)
        (hmin _ trivial (Fork.root_lt_node b 0))

/-- The 2-tree with both level-1 nodes. -/
def forkS2 : Set Fork := {Fork.root, Fork.node true 0, Fork.node false 0}

theorem lvl_node0 (P : Set Fork) (hP : Fork.root ∈ P) (b : Bool) :
    lvl P (Fork.node b 0) = 1 := by
  have : {x | x ∈ P ∧ x < Fork.node b 0} = {Fork.root} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hx⟩
      rcases x with _ | ⟨b', m⟩
      · rfl
      · exact absurd (Fork.node_lt_node.1 hx).2 (Nat.not_lt_zero m)
    · rintro rfl; exact ⟨hP, Fork.root_lt_node b 0⟩
  rw [lvl, this, Set.ncard_singleton]

theorem lvl_root (P : Set Fork) : lvl P Fork.root = 0 := by
  have : {x | x ∈ P ∧ x < Fork.root} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ => Fork.not_lt_root x
  rw [lvl, this, Set.ncard_empty]

example : forkS2 ∈ Sub (Set.univ : Set Fork) 2 := by
  have hl : ∀ s ∈ forkS2, lvl forkS2 s = lvl Set.univ s := by
    rintro s (rfl | rfl | rfl)
    · rw [lvl_root, lvl_root]
    all_goals rw [lvl_node0 _ (by simp [forkS2]), lvl_node0 _ trivial]
  refine ⟨⟨Set.subset_univ _, ?_, id, strictMono_id, fun s hs => (hl s hs).symm⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro s hs hnm t ht
    rcases hs with rfl | rfl | rfl
    · obtain ⟨b, rfl⟩ := Fork.immSucc_root ht
      refine ⟨Fork.node b 0, ⟨⟨by cases b <;> simp [forkS2], Fork.root_lt_node b 0,
        fun x _ _ hx => ?_⟩, le_rfl⟩, ?_⟩
      · rcases x with _ | ⟨b', m⟩
        · exact lt_irrefl _ ‹Fork.root < Fork.root›
        · exact Nat.not_lt_zero m (Fork.node_lt_node.1 hx).2
      · rintro v ⟨⟨hv, -, -⟩, hle⟩
        rcases hv with rfl | rfl | rfl
        · exact absurd hle (by intro h; exact h)
        all_goals obtain ⟨rfl, -⟩ := hle; rfl
    all_goals
      exfalso
      obtain ⟨u, hu, hlt⟩ := hnm
      rcases hu with rfl | rfl | rfl
      · exact Fork.not_lt_root _ hlt
      all_goals exact Nat.lt_irrefl 0 (Fork.node_lt_node.1 hlt).2
  · rintro s (rfl | rfl | rfl)
    · rw [lvl_root]; norm_num
    all_goals rw [lvl_node0 _ (by simp [forkS2])]; norm_num
  · rintro s (rfl | rfl | rfl) h
    · exact ⟨Fork.node true 0, by simp [forkS2], Fork.root_lt_node true 0⟩
    all_goals rw [lvl_node0 _ (by simp [forkS2])] at h; norm_num at h
  · refine ⟨Fork.root, ⟨by simp [forkS2], lvl_root _⟩, ?_⟩
    rintro y ⟨(rfl | rfl | rfl), h0⟩
    · rfl
    all_goals rw [lvl_node0 _ (by simp [forkS2])] at h0; norm_num at h0

/-- Only one level-1 node: not strongly embedded (clause 2 fails at the root). -/
example : ({Fork.root, Fork.node true 0} : Set Fork) ∉ Sub (Set.univ : Set Fork) 2 := by
  rintro ⟨⟨-, h2, -⟩, -, -⟩
  have ht : IsImmSucc Set.univ Fork.root (Fork.node false 0) := by
    refine ⟨trivial, Fork.root_lt_node false 0, fun x _ h1 h2 => ?_⟩
    rcases x with _ | ⟨b', m⟩
    · exact lt_irrefl _ h1
    · exact Nat.not_lt_zero m (Fork.node_lt_node.1 h2).2
  obtain ⟨u, ⟨⟨hu, hlt, -⟩, hle⟩, -⟩ :=
    h2 Fork.root (by simp) ⟨Fork.node true 0, by simp, Fork.root_lt_node true 0⟩ _ ht
  rcases hu with rfl | rfl
  · exact lt_irrefl _ hlt
  · exact Bool.false_ne_true hle.1

end Sanity

end TuriMath.MillikenTree.B
