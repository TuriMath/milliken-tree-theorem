import Theorems.HalpernLauchli.B

/-!
# Halpern–Läuchli, Lemma 1: trees, dense matrices, SD/DS/SS and the bridge to B

Infrastructure for Unger's proof ("A short proof of the Halpern–Läuchli theorem",
https://www.math.toronto.edu/sunger/halpern-lauchli.pdf), in statement B's model:
trees are `Set (List ℕ)` satisfying `B.IsFSTree`, ordered by `<+:`; the height of a node is its
length, so `B.TLevel T n` is `T(n)`. Nothing in `A.lean`, `B.lean`, `Equiv.lean` is touched.

## Reading of Unger's definitions

* "above" in a product is coordinatewise (`Above`).
* Colourings are total functions `(Fin d → List ℕ) → Fin r`; only their values on the relevant
  product matter, so this is the same as Unger's colourings of `∏ᵢ Tᵢ` or `∏^lev Tᵢ`.
* A `k`-`x̄`-dense matrix (`IsDense`): `Xᵢ ⊆ Tᵢ`, and every `t̄` with all `tᵢ ∈ Tᵢ(k)` above `x̄`
  has some `ȳ ∈ ∏ Xᵢ` above `t̄`. A matrix is monochromatic (`Mono`) if `c` is constant on `∏ Xᵢ`;
  a level matrix (`IsLevelMatrix`) if all `Xᵢ` sit on one common level.
* `SD d`, `DS d`, `SS d` are Definitions 1, 2, 3, quantified over every `r`, every family of
  `Fin d` finitely branching trees and every colouring. In `DS` the colour of the matrix may depend
  on `k` (as in Definition 2); `SDLev`/`DSLev` are the level-matrix variants (Claim 2 and the remark
  after Claim 3).
* Strong subtree (`IsStrongSubtree T S A`): Unger's (1) and (2), **plus** the tree-closure condition
  (3) below. Unger's (1)–(2) leave implicit that `S`, with the induced order, is a tree whose
  levels are exactly the `A`-levels: without it `S` may contain a stray node on a high `A`-level
  with no `S`-node below it on the lower `A`-levels, and then that node would be a root of `S`
  (in B's `SLevel`) while living on a high level of `T`, so B's `SLevel S 0 ⊆ TLevel T (f 0)`
  fails. Condition (3) is automatic for every strong subtree Unger's constructions produce
  (they grow `S` upwards from a root), so it only strengthens `SS d`'s conclusion.

## The bridge

`bridge`: strong subtrees with common level set `A`, monochromatic on the level product, give B's
conclusion with `f = Nat.nth (· ∈ A)` (the increasing enumeration of `A`).
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

/-! ## Products, cones, matrices -/

/-- The full product `∏ᵢ Tᵢ`. -/
def FullProd {d : ℕ} (T : Fin d → Set (List ℕ)) : Set (Fin d → List ℕ) := {x | ∀ i, x i ∈ T i}

/-- The level product `∏^lev Tᵢ`: all coordinates on the same level `n`. -/
def LevProd {d : ℕ} (T : Fin d → Set (List ℕ)) : Set (Fin d → List ℕ) :=
  {x | ∃ n, ∀ i, x i ∈ TLevel (T i) n}

/-- The cone `T↾t`: the nodes of `T` above `t`. -/
def Cone (T : Set (List ℕ)) (t : List ℕ) : Set (List ℕ) := {s | s ∈ T ∧ t <+: s}

/-- The cone of a product above `x̄`: `∏ᵢ Tᵢ↾xᵢ`. -/
def ConeProd {d : ℕ} (T : Fin d → Set (List ℕ)) (x : Fin d → List ℕ) : Set (Fin d → List ℕ) :=
  {y | ∀ i, y i ∈ Cone (T i) (x i)}

/-- `y` is above `x` in a product: coordinatewise. -/
def Above {d : ℕ} (y x : Fin d → List ℕ) : Prop := ∀ i, x i <+: y i

/-- `X` is a `k`-`x̄`-dense matrix in `T`. -/
def IsDense {d : ℕ} (T : Fin d → Set (List ℕ)) (x : Fin d → List ℕ) (k : ℕ)
    (X : Fin d → Set (List ℕ)) : Prop :=
  (∀ i, X i ⊆ T i) ∧
  ∀ t : Fin d → List ℕ, (∀ i, t i ∈ TLevel (T i) k) → Above t x →
    ∃ y : Fin d → List ℕ, (∀ i, y i ∈ X i) ∧ Above y t

/-- The matrix `X` is monochromatic for `c`: `c` is constant on `∏ᵢ Xᵢ`. -/
def Mono {d r : ℕ} (c : (Fin d → List ℕ) → Fin r) (X : Fin d → Set (List ℕ)) : Prop :=
  ∃ j : Fin r, ∀ y : Fin d → List ℕ, (∀ i, y i ∈ X i) → c y = j

/-- All `Xᵢ` lie on one common level of the `Tᵢ`. -/
def IsLevelMatrix {d : ℕ} (T : Fin d → Set (List ℕ)) (X : Fin d → Set (List ℕ)) : Prop :=
  ∃ l : ℕ, ∀ i, X i ⊆ TLevel (T i) l

/-! ## SD, DS, SS -/

/-- Definition 1, `SD_d`: somewhere dense.

**Amendment (Lemma 2).** We require `k` to exceed the heights of `x̄`. Unger leaves this implicit,
but without it `SD_d` is trivial (`x̄ = (root,…,root)`, `k = 0`, `Xᵢ = {root}`: the only level-`0`
tuple above `x̄` is `x̄`), and `SD_d ⇒ DS_d` would be unprovable. His Claim 1 uses `k > ht x`
(he takes `x = tᵢ` and looks strictly above it). `DS` needs no change: for `k < ht xᵢ` (some `i`) density is
vacuous, and the content is for `k ≥ max ht xᵢ`. -/
def SD (d : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Fin d → Set (List ℕ)), (∀ i, IsFSTree (T i)) →
    ∀ c : (Fin d → List ℕ) → Fin r,
      ∃ x ∈ FullProd T, ∃ k : ℕ, (∀ i, (x i).length < k) ∧
        ∃ X : Fin d → Set (List ℕ), IsDense T x k X ∧ Mono c X

/-- `SD_d` with a level matrix (Claim 2). -/
def SDLev (d : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Fin d → Set (List ℕ)), (∀ i, IsFSTree (T i)) →
    ∀ c : (Fin d → List ℕ) → Fin r,
      ∃ x ∈ FullProd T, ∃ k : ℕ, (∀ i, (x i).length < k) ∧
        ∃ X : Fin d → Set (List ℕ), IsDense T x k X ∧ Mono c X ∧ IsLevelMatrix T X

/-- Definition 2, `DS_d`: dense set. -/
def DS (d : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Fin d → Set (List ℕ)), (∀ i, IsFSTree (T i)) →
    ∀ c : (Fin d → List ℕ) → Fin r,
      ∃ x ∈ FullProd T, ∀ k : ℕ, ∃ X : Fin d → Set (List ℕ), IsDense T x k X ∧ Mono c X

/-- `DS_d` with level matrices (remark after Claim 3). -/
def DSLev (d : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Fin d → Set (List ℕ)), (∀ i, IsFSTree (T i)) →
    ∀ c : (Fin d → List ℕ) → Fin r,
      ∃ x ∈ FullProd T, ∀ k : ℕ, ∃ X : Fin d → Set (List ℕ),
        IsDense T x k X ∧ Mono c X ∧ IsLevelMatrix T X

/-- `S` is a strong subtree of `T` with level set `A` (Unger's (1), (2), and tree-closure (3)). -/
structure IsStrongSubtree (T S : Set (List ℕ)) (A : Set ℕ) : Prop where
  /-- `S ⊆ T`. -/
  subset : S ⊆ T
  /-- (1) every node of `S` lies on a level in `A`. -/
  level_mem : ∀ s ∈ S, s.length ∈ A
  /-- (1) every level in `A` meets `S`. -/
  level_nonempty : ∀ n ∈ A, ∃ s ∈ S, s.length = n
  /-- (2) for consecutive `m < n` in `A`, every immediate `T`-successor `t` of `s ∈ S ∩ T(m)`
  has a unique extension in `S ∩ T(n)`. -/
  succ : ∀ m n, m ∈ A → n ∈ A → m < n → (∀ k ∈ A, m < k → n ≤ k) →
    ∀ s ∈ S, s.length = m → ∀ t, IsImmSucc T s t →
      ∃! q, q ∈ S ∧ q.length = n ∧ t <+: q
  /-- (3) tree-closure: each node of `S` on an `A`-level has an `S`-node below it on every
  lower `A`-level. -/
  closed : ∀ s ∈ S, ∀ m ∈ A, m < s.length → ∃ p ∈ S, p.length = m ∧ p <+: s

/-- Definition 3, `SS_d`: strong subtrees. -/
def SS (d : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Fin d → Set (List ℕ)), (∀ i, IsFSTree (T i)) →
    ∀ c : (Fin d → List ℕ) → Fin r,
      ∃ (S : Fin d → Set (List ℕ)) (A : Set ℕ), A.Infinite ∧
        (∀ i, IsStrongSubtree (T i) (S i) A) ∧
        ∃ j : Fin r, ∀ y ∈ LevProd S, c y = j

/-! ## The bridge -/

section Bridge

variable {T S : Set (List ℕ)} {A : Set ℕ}

private theorem mem_A_nth (hA : A.Infinite) (n : ℕ) : Nat.nth (· ∈ A) n ∈ A :=
  Nat.nth_mem_of_infinite (p := (· ∈ A)) hA n

private theorem nth_mono (hA : A.Infinite) : StrictMono (Nat.nth (· ∈ A)) :=
  Nat.nth_strictMono (p := (· ∈ A)) hA

private theorem exists_nth (hA : A.Infinite) {a : ℕ} (ha : a ∈ A) :
    ∃ m, Nat.nth (· ∈ A) m = a := by
  have := Nat.range_nth_of_infinite (p := (· ∈ A)) hA
  have h : a ∈ Set.range (Nat.nth (· ∈ A)) := by rw [this]; exact ha
  exact h

private theorem consecutive (hA : A.Infinite) (m : ℕ) :
    ∀ k ∈ A, Nat.nth (· ∈ A) m < k → Nat.nth (· ∈ A) (m + 1) ≤ k := by
  intro k hk hlt
  obtain ⟨j, rfl⟩ := exists_nth hA hk
  have h1 := (nth_mono hA).lt_iff_lt.1 hlt
  exact (nth_mono hA).monotone (by omega)

/-- The `SLevel`s of a strong subtree are its intersections with the `T`-levels `f n`. -/
theorem sLevel_eq (hA : A.Infinite) (hS : IsStrongSubtree T S A) (n : ℕ) :
    SLevel S n = TLevel S (Nat.nth (· ∈ A) n) := by
  have hf := nth_mono hA
  ext s
  simp only [SLevel, TLevel, Set.mem_ofPred_eq]
  refine and_congr_right fun hs => ?_
  obtain ⟨m, hm⟩ := exists_nth hA (hS.level_mem s hs)
  have hset : {p | p ∈ S ∧ StrictPrefix p s} =
      (fun j => s.take (Nat.nth (· ∈ A) j)) '' Set.Iio m := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hp, hpre, hne⟩
      obtain ⟨j, hj⟩ := exists_nth hA (hS.level_mem p hp)
      have hlt : p.length < s.length := hpre.length_le.lt_of_ne fun e => hne (hpre.eq_of_length e)
      refine ⟨j, ?_, ?_⟩
      · rw [← hm, ← hj] at hlt
        exact hf.lt_iff_lt.1 hlt
      · rw [hj]
        exact (List.prefix_iff_eq_take.1 hpre).symm
    · rintro ⟨j, hj, rfl⟩
      have hlt : Nat.nth (· ∈ A) j < s.length := by rw [← hm]; exact hf hj
      obtain ⟨p, hpS, hpl, hpp⟩ := hS.closed s hs _ (mem_A_nth hA j) hlt
      have : p = s.take (Nat.nth (· ∈ A) j) := by
        rw [List.prefix_iff_eq_take.1 hpp, hpl]
      rw [← this]
      refine ⟨hpS, hpp, fun h => ?_⟩
      rw [h] at hpl; omega
  rw [hset, Set.InjOn.ncard_image, Set.ncard_Iio_nat]
  · rw [← hm]
    exact ⟨fun h => by rw [h], fun h => hf.injective h⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    have hi' : Nat.nth (· ∈ A) i < s.length := by rw [← hm]; exact hf hi
    have hj' : Nat.nth (· ∈ A) j < s.length := by rw [← hm]; exact hf hj
    have := congrArg List.length hij
    simp only [List.length_take] at this
    exact hf.injective (by omega)

private theorem strictPrefix_iff {p q : List ℕ} :
    StrictPrefix p q ↔ p <+: q ∧ p.length < q.length :=
  ⟨fun h => ⟨h.1, h.1.length_le.lt_of_ne fun e => h.2 (h.1.eq_of_length e)⟩,
   fun h => ⟨h.1, fun e => by rw [e] at h; exact lt_irrefl _ h.2⟩⟩

/-- A strong subtree (with infinite level set) is an ω-tree. -/
theorem isOmegaTree (hT : IsFSTree T) (hA : A.Infinite) (hS : IsStrongSubtree T S A) :
    IsOmegaTree S := by
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨s, hs, -⟩ := hS.level_nonempty _ (mem_A_nth hA 0)
    exact ⟨s, hs⟩
  · obtain ⟨m, hm⟩ := exists_nth hA (hS.level_mem s hs)
    obtain ⟨a, ha⟩ := hT.no_max s (hS.subset hs)
    have himm : IsImmSucc T s (s ++ [a]) := by
      refine ⟨ha, strictPrefix_iff.2 ⟨List.prefix_append _ _, by simp⟩, ?_⟩
      rintro ⟨r, -, h1, h2⟩
      rw [strictPrefix_iff] at h1 h2
      simp at h2
      omega
    have hlt : Nat.nth (· ∈ A) m < Nat.nth (· ∈ A) (m + 1) := nth_mono hA (by omega)
    obtain ⟨q, ⟨hqS, hql, htq⟩, -⟩ := hS.succ _ _ (mem_A_nth hA m) (mem_A_nth hA (m + 1)) hlt
      (consecutive hA m) s hs hm.symm _ himm
    refine ⟨q, hqS, strictPrefix_iff.2 ⟨(List.prefix_append _ _).trans htq, ?_⟩⟩
    rw [hql, ← hm]; exact hlt

/-- A strong subtree with infinite level set is strongly embedded with `f` the enumeration of
the level set. -/
theorem stronglyEmbedded (hA : A.Infinite) (hS : IsStrongSubtree T S A) :
    StronglyEmbedded S T (Nat.nth (· ∈ A)) := by
  have hf := nth_mono hA
  refine ⟨hS.subset, ?_, hf, fun n => ?_⟩
  · intro s hs _ t ht
    obtain ⟨m, hm⟩ := exists_nth hA (hS.level_mem s hs)
    have hlt : Nat.nth (· ∈ A) m < Nat.nth (· ∈ A) (m + 1) := hf (by omega)
    obtain ⟨q, ⟨hqS, hql, htq⟩, huniq⟩ := hS.succ _ _ (mem_A_nth hA m) (mem_A_nth hA (m + 1))
      hlt (consecutive hA m) s hs hm.symm t ht
    have hsq : StrictPrefix s q :=
      strictPrefix_iff.2 ⟨ht.2.1.1.trans htq, by rw [hql, ← hm]; exact hlt⟩
    have himm : IsImmSucc S s q := by
      refine ⟨hqS, hsq, ?_⟩
      rintro ⟨r, hr, h1, h2⟩
      obtain ⟨j, hj⟩ := exists_nth hA (hS.level_mem r hr)
      rw [strictPrefix_iff] at h1 h2
      rw [← hm, ← hj] at h1
      rw [hql, ← hj] at h2
      have a1 := hf.lt_iff_lt.1 h1.2
      have a2 := hf.lt_iff_lt.1 h2.2
      omega
    refine ⟨q, ⟨hS.subset hqS, htq, himm⟩, ?_⟩
    rintro q' ⟨-, htq', hq'⟩
    obtain ⟨hq'S, hsq', hno⟩ := hq'
    obtain ⟨j, hj⟩ := exists_nth hA (hS.level_mem q' hq'S)
    have hlt' := (strictPrefix_iff.1 hsq').2
    rw [← hm, ← hj] at hlt'
    have hj1 : m + 1 ≤ j := by have := hf.lt_iff_lt.1 hlt'; omega
    by_cases hjm : j = m + 1
    · exact huniq q' ⟨hq'S, by rw [← hj, hjm], htq'⟩
    · exfalso
      have hlt2 : Nat.nth (· ∈ A) (m + 1) < q'.length := by
        rw [← hj]; exact hf (by omega)
      obtain ⟨p, hpS, hpl, hpp⟩ := hS.closed q' hq'S _ (mem_A_nth hA (m + 1)) hlt2
      apply hno
      refine ⟨p, hpS, strictPrefix_iff.2 ⟨?_, ?_⟩, strictPrefix_iff.2 ⟨hpp, hpl ▸ hlt2⟩⟩
      · exact List.prefix_of_prefix_length_le hsq'.1 hpp (by rw [hpl, ← hm]; exact hlt.le)
      · rw [hpl, ← hm]; exact hlt
  · rw [sLevel_eq hA hS]
    exact fun s hs => ⟨hS.subset hs.1, hs.2⟩

/-- **Bridge.** Unger strong subtrees `Sᵢ ⊆ Tᵢ` with common level set `A`, monochromatic on the
level product, give B's conclusion, with `f` the increasing enumeration of `A`. -/
theorem bridge {d r : ℕ} {T S : Fin d → Set (List ℕ)} (hT : ∀ i, IsFSTree (T i)) {A : Set ℕ}
    (hA : A.Infinite) (hS : ∀ i, IsStrongSubtree (T i) (S i) A) (c : (Fin d → List ℕ) → Fin r)
    (hmono : ∃ j : Fin r, ∀ y ∈ LevProd S, c y = j) :
    ∃ f : ℕ → ℕ, (∀ i, IsOmegaTree (S i) ∧ StronglyEmbedded (S i) (T i) f) ∧
      ∃ k : Fin r, ∀ n : ℕ, ∀ x : Fin d → List ℕ, (∀ i, x i ∈ SLevel (S i) n) → c x = k := by
  obtain ⟨j, hj⟩ := hmono
  refine ⟨Nat.nth (· ∈ A), fun i => ⟨isOmegaTree (hT i) hA (hS i),
    stronglyEmbedded hA (hS i)⟩, j, fun n x hx => hj x ⟨Nat.nth (· ∈ A) n, fun i => ?_⟩⟩
  have := hx i
  rwa [sLevel_eq hA (hS i)] at this

end Bridge

end TuriMath.HalpernLauchli.Lemmas
