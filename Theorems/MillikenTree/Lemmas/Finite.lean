import Theorems.HalpernLauchli.Lemmas.Strong

/-!
# Milliken's tree theorem, Lemma 2: finite strong subtrees and `MT 1`

Everything is in the `List ℕ` model of the copied Halpern–Läuchli development (`IsFSTree`,
`StrongIdx`, ordered by `<+:`, height = length).

* `StrongIdxN T S n a`: the height-`n` version of `StrongIdx`: `S` is an `n`-level strong subtree of
  `T` whose levels sit at the `T`-levels `a 0 < a 1 < … < a (n-1)`. The sequence `a : ℕ → ℕ` is
  only read below `n` (use `StrictMonoOn a (Set.Iio n)`); this is the `Fin n → ℕ` of the issue, with
  the bound spelled out so that `a` composes with the ω-case `a ∘ b` of `StrongIdx`.
* `SubN R n`: the rooted `n`-subtrees of `R` (`𝕊ⁿ_R`), `MT n`: Milliken's theorem in this model.
* `StrongIdxN.trans` (finite transitivity), `StrongIdxN.extend` (an `(n+1)`-subtree extends to an
  `(n+2)`-subtree), `mt_one`.
-/

namespace TuriMath.MillikenTree.Lemmas

open TuriMath.HalpernLauchli.B TuriMath.HalpernLauchli.Lemmas

/-- `S` is a strong subtree of `T` with `n` levels, at the `T`-levels `a 0, …, a (n-1)`. -/
structure StrongIdxN (T S : Set (List ℕ)) (n : ℕ) (a : ℕ → ℕ) : Prop where
  subset : S ⊆ T
  level_mem : ∀ s ∈ S, ∃ i < n, s.length = a i
  level_nonempty : ∀ i < n, ∃ s ∈ S, s.length = a i
  succ : ∀ i, i + 1 < n → ∀ s ∈ S, s.length = a i → ∀ t, IsImmSucc T s t →
    ∃! q, q ∈ S ∧ q.length = a (i + 1) ∧ t <+: q
  closed : ∀ s ∈ S, ∀ i < n, a i < s.length → ∃ p ∈ S, p.length = a i ∧ p <+: s

/-- `𝕊ⁿ_R`: the rooted `n`-subtrees of `R` (some node of `S` lies below all of `S`). -/
def SubN (R : Set (List ℕ)) (n : ℕ) : Set (Set (List ℕ)) :=
  {S | ∃ a : ℕ → ℕ, StrictMonoOn a (Set.Iio n) ∧ StrongIdxN R S n a ∧ ∃ x ∈ S, ∀ s ∈ S, x <+: s}

/-- **Milliken's tree theorem** for `n`-subtrees, in the `List ℕ` model: every colouring of the
`n`-subtrees of an FS tree `T` is constant on the `n`-subtrees of some rooted ω-strong subtree. -/
def MT (n : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Set (List ℕ)), IsFSTree T → ∀ c : Set (List ℕ) → Fin r,
    ∃ (R : Set (List ℕ)) (a : ℕ → ℕ), StrictMono a ∧ StrongIdx T R a ∧
      (∃ x ∈ R, ∀ s ∈ R, x <+: s) ∧ ∃ j : Fin r, ∀ S ∈ SubN R n, c S = j

section Trans

variable {T R D : Set (List ℕ)} {a c : ℕ → ℕ} {n : ℕ}

/-- **Finite transitivity.** An `n`-subtree of an ω-strong subtree `R` of `T` is an `n`-subtree
of `T`. -/
theorem StrongIdxN.trans (hT : IsFSTree T) (ha : StrictMono a)
    (hc : StrictMonoOn c (Set.Iio n)) (hS : StrongIdx T R a) (hD : StrongIdxN R D n c) :
    StrongIdxN T D n c := by
  have hc' : ∀ i j, i < j → j < n → c i < c j := fun i j hij hj =>
    hc (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  have hca : ∀ i < n, ∃ m, c i = a m := fun i hi => by
    obtain ⟨s, hs, hl⟩ := hD.level_nonempty i hi
    obtain ⟨m, hm⟩ := hS.level_mem s (hD.subset hs)
    exact ⟨m, hl.symm.trans hm⟩
  refine ⟨fun s hs => hS.subset (hD.subset hs), hD.level_mem, hD.level_nonempty,
    fun k hk s hs hl t ht => ?_, hD.closed⟩
  have hsS := hD.subset hs
  obtain ⟨m, hm⟩ := hca k (by omega)
  have hsn : s.length = a m := hl.trans hm
  have htl := immSucc_length hT ht
  obtain ⟨q1, ⟨hq1S, hq1l, htq1⟩, hq1u⟩ := hS.succ m s hsS hsn t ht
  have himm : IsImmSucc R s q1 := by
    refine ⟨hq1S, strictPrefix_of (ht.2.1.1.trans htq1)
      (by rw [hsn, hq1l]; exact ha (Nat.lt_add_one m)), ?_⟩
    rintro ⟨r, hrS, h1, h2⟩
    obtain ⟨j, hj⟩ := hS.level_mem r hrS
    have a1 := lt_of_strictPrefix h1
    have a2 := lt_of_strictPrefix h2
    rw [hsn, hj] at a1
    rw [hj, hq1l] at a2
    have := ha.lt_iff_lt.1 a1
    have := ha.lt_iff_lt.1 a2
    omega
  obtain ⟨q, ⟨hqD, hql, hq1q⟩, hqu⟩ := hD.succ k hk s hs hl q1 himm
  refine ⟨q, ⟨hqD, hql, htq1.trans hq1q⟩, ?_⟩
  rintro q' ⟨hq'D, hq'l, htq'⟩
  have hq'S := hD.subset hq'D
  refine hqu q' ⟨hq'D, hq'l, ?_⟩
  obtain ⟨j, hj⟩ := hca (k + 1) hk
  have hlt : a m < a j := by rw [← hm, ← hj]; exact hc' k (k + 1) (Nat.lt_add_one k) hk
  have hmj : m + 1 ≤ j := ha.lt_iff_lt.1 hlt
  have hq'j : q'.length = a j := hq'l.trans hj
  have hp : ∃ p ∈ R, p.length = a (m + 1) ∧ p <+: q' := by
    rcases Nat.lt_or_ge (m + 1) j with h | h
    · exact hS.closed q' hq'S (m + 1) (by rw [hq'j]; exact ha h)
    · obtain rfl : j = m + 1 := by omega
      exact ⟨q', hq'S, hq'j, List.prefix_refl _⟩
  obtain ⟨p, hpS, hpl, hpq⟩ := hp
  have htp : t <+: p := List.prefix_of_prefix_length_le htq' hpq
    (by have := ha (Nat.lt_add_one m); rw [hpl, htl, hsn]; omega)
  have : p = q1 := hq1u p ⟨hpS, hpl, htp⟩
  rw [← this]; exact hpq

end Trans

/-! ## Extension -/

section Extend

variable {T S : Set (List ℕ)} {a : ℕ → ℕ} {n : ℕ}

/-- **Extension.** Every `(n+1)`-subtree `S` of `T` (top level `a n`) extends, for any `b > a n`,
to an `(n+2)`-subtree `S'` with top level `b`: it keeps `S` and adds, above each top node and each
of its immediate `T`-successors, one node of `T` on level `b`. -/
theorem StrongIdxN.extend (hT : IsFSTree T) (ha : StrictMonoOn a (Set.Iio (n + 1)))
    (hS : StrongIdxN T S (n + 1) a) {b : ℕ} (hb : a n < b) :
    ∃ S', StrongIdxN T S' (n + 2) (fun i => if i ≤ n then a i else b) ∧ S ⊆ S' ∧
      (∀ s ∈ S', s.length ≤ a n → s ∈ S) ∧ ∀ s ∈ S', s ∉ S → s.length = b := by
  have ha' : ∀ i j, i < j → j < n + 1 → a i < a j := fun i j hij hj =>
    ha (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  have hale : ∀ i, i ≤ n → a i ≤ a n := fun i hi => by
    rcases hi.lt_or_eq with h | h
    · exact (ha' i n h (by omega)).le
    · rw [h]
  have hSle : ∀ s ∈ S, s.length ≤ a n := fun s hs => by
    obtain ⟨i, hi, hl⟩ := hS.level_mem s hs
    rw [hl]; exact hale i (by omega)
  obtain ⟨E, hE⟩ := exists_ext_fun hT
  let N : Set (List ℕ) :=
    {q | ∃ s ∈ S, s.length = a n ∧ ∃ t, IsImmSucc T s t ∧ q = E t b}
  have hN : ∀ q ∈ N, q ∈ T ∧ q.length = b ∧ ∃ s ∈ S, s.length = a n ∧ s <+: q := by
    rintro q ⟨s, hs, hsl, t, ht, rfl⟩
    have htl := immSucc_length hT ht
    obtain ⟨h1, h2, h3⟩ := hE t ht.1 b (by omega)
    exact ⟨h1, h2, s, hs, hsl, ht.2.1.1.trans h3⟩
  have hNS : ∀ q ∈ N, q ∉ S := fun q hq hqS => by
    have := hSle q hqS
    have := (hN q hq).2.1
    omega
  refine ⟨S ∪ N, ⟨?_, ?_, ?_, ?_, ?_⟩, Set.subset_union_left, ?_, ?_⟩
  · rintro s (hs | hs)
    · exact hS.subset hs
    · exact (hN s hs).1
  · rintro s (hs | hs)
    · obtain ⟨i, hi, hl⟩ := hS.level_mem s hs
      exact ⟨i, by omega, by rw [if_pos (by omega)]; exact hl⟩
    · exact ⟨n + 1, by omega, by rw [if_neg (by omega)]; exact (hN s hs).2.1⟩
  · intro i hi
    rcases Nat.lt_or_ge n i with h | h
    · obtain rfl : i = n + 1 := by omega
      obtain ⟨s, hs, hl⟩ := hS.level_nonempty n (by omega)
      obtain ⟨t, ht⟩ := exists_immSucc hT (hS.subset hs)
      exact ⟨E t b, Or.inr ⟨s, hs, hl, t, ht, rfl⟩, by
        rw [if_neg (by omega)]
        exact ((hN _ ⟨s, hs, hl, t, ht, rfl⟩).2.1)⟩
    · obtain ⟨s, hs, hl⟩ := hS.level_nonempty i (by omega)
      exact ⟨s, Or.inl hs, by rw [if_pos h]; exact hl⟩
  · intro i hi s hs hl t ht
    have hi' : i ≤ n := by omega
    rw [if_pos hi'] at hl
    have hsS : s ∈ S := by
      rcases hs with hs | hs
      · exact hs
      · exfalso
        have := (hN s hs).2.1
        have := hale i hi'
        omega
    rcases Nat.lt_or_ge i n with hlt | hge
    · -- an interior level
      have hlt' : a i < b := lt_of_le_of_lt (hale i hi') hb
      obtain ⟨q, ⟨hqS, hql, htq⟩, hu⟩ := hS.succ i (by omega) s hsS hl t ht
      refine ⟨q, ⟨Or.inl hqS, by rw [if_pos (by omega)]; exact hql, htq⟩, ?_⟩
      rintro q' ⟨hq', hq'l, htq'⟩
      rw [if_pos (by omega)] at hq'l
      refine hu q' ⟨?_, hq'l, htq'⟩
      rcases hq' with hq' | hq'
      · exact hq'
      · exfalso
        have h1 := (hN q' hq').2.1
        have h2 := hale (i + 1) (by omega)
        omega
    · -- the top level
      obtain rfl : i = n := by omega
      have htl := immSucc_length hT ht
      refine ⟨E t b, ⟨Or.inr ⟨s, hsS, hl, t, ht, rfl⟩, ?_, ?_⟩, ?_⟩
      · rw [if_neg (by omega)]; exact (hE t ht.1 b (by omega)).2.1
      · exact (hE t ht.1 b (by omega)).2.2
      · rintro q' ⟨hq', hq'l, htq'⟩
        rw [if_neg (by omega)] at hq'l
        rcases hq' with hq' | hq'
        · have := hSle q' hq'; omega
        · obtain ⟨s', hs', hs'l, t', ht', rfl⟩ := hq'
          have htl' := immSucc_length hT ht'
          have : t = t' := prefix_eq_of_length htq' (hE t' ht'.1 b (by omega)).2.2
            (by rw [htl, htl', hl, hs'l])
          rw [this]
  · -- closed
    intro s hs i hi hlt
    have hi2 : i ≤ n ∨ i = n + 1 := by omega
    rcases hs with hs | hs
    · have hsl := hSle s hs
      rcases hi2 with hi2 | rfl
      · rw [if_pos hi2] at hlt
        obtain ⟨p, hp, hpl, hps⟩ := hS.closed s hs i (by omega) hlt
        exact ⟨p, Or.inl hp, by rw [if_pos hi2]; exact hpl, hps⟩
      · rw [if_neg (by omega)] at hlt; omega
    · obtain ⟨hsT, hsb, s0, hs0, hs0l, hs0s⟩ := hN s hs
      rcases hi2 with hi2 | rfl
      · rw [if_pos hi2] at hlt
        rcases hi2.lt_or_eq with h | rfl
        · obtain ⟨p, hp, hpl, hps⟩ := hS.closed s0 hs0 i (by omega)
            (by rw [hs0l]; exact ha' i n h (by omega))
          exact ⟨p, Or.inl hp, by rw [if_pos hi2]; exact hpl, hps.trans hs0s⟩
        · exact ⟨s0, Or.inl hs0, by rw [if_pos hi2]; exact hs0l, hs0s⟩
      · rw [if_neg (by omega)] at hlt; omega
  · intro s hs hl
    rcases hs with hs | hs
    · exact hs
    · have := (hN s hs).2.1; omega
  · intro s hs hns
    rcases hs with hs | hs
    · exact absurd hs hns
    · exact (hN s hs).2.1

end Extend

/-! ## `MT 1` -/

section One

/-- A rooted `1`-subtree of `R` is a single node of `R`. -/
theorem subN_one {R S : Set (List ℕ)} (h : S ∈ SubN R 1) : ∃ x ∈ R, S = {x} := by
  obtain ⟨a, -, hS, x, hx, hroot⟩ := h
  refine ⟨x, hS.subset hx, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun s hs => ?_⟩⟩
  obtain ⟨i, hi, hl⟩ := hS.level_mem s hs
  obtain ⟨j, hj, hl'⟩ := hS.level_mem x hx
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  exact ((hroot s hs).eq_of_length (hl'.trans hl.symm)).symm

/-- `SS 1`, from the Halpern–Läuchli development. -/
theorem ss_one : SS 1 := ss_of_sd sd_one

/-- **`MT 1`** (Lemma 2 (iii)): `SS 1` on the colouring `x ↦ c {x}`, then take the cone above a
node of the first level. -/
theorem mt_one : MT 1 := by
  intro r T hT c
  obtain ⟨S, A, hA, hS, j, hj⟩ := ss_one r (fun _ => T) (fun _ => hT)
    (fun y => c {y 0})
  have hmono : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono (p := (· ∈ A)) hA
  have hS0 : StrongIdx T (S 0) (Nat.nth (· ∈ A)) := by
    refine (strongIdx_iff hmono).1 ?_
    rw [Nat.range_nth_of_infinite (p := (· ∈ A)) hA]
    exact hS 0
  obtain ⟨x, hx, hxl⟩ := hS0.level_nonempty 0
  refine ⟨Cone (S 0) x, fun n => Nat.nth (· ∈ A) (0 + n), fun m n hmn => hmono (by omega),
    hS0.cone hT hmono hx hxl, ⟨x, ⟨hx, List.prefix_refl _⟩, fun s hs => hs.2⟩, j, ?_⟩
  intro S' hS'
  obtain ⟨y, hy, rfl⟩ := subN_one hS'
  have := hj (fun _ => y) ⟨y.length, fun i => by rw [Subsingleton.elim i 0]; exact ⟨hy.1, rfl⟩⟩
  simpa using this

end One

end TuriMath.MillikenTree.Lemmas
