import Theorems.HalpernLauchli.Lemmas.Strong

/-!
# Halpern–Läuchli, Lemma 5c: fusion

Unger's Claim 5, repaired (see the planning comment on issue #13). Given FS trees `Tᵢ` (`i < d`),
an FS tree `U` and `c : (Fin d → List ℕ) → List ℕ → Fin r`, `fusion` produces strong subtrees `Sᵢ`
of `Tᵢ` with one common level enumeration `A` (`A 0 = 0`), such that for every `t ∈ U`, every
S-height `n ≥ |t|`, every tuple `x̄` of `Sᵢ`-nodes on the `T`-level `A n` and every tuple `σ̄` of
immediate `T`-successors of `x̄`, the colouring `c(·, t)` is constant on the level product of `S`
above `σ̄` (the constant may depend on `σ̄`).

The literal reading ("constant above `x̄`") is false: a strong subtree contains an extension of every
immediate successor of `x̄`, so `c(y, t) = y[|t|]` is not constant above `x̄` when `|t| = |x̄|`.

Plan: a single step (`singleStep`) refines everything above one successor tuple `σ̄` using `ss_cone`
and a selection lemma (`exists_strongIdx_in`: a "weak" strong subtree contains a strong one);
`stage` iterates it over the finitely many tasks `(σ̄, t)` of one height; `fusion` takes the
diagonal limit of the stages.
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

/-! ## Small helpers -/

section Helpers

variable {T S S' : Set (List ℕ)} {a e : ℕ → ℕ}

theorem tlevel_finite (hT : IsFSTree T) (n : ℕ) : (TLevel T n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton ([] : List ℕ)).subset ?_
    rintro s ⟨-, hs⟩
    simpa using hs
  | succ n ih =>
    have : TLevel T (n + 1) ⊆ ⋃ s ∈ TLevel T n, (fun a => s ++ [a]) '' {a | s ++ [a] ∈ T} := by
      rintro s ⟨hs, hl⟩
      have hne : s ≠ [] := by rintro rfl; simp at hl
      refine Set.mem_iUnion₂.2 ⟨s.dropLast, ⟨hT.prefix_closed s hs _ (List.dropLast_prefix s),
        by simp [hl]⟩, s.getLast hne, ?_, ?_⟩
      · simpa [List.dropLast_append_getLast hne] using hs
      · simp [List.dropLast_append_getLast hne]
    exact (ih.biUnion fun s hs => (hT.fin_split s hs.1).image _).subset this

theorem tlevel_le_finite (hT : IsFSTree T) (m : ℕ) : {t | t ∈ T ∧ t.length ≤ m}.Finite := by
  refine ((Set.finite_Iic m).biUnion fun n _ => tlevel_finite hT n).subset ?_
  intro t ht
  exact Set.mem_iUnion₂.2 ⟨t.length, ht.2, ht.1, rfl⟩

theorem immSucc_take (hT : IsFSTree T) {s : List ℕ} (hs : s ∈ T) {n : ℕ} (hn : n < s.length) :
    IsImmSucc T (s.take n) (s.take (n + 1)) := by
  have hpre : s.take n <+: s.take (n + 1) := by
    rw [List.prefix_iff_eq_take]
    simp [List.take_take]
  have hl1 : (s.take n).length = n := by simp; omega
  have hl2 : (s.take (n + 1)).length = n + 1 := by simp; omega
  refine ⟨hT.prefix_closed s hs _ (List.take_prefix _ _),
    strictPrefix_of hpre (by omega), ?_⟩
  rintro ⟨r, -, h1, h2⟩
  have a1 := lt_of_strictPrefix h1
  have a2 := lt_of_strictPrefix h2
  omega

/-- Extension of an immediate successor to any higher level of a strong subtree. -/
theorem StrongIdx.ext_level (hT : IsFSTree T) (hS : StrongIdx T S a) {p : ℕ} {s t : List ℕ}
    (hs : s ∈ S) (hl : s.length = a p) (ht : IsImmSucc T s t) :
    ∀ p', p < p' → ∃ q ∈ S, q.length = a p' ∧ t <+: q := by
  intro p' hp'
  induction p', hp' using Nat.le_induction with
  | base =>
    obtain ⟨q, ⟨hq, hql, htq⟩, -⟩ := hS.succ p s hs hl t ht
    exact ⟨q, hq, hql, htq⟩
  | succ p' _ ih =>
    obtain ⟨q, hq, hql, htq⟩ := ih
    obtain ⟨t', ht'⟩ := exists_immSucc hT (hS.subset hq)
    obtain ⟨q', ⟨hq', hq'l, ht'q'⟩, -⟩ := hS.succ p' q hq hql t' ht'
    exact ⟨q', hq', hq'l, htq.trans (ht'.2.1.1.trans ht'q')⟩

/-- If `S' ⊆ S` are strong subtrees whose level enumerations agree up to `M`, and `S'` is rooted,
they have the same nodes on the levels `a 0, …, a M`. -/
theorem StrongIdx.agree (hT : IsFSTree T) (ha : StrictMono a) (hS : StrongIdx T S a) (hS' : StrongIdx T S' e)
    (hsub : S' ⊆ S) {M : ℕ} (hae : ∀ k ≤ M, e k = a k) (h0 : a 0 = 0) :
    ∀ k ≤ M, ∀ s ∈ S, s.length = a k → s ∈ S' := by
  intro k
  induction k with
  | zero =>
    intro _ s _ hs
    obtain ⟨s', hs', hl'⟩ := hS'.level_nonempty 0
    rw [hae 0 (Nat.zero_le _), h0] at hl'
    have h1 : s = [] := List.length_eq_zero_iff.1 (hs.trans h0)
    have h2 : s' = [] := List.length_eq_zero_iff.1 hl'
    rw [h1, ← h2]; exact hs'
  | succ k ih =>
    intro hk s hs hl
    have hlt : a k < s.length := by rw [hl]; exact ha (Nat.lt_succ_self k)
    obtain ⟨p, hpS, hpl, hps⟩ := hS.closed s hs k hlt
    have hp' : p ∈ S' := ih (by omega) p hpS hpl
    have hp : p = s.take (a k) := by rw [List.prefix_iff_eq_take.1 hps, hpl]
    have ht : IsImmSucc T p (s.take (a k + 1)) := by
      rw [hp]; exact immSucc_take hT (hS.subset hs) hlt
    obtain ⟨q, ⟨hq, hql, htq⟩, -⟩ := hS'.succ k p hp' (hpl.trans (hae k (by omega)).symm) _ ht
    have h1 := (hS.succ k p hpS hpl _ ht).unique (y₁ := q) (y₂ := s)
      ⟨hsub hq, hql.trans (hae (k + 1) hk), htq⟩ ⟨hs, hl, List.take_prefix _ _⟩
    rw [← h1]; exact hq

end Helpers

/-! ## Selection: a weak strong subtree contains a strong one -/

section Select

variable {T X : Set (List ℕ)} {x : List ℕ} {e : ℕ → ℕ}

/-- The `n`-th level of the selected subtree. -/
def thinLvIn (T : Set (List ℕ)) (E : ℕ → List ℕ → List ℕ) (x : List ℕ) :
    ℕ → Set (List ℕ)
  | 0 => {x}
  | n + 1 => {q | ∃ s ∈ thinLvIn T E x n, ∃ t, IsImmSucc T s t ∧ q = E n t}

/-- **Selection.** If `X ⊆ T` contains `x` (of height `e 0`) and every node of `X` on a level `e n`
has, for each immediate `T`-successor `t`, *some* extension in `X` on the level `e (n+1)`, then `X`
contains a strong subtree of `T` with level enumeration `e`, rooted at `x`. -/
theorem exists_strongIdx_in (hT : IsFSTree T) (hXT : X ⊆ T) (hx : x ∈ X) (he : StrictMono e)
    (h0 : e 0 = x.length)
    (hext : ∀ n s, s ∈ X → s.length = e n → ∀ t, IsImmSucc T s t →
      ∃ q ∈ X, q.length = e (n + 1) ∧ t <+: q) :
    ∃ S, StrongIdx T S e ∧ x ∈ S ∧ S ⊆ X ∧ ∀ s ∈ S, x <+: s := by
  have : ∀ n t, ∃ y, (∃ s ∈ X, s.length = e n ∧ IsImmSucc T s t) →
      y ∈ X ∧ y.length = e (n + 1) ∧ t <+: y := by
    intro n t
    by_cases h : ∃ s ∈ X, s.length = e n ∧ IsImmSucc T s t
    · obtain ⟨s, hs, hl, ht⟩ := h
      obtain ⟨q, hq, hql, htq⟩ := hext n s hs hl t ht
      exact ⟨q, fun _ => ⟨hq, hql, htq⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose E hE using this
  let Lv := thinLvIn T E x
  have P : ∀ n, ∀ s ∈ Lv n, s ∈ X ∧ s.length = e n ∧ x <+: s := by
    intro n
    induction n with
    | zero =>
      rintro s (rfl : s = x)
      exact ⟨hx, h0.symm, List.prefix_refl _⟩
    | succ n ih =>
      rintro q ⟨s, hs, t, ht, rfl⟩
      obtain ⟨hsX, hsl, hxs⟩ := ih s hs
      obtain ⟨h1, h2, h3⟩ := hE n t ⟨s, hsX, hsl, ht⟩
      exact ⟨h1, h2, hxs.trans (ht.2.1.1.trans h3)⟩
  have Q : ∀ n, (Lv n).Nonempty := by
    intro n
    induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := exists_immSucc hT (hXT (P n s hs).1)
      exact ⟨_, s, hs, t, ht, rfl⟩
  have R : ∀ n, ∀ s ∈ Lv n, ∀ i ≤ n, ∃ p ∈ Lv i, p <+: s := by
    intro n
    induction n with
    | zero =>
      intro s hs i hi
      obtain rfl : i = 0 := by omega
      exact ⟨s, hs, List.prefix_refl _⟩
    | succ n ih =>
      rintro q hq i hi
      obtain ⟨s, hs, t, ht, rfl⟩ := hq
      have hsq : s <+: E n t := ht.2.1.1.trans (hE n t ⟨s, (P n s hs).1, (P n s hs).2.1, ht⟩).2.2
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · obtain ⟨p, hp, hps⟩ := ih s hs i (by omega)
        exact ⟨p, hp, hps.trans hsq⟩
      · obtain rfl : i = n + 1 := by omega
        exact ⟨_, ⟨s, hs, t, ht, rfl⟩, List.prefix_refl _⟩
  have idx : ∀ {n j} {s : List ℕ}, s ∈ Lv n → s.length = e j → n = j := by
    intro n j s hs hl
    exact he.injective ((P n s hs).2.1.symm.trans hl)
  refine ⟨⋃ n, Lv n, ⟨?_, ?_, ?_, ?_, ?_⟩, Set.mem_iUnion.2 ⟨0, rfl⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact hXT (P n s hn).1
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact ⟨n, (P n s hn).2.1⟩
  · intro n
    obtain ⟨s, hs⟩ := Q n
    exact ⟨s, Set.mem_iUnion.2 ⟨n, hs⟩, (P n s hs).2.1⟩
  · intro n s hs hl t ht
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hs
    obtain rfl : m = n := idx hm hl
    obtain ⟨h1, h2, h3⟩ := hE m t ⟨s, (P m s hm).1, hl, ht⟩
    refine ⟨E m t, ⟨Set.mem_iUnion.2 ⟨m + 1, s, hm, t, ht, rfl⟩, h2, h3⟩, ?_⟩
    rintro q' ⟨hq', hql, htq⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq'
    obtain rfl : j = m + 1 := idx hj hql
    obtain ⟨s', hs', t', ht', rfl⟩ := hj
    have h3' := (hE m t' ⟨s', (P m s' hs').1, (P m s' hs').2.1, ht'⟩).2.2
    have : t = t' := prefix_eq_of_length htq h3'
      (by rw [immSucc_length hT ht, immSucc_length hT ht', hl, (P m s' hs').2.1])
    rw [this]
  · intro s hs n hn
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hs
    have hnm : n ≤ m := by
      have := (P m s hm).2.1
      rw [this] at hn
      exact (he.lt_iff_lt.1 hn).le
    obtain ⟨p, hp, hps⟩ := R m s hm n hnm
    exact ⟨p, Set.mem_iUnion.2 ⟨n, hp⟩, (P n p hp).2.1, hps⟩
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact (P n s hn).1
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact (P n s hn).2.2

end Select

/-! ## One refinement step above a successor tuple -/

section Step

variable {d r : ℕ} {T : Fin d → Set (List ℕ)}

/-- **One step.** Let `Sᵢ` be rooted strong subtrees of `Tᵢ` with level enumeration `a`, `σ̄` a tuple
of immediate `T`-successors of nodes of `Sᵢ` on the `T`-level `a m`, and `c` a colouring. Then there
are strong subtrees `S'ᵢ ⊆ Sᵢ`, with a level enumeration `e` agreeing with `a` up to `m`, such that
`c` is constant on the level product of `S'` above `σ̄`. -/
theorem singleStep (hSS : SS d) (hT : ∀ i, IsFSTree (T i))
    {S : Fin d → Set (List ℕ)} {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 0)
    (hS : ∀ i, StrongIdx (T i) (S i) a) {m : ℕ} {σ : Fin d → List ℕ}
    (hσ : ∀ i, σ i ∈ T i ∧ (σ i).length = a m + 1 ∧ (σ i).take (a m) ∈ S i)
    (c : (Fin d → List ℕ) → Fin r) :
    ∃ (S' : Fin d → Set (List ℕ)) (e : ℕ → ℕ), StrictMono e ∧ (∀ k ≤ m, e k = a k) ∧
      (∀ i, StrongIdx (T i) (S' i) e ∧ S' i ⊆ S i) ∧
      ∃ j : Fin r, ∀ y ∈ LevProd S', Above y σ → c y = j := by
  have htl : ∀ i, ((σ i).take (a m)).length = a m := fun i => by
    rw [List.length_take, (hσ i).2.1]; omega
  have hx : ∀ i, IsImmSucc (T i) ((σ i).take (a m)) (σ i) := by
    intro i
    have h1 := immSucc_take (hT i) (hσ i).1 (n := a m) (by rw [(hσ i).2.1]; omega)
    have h2 : (σ i).take (a m + 1) = σ i := List.take_of_length_le (by rw [(hσ i).2.1])
    rwa [h2] at h1
  have hq : ∀ i, ∃ q ∈ S i, q.length = a (m + 1) ∧ σ i <+: q := fun i => by
    obtain ⟨q, h, -⟩ := (hS i).succ m _ (hσ i).2.2 (htl i) (σ i) (hx i)
    exact ⟨q, h⟩
  choose q hqS hql hσq using hq
  have hC : ∀ i, StrongIdx (T i) (Cone (S i) (q i)) (fun n => a (m + 1 + n)) := fun i =>
    (hS i).cone (hT i) ha (hqS i) (m := m + 1) (hql i)
  obtain ⟨R, b, hb, hR, hRsub, j, hj⟩ := ss_cone hSS hT (a := fun n => a (m + 1 + n))
    (S := fun i => Cone (S i) (q i)) (fun n n' h => ha (by omega)) hC (x := q)
    (fun i => ⟨hqS i, List.prefix_refl _⟩) (fun i => by simpa using hql i) c
  have hRS : ∀ i, ∀ y ∈ R i, y ∈ S i := fun i y hy => (hRsub i y hy).1.1
  let e : ℕ → ℕ := fun k => if k ≤ m then a k else a (m + 1 + b (k - (m + 1)))
  have he1 : ∀ k ≤ m, e k = a k := fun k hk => by simp [e, hk]
  have he2 : ∀ k, e (m + 1 + k) = a (m + 1 + b k) := fun k => by
    have : ¬ (m + 1 + k ≤ m) := by omega
    simp only [e, this, ↓reduceIte]
    rw [show m + 1 + k - (m + 1) = k by omega]
  have he : StrictMono e := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    by_cases hk : k + 1 ≤ m
    · rw [he1 k (by omega), he1 (k + 1) hk]; exact ha (Nat.lt_succ_self k)
    · by_cases hk2 : k = m
      · subst hk2
        rw [he1 k le_rfl]
        have := he2 0
        simp only [Nat.add_zero] at this
        rw [this]; exact ha (by omega)
      · obtain ⟨k', rfl⟩ : ∃ k', k = m + 1 + k' := ⟨k - (m + 1), by omega⟩
        rw [he2 k', show m + 1 + k' + 1 = m + 1 + (k' + 1) by omega, he2 (k' + 1)]
        exact ha (by have := hb (show k' < k' + 1 by omega); omega)
  let X : Fin d → Set (List ℕ) := fun i =>
    {s | s ∈ S i ∧ (s.length ≤ a m ∨ ¬ σ i <+: s)} ∪ R i
  have hXS : ∀ i, X i ⊆ S i := by
    rintro i s (h | h)
    · exact h.1
    · exact hRS i s h
  have hext : ∀ i n s, s ∈ X i → s.length = e n → ∀ t, IsImmSucc (T i) s t →
      ∃ q' ∈ X i, q'.length = e (n + 1) ∧ t <+: q' := by
    intro i n s hsX hsl t ht
    by_cases hsR : s ∈ R i
    · obtain ⟨k, hk⟩ := (hR i).level_mem s hsR
      have hn : n = m + 1 + k := he.injective (by rw [← hsl, hk, he2])
      obtain ⟨q', ⟨hq', hq'l, htq'⟩, -⟩ := (hR i).succ k s hsR hk t ht
      refine ⟨q', Or.inr hq', ?_, htq'⟩
      rw [hn, show m + 1 + k + 1 = m + 1 + (k + 1) by omega, he2]; exact hq'l
    · have hsS : s ∈ S i ∧ (s.length ≤ a m ∨ ¬ σ i <+: s) := hsX.resolve_right hsR
      rcases lt_trichotomy n m with hnm | hnm | hnm
      · have hsl' : s.length = a n := hsl.trans (he1 n hnm.le)
        obtain ⟨q', ⟨hq', hq'l, htq'⟩, -⟩ := (hS i).succ n s hsS.1 hsl' t ht
        refine ⟨q', Or.inl ⟨hq', Or.inl ?_⟩, ?_, htq'⟩
        · rw [hq'l]; exact ha.monotone (by omega)
        · rw [he1 (n + 1) (by omega)]; exact hq'l
      · have hsl' : s.length = a m := by rw [← hnm]; exact hsl.trans (he1 n hnm.le)
        by_cases htσ : t = σ i
        · subst htσ
          obtain ⟨y, hy, hyl⟩ := (hR i).level_nonempty 0
          refine ⟨y, Or.inr hy, ?_, (hσq i).trans (hRsub i y hy).2⟩
          rw [hnm]
          exact hyl.trans (he2 0).symm
        · obtain ⟨q', hq', hq'l, htq'⟩ := (hS i).ext_level (hT i) hsS.1 (p := m) hsl' ht
            (m + 1 + b 0) (by omega)
          refine ⟨q', Or.inl ⟨hq', Or.inr ?_⟩, ?_, htq'⟩
          · intro hσq'
            apply htσ
            exact prefix_eq_of_length htq' hσq'
              (by rw [immSucc_length (hT i) ht, hsl', (hσ i).2.1])
          · rw [hnm, hq'l]; exact (he2 0).symm
      · obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
        rw [he2] at hsl
        obtain ⟨q', hq', hq'l, htq'⟩ := (hS i).ext_level (hT i) hsS.1 hsl ht
          (m + 1 + b (k + 1)) (by have := hb (show k < k + 1 by omega); omega)
        refine ⟨q', Or.inl ⟨hq', Or.inr ?_⟩, ?_, htq'⟩
        · intro hσq'
          have hlen : (σ i).length ≤ s.length := by
            rw [(hσ i).2.1, hsl]; exact ha (by omega)
          have hsq' : s <+: q' := ht.2.1.1.trans htq'
          have hss : σ i <+: s := List.prefix_of_prefix_length_le hσq' hsq' hlen
          have hlt : a m < a (m + 1 + b k) := ha (by omega)
          rcases hsS.2 with h | h
          · omega
          · exact h hss
        · rw [show m + 1 + k + 1 = m + 1 + (k + 1) by omega, he2]; exact hq'l
  have hSel : ∀ i, ∃ S1, StrongIdx (T i) S1 e ∧ S1 ⊆ X i := fun i => by
    have hroot : [] ∈ S i := by
      obtain ⟨s, hs, hl⟩ := (hS i).level_nonempty 0
      rw [h0] at hl
      rwa [List.length_eq_zero_iff.1 hl] at hs
    obtain ⟨S1, h1, -, h3, -⟩ := exists_strongIdx_in (hT i)
      (fun s hs => (hS i).subset (hXS i hs)) (x := []) (X := X i)
      (Or.inl ⟨hroot, Or.inl (by simp)⟩) he (by rw [he1 0 (Nat.zero_le _), h0]; rfl) (hext i)
    exact ⟨S1, h1, h3⟩
  choose S' hS'1 hS'2 using hSel
  refine ⟨S', e, he, he1, fun i => ⟨hS'1 i, fun s hs => hXS i (hS'2 i hs)⟩, j, ?_⟩
  intro y hy hab
  apply hj
  obtain ⟨n, hn⟩ := hy
  refine ⟨n, fun i => ?_⟩
  have hyX := hS'2 i (hn i).1
  have : y i ∈ R i := by
    rcases hyX with ⟨-, h | h⟩ | h
    · exfalso
      have := (hab i).length_le
      rw [(hσ i).2.1] at this
      omega
    · exact absurd (hab i) h
    · exact h
  exact ⟨this, (hn i).2⟩

end Step

/-! ## One stage: all successor tuples of one height -/

section Stage

variable {d r : ℕ} {T : Fin d → Set (List ℕ)}

/-- The goal of stage `m`, at `T`-level `L`: for every `t ∈ U` with `|t| ≤ m` and every successor
tuple `σ̄` (of nodes of `S` on the `T`-level `L`), `c(·, t)` is constant on the level product of `S`
above `σ̄`. -/
def Goal (T : Fin d → Set (List ℕ)) (U : Set (List ℕ)) (c : (Fin d → List ℕ) → List ℕ → Fin r)
    (m L : ℕ) (S : Fin d → Set (List ℕ)) : Prop :=
  ∀ t ∈ U, t.length ≤ m → ∀ σ : Fin d → List ℕ,
    (∀ i, σ i ∈ T i ∧ (σ i).length = L + 1 ∧ (σ i).take L ∈ S i) →
    ∃ j : Fin r, ∀ y ∈ LevProd S, Above y σ → c y t = j

theorem levProd_mono {S S' : Fin d → Set (List ℕ)} (h : ∀ i, S' i ⊆ S i) {y : Fin d → List ℕ}
    (hy : y ∈ LevProd S') : y ∈ LevProd S := by
  obtain ⟨n, hn⟩ := hy
  exact ⟨n, fun i => ⟨h i (hn i).1, (hn i).2⟩⟩

theorem stage_aux (hSS : SS d) (hT : ∀ i, IsFSTree (T i))
    (c : (Fin d → List ℕ) → List ℕ → Fin r) (m : ℕ)
    (F : Finset ((Fin d → List ℕ) × List ℕ)) :
    ∀ (S : Fin d → Set (List ℕ)) (a : ℕ → ℕ), StrictMono a → a 0 = 0 →
      (∀ i, StrongIdx (T i) (S i) a) →
      ∃ (S' : Fin d → Set (List ℕ)) (e : ℕ → ℕ), StrictMono e ∧ (∀ k ≤ m, e k = a k) ∧
        (∀ i, StrongIdx (T i) (S' i) e ∧ S' i ⊆ S i) ∧
        ∀ p ∈ F, (∀ i, p.1 i ∈ T i ∧ (p.1 i).length = a m + 1 ∧ (p.1 i).take (a m) ∈ S' i) →
          ∃ j : Fin r, ∀ y ∈ LevProd S', Above y p.1 → c y p.2 = j := by
  induction F using Finset.induction_on with
  | empty =>
    intro S a ha h0 hS
    exact ⟨S, a, ha, fun _ _ => rfl, fun i => ⟨hS i, subset_rfl⟩, by simp⟩
  | insert p F hpF ih =>
    intro S a ha h0 hS
    obtain ⟨S1, e1, he1, hae1, hS1, hF1⟩ := ih S a ha h0 hS
    have h01 : e1 0 = 0 := (hae1 0 (Nat.zero_le _)).trans h0
    by_cases hp : ∀ i, p.1 i ∈ T i ∧ (p.1 i).length = a m + 1 ∧ (p.1 i).take (a m) ∈ S1 i
    · have hem : e1 m = a m := hae1 m le_rfl
      obtain ⟨S2, e2, he2, hae2, hS2, j, hj⟩ := singleStep hSS hT he1 h01 (fun i => (hS1 i).1)
        (m := m) (σ := p.1) (fun i => by rw [hem]; exact hp i) (fun y => c y p.2)
      refine ⟨S2, e2, he2, fun k hk => (hae2 k hk).trans ((hae1 k hk)), fun i =>
        ⟨(hS2 i).1, (hS2 i).2.trans (hS1 i).2⟩, ?_⟩
      intro p' hp' hc
      rcases Finset.mem_insert.1 hp' with rfl | hp'
      · exact ⟨j, hj⟩
      · obtain ⟨j', hj'⟩ := hF1 p' hp' (fun i => ⟨(hc i).1, (hc i).2.1, (hS2 i).2 (hc i).2.2⟩)
        exact ⟨j', fun y hy hab => hj' y (levProd_mono (fun i => (hS2 i).2) hy) hab⟩
    · refine ⟨S1, e1, he1, hae1, hS1, ?_⟩
      intro p' hp' hc
      rcases Finset.mem_insert.1 hp' with rfl | hp'
      · exact absurd hc hp
      · exact hF1 p' hp' hc

theorem stage (hSS : SS d) (hT : ∀ i, IsFSTree (T i)) {U : Set (List ℕ)} (hU : IsFSTree U)
    (c : (Fin d → List ℕ) → List ℕ → Fin r) (m : ℕ)
    {S : Fin d → Set (List ℕ)} {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 0)
    (hS : ∀ i, StrongIdx (T i) (S i) a) :
    ∃ (S' : Fin d → Set (List ℕ)) (e : ℕ → ℕ), StrictMono e ∧ (∀ k ≤ m, e k = a k) ∧
      (∀ i, StrongIdx (T i) (S' i) e ∧ S' i ⊆ S i) ∧ Goal T U c m (a m) S' := by
  have hfin : {p : (Fin d → List ℕ) × List ℕ | p.2 ∈ U ∧ p.2.length ≤ m ∧
      ∀ i, p.1 i ∈ TLevel (T i) (a m + 1)}.Finite := by
    have h1 : {σ : Fin d → List ℕ | ∀ i, σ i ∈ TLevel (T i) (a m + 1)}.Finite := by
      have := Set.Finite.pi (t := fun i => TLevel (T i) (a m + 1)) (fun i => tlevel_finite (hT i) _)
      simpa [Set.pi] using this
    refine (h1.prod (tlevel_le_finite hU m)).subset ?_
    rintro ⟨σ, t⟩ ⟨htU, htl, hσ⟩
    exact ⟨hσ, htU, htl⟩
  obtain ⟨S', e, he, hae, hS', hF⟩ := stage_aux hSS hT c m hfin.toFinset S a ha h0 hS
  refine ⟨S', e, he, hae, hS', fun t ht htl σ hσ => ?_⟩
  exact hF (σ, t) (hfin.mem_toFinset.2 ⟨ht, htl, fun i => ⟨(hσ i).1, (hσ i).2.1⟩⟩) hσ

end Stage

/-! ## The fusion: diagonal limit of the stages -/

section Fusion

variable {d r : ℕ} {T : Fin d → Set (List ℕ)}

/-- **Fusion (repaired Unger Claim 5).** See the module docstring. -/
theorem fusion (hSS : SS d) (hT : ∀ i, IsFSTree (T i)) {U : Set (List ℕ)} (hU : IsFSTree U)
    (c : (Fin d → List ℕ) → List ℕ → Fin r) :
    ∃ (S : Fin d → Set (List ℕ)) (A : ℕ → ℕ), StrictMono A ∧ A 0 = 0 ∧
      (∀ i, StrongIdx (T i) (S i) A) ∧
      ∀ t ∈ U, ∀ n, t.length ≤ n → ∀ x : Fin d → List ℕ,
        (∀ i, x i ∈ S i ∧ (x i).length = A n) →
        ∀ σ : Fin d → List ℕ, (∀ i, IsImmSucc (T i) (x i) (σ i)) →
          ∃ j : Fin r, ∀ y ∈ LevProd S, Above y σ → c y t = j := by
  let Inv : (Fin d → Set (List ℕ)) × (ℕ → ℕ) → Prop := fun p =>
    StrictMono p.2 ∧ p.2 0 = 0 ∧ ∀ i, StrongIdx (T i) (p.1 i) p.2
  have step : ∀ (m : ℕ) (p : {p // Inv p}), ∃ p' : {p // Inv p},
      (∀ k ≤ m, p'.1.2 k = p.1.2 k) ∧ (∀ i, p'.1.1 i ⊆ p.1.1 i) ∧
        Goal T U c m (p.1.2 m) p'.1.1 := by
    intro m p
    obtain ⟨S', e, he, hae, hS', hG⟩ := stage hSS hT hU c m p.2.1 p.2.2.1 p.2.2.2
    exact ⟨⟨(S', e), he, (hae 0 (Nat.zero_le _)).trans p.2.2.1, fun i => (hS' i).1⟩, hae,
      fun i => (hS' i).2, hG⟩
  choose f hf using step
  let init : {p // Inv p} := ⟨(T, id), strictMono_id, rfl, fun i => strongIdx_self (hT i)⟩
  let seq : ℕ → {p // Inv p} := fun m => Nat.rec init (fun k p => f k p) m
  have hseq : ∀ m, seq (m + 1) = f m (seq m) := fun m => rfl
  let aa : ℕ → ℕ → ℕ := fun m => (seq m).1.2
  let SS' : ℕ → Fin d → Set (List ℕ) := fun m => (seq m).1.1
  have hInv : ∀ m, StrictMono (aa m) ∧ aa m 0 = 0 ∧ ∀ i, StrongIdx (T i) (SS' m i) (aa m) :=
    fun m => (seq m).2
  have hstep : ∀ m, (∀ k ≤ m, aa (m + 1) k = aa m k) ∧ (∀ i, SS' (m + 1) i ⊆ SS' m i) ∧
      Goal T U c m (aa m m) (SS' (m + 1)) := fun m => by
    have := hf m (seq m)
    rw [← hseq] at this
    exact this
  have hagr : ∀ k m, k ≤ m → aa m k = aa k k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih => rw [(hstep m).1 k hkm, ih]
  have hnest : ∀ k m, k ≤ m → ∀ i, SS' m i ⊆ SS' k i := by
    intro k m hkm i
    induction m, hkm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m hkm ih => exact ((hstep m).2.1 i).trans ih
  let A : ℕ → ℕ := fun k => aa k k
  have hA : StrictMono A := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h1 := (hInv (k + 1)).1 (Nat.lt_succ_self k)
    have h2 := (hstep k).1 k le_rfl
    show aa k k < aa (k + 1) (k + 1)
    rw [← h2]; exact h1
  have hfront : ∀ k m, k ≤ m → ∀ i, ∀ s ∈ SS' k i, s.length = A k → s ∈ SS' m i := by
    intro k m hkm i
    induction m, hkm using Nat.le_induction with
    | base => exact fun s hs _ => hs
    | succ m hkm ih =>
      intro s hs hl
      have hsm := ih s hs hl
      exact StrongIdx.agree (hT i) (hInv m).1 ((hInv m).2.2 i) ((hInv (m + 1)).2.2 i)
        ((hstep m).2.1 i) (M := m) (fun k hk => (hstep m).1 k hk) (hInv m).2.1 k hkm s hsm
        (by rw [hl, hagr k m hkm])
  let Sinf : Fin d → Set (List ℕ) := fun i => {s | ∃ m, s ∈ SS' m i ∧ s.length = A m}
  have hinS : ∀ i s n, s ∈ Sinf i → s.length = A n → s ∈ SS' n i := by
    rintro i s n ⟨m, hm, hl⟩ hl'
    obtain rfl : m = n := hA.injective (hl.symm.trans hl')
    exact hm
  have hstrong : ∀ i, StrongIdx (T i) (Sinf i) A := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro s ⟨m, hm, -⟩
      exact ((hInv m).2.2 i).subset hm
    · rintro s ⟨m, -, hl⟩
      exact ⟨m, hl⟩
    · intro n
      obtain ⟨s, hs, hl⟩ := ((hInv n).2.2 i).level_nonempty n
      exact ⟨s, ⟨n, hs, hl⟩, hl⟩
    · intro n s hs hl t ht
      have hsn : s ∈ SS' n i := hinS i s n hs hl
      have hsn1 : s ∈ SS' (n + 1) i := hfront n (n + 1) (by omega) i s hsn hl
      have hl1 : s.length = aa (n + 1) n := by
        rw [(hstep n).1 n le_rfl]; exact hl
      obtain ⟨q, ⟨hq, hql, htq⟩, huniq⟩ := ((hInv (n + 1)).2.2 i).succ n s hsn1 hl1 t ht
      refine ⟨q, ⟨⟨n + 1, hq, hql⟩, hql, htq⟩, ?_⟩
      rintro q' ⟨hq', hql', htq'⟩
      exact huniq q' ⟨hinS i q' (n + 1) hq' hql', hql', htq'⟩
    · rintro s ⟨m, hm, hl⟩ k hk
      have hkm : k < m := hA.lt_iff_lt.1 (by rw [hl] at hk; exact hk)
      have hk' : aa m k = A k := hagr k m hkm.le
      obtain ⟨p, hp, hpl, hps⟩ := ((hInv m).2.2 i).closed s hm k (by rw [hk']; exact hk)
      rw [hk'] at hpl
      exact ⟨p, ⟨k, hnest k m hkm.le i hp, hpl⟩, hpl, hps⟩
  refine ⟨Sinf, A, hA, (hInv 0).2.1, hstrong, ?_⟩
  intro t ht n htn x hx σ hσ
  have hxn : ∀ i, x i ∈ SS' n i := fun i => hinS i _ n (hx i).1 (hx i).2
  have hxn1 : ∀ i, x i ∈ SS' (n + 1) i := fun i => hfront n (n + 1) (by omega) i _ (hxn i) (hx i).2
  obtain ⟨j, hj⟩ := (hstep n).2.2 t ht htn σ (fun i => by
    refine ⟨(hσ i).1, ?_, ?_⟩
    · rw [immSucc_length (hT i) (hσ i), (hx i).2]
    · have : x i = (σ i).take (A n) := by
        rw [← (hx i).2]; exact List.prefix_iff_eq_take.1 (hσ i).2.1.1
      rw [← this]; exact hxn1 i)
  refine ⟨j, fun y hy hab => hj y ?_ hab⟩
  obtain ⟨n', hn'⟩ := hy
  refine ⟨n', fun i => ⟨?_, (hn' i).2⟩⟩
  obtain ⟨m, hm, hl⟩ := (hn' i).1
  have hlen : (σ i).length ≤ (y i).length := (hab i).length_le
  rw [immSucc_length (hT i) (hσ i), (hx i).2, hl] at hlen
  have hnm : n < m := hA.lt_iff_lt.1 (by omega)
  exact hnest (n + 1) m hnm i hm

end Fusion

end TuriMath.HalpernLauchli.Lemmas
