import Theorems.HalpernLauchli.Lemmas.DStoSS

/-!
# Halpern–Läuchli, Lemma 5b: strong-subtree plumbing

Infrastructure for the fusion (5c) and the final construction (5d); nothing here is new
mathematics, it is the bookkeeping Unger's Claims 5–6 leave implicit.

* `StrongIdx T S a`: `IsStrongSubtree T S (Set.range a)` in indexed form (`a` strictly increasing,
  the enumeration of the level set); `strongIdx_iff`.
* **Pre-thinning** (`exists_strongIdx`, `exists_strongSubtree`): every FS tree has a strong
  subtree with any prescribed infinite level set `A ∋ 0`, rooted at `[]`; more generally rooted
  at any `x ∈ T` with `|x| = min A`, inside the cone of `x`.
* **Transitivity** (`StrongIdx.trans`): a strong subtree of a strong subtree is strong.
* **FS recoding** (`ResX`, `isFSTree_resX`, `decode_strongIdx`): the cone of a strong subtree `S`
  above a node `x ∈ S` is recoded as an FS tree (as `Res` in `SDtoDS.lean`, with `ℓ = a`, the
  enumeration of the level set, here starting at `|x|`); strong subtrees of the recoding decode
  to strong subtrees of `S`.
* **Cone translation** (`ss_cone`): `SS d` applied inside the cones above a tuple `x̄` of a common
  level of strong subtrees `Sᵢ` of `Tᵢ`; the result is a strong subtree of the `Tᵢ` inside the
  cones of `Sᵢ`, monochromatic on the level product.
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

/-! ## Indexed strong subtrees -/

/-- `IsStrongSubtree T S (Set.range a)`, with the level set enumerated by `a`. -/
structure StrongIdx (T S : Set (List ℕ)) (a : ℕ → ℕ) : Prop where
  subset : S ⊆ T
  level_mem : ∀ s ∈ S, ∃ n, s.length = a n
  level_nonempty : ∀ n, ∃ s ∈ S, s.length = a n
  succ : ∀ n, ∀ s ∈ S, s.length = a n → ∀ t, IsImmSucc T s t →
    ∃! q, q ∈ S ∧ q.length = a (n + 1) ∧ t <+: q
  closed : ∀ s ∈ S, ∀ n, a n < s.length → ∃ p ∈ S, p.length = a n ∧ p <+: s

theorem strongIdx_iff {T S : Set (List ℕ)} {a : ℕ → ℕ} (ha : StrictMono a) :
    IsStrongSubtree T S (Set.range a) ↔ StrongIdx T S a := by
  constructor
  · intro h
    refine ⟨h.subset, fun s hs => by obtain ⟨n, hn⟩ := h.level_mem s hs; exact ⟨n, hn.symm⟩,
      fun n => h.level_nonempty _ ⟨n, rfl⟩,
      fun n s hs hl t ht => ?_, fun s hs n hn => h.closed s hs _ ⟨n, rfl⟩ hn⟩
    refine h.succ (a n) (a (n + 1)) ⟨n, rfl⟩ ⟨n + 1, rfl⟩ (ha (Nat.lt_add_one n)) ?_ s hs hl t ht
    rintro k ⟨j, rfl⟩ hk
    exact ha.monotone (ha.lt_iff_lt.1 hk)
  · intro h
    refine ⟨h.subset, fun s hs => ?_, fun n hn => ?_, fun m n hm hn hmn hcons s hs hl t ht => ?_,
      fun s hs m hm hlt => ?_⟩
    · obtain ⟨n, hn⟩ := h.level_mem s hs; exact ⟨n, hn.symm⟩
    · obtain ⟨j, rfl⟩ := hn
      exact h.level_nonempty j
    · obtain ⟨i, rfl⟩ := hm
      obtain ⟨j, rfl⟩ := hn
      have hij := ha.lt_iff_lt.1 hmn
      have := ha.le_iff_le.1 (hcons _ ⟨i + 1, rfl⟩ (ha (Nat.lt_add_one i)))
      have hj : j = i + 1 := by omega
      subst hj
      exact h.succ i s hs hl t ht
    · obtain ⟨n, rfl⟩ := hm
      exact h.closed s hs n hlt

/-! ## Pre-thinning -/

section Thin

variable {T : Set (List ℕ)} {x : List ℕ} {a : ℕ → ℕ}

/-- A choice of canonical extension of a node of `T` to a prescribed level. -/
theorem exists_ext_fun (hT : IsFSTree T) : ∃ E : List ℕ → ℕ → List ℕ,
    ∀ t ∈ T, ∀ l, t.length ≤ l → E t l ∈ T ∧ (E t l).length = l ∧ t <+: E t l := by
  have : ∀ t l, ∃ y, t ∈ T → t.length ≤ l → y ∈ T ∧ y.length = l ∧ t <+: y := by
    intro t l
    by_cases h : t ∈ T ∧ t.length ≤ l
    · obtain ⟨y, hy, hty⟩ := exists_level_ext hT h.1 h.2
      exact ⟨y, fun _ _ => ⟨hy.1, hy.2, hty⟩⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose E hE using this
  exact ⟨E, fun t ht l hl => hE t l ht hl⟩

/-- The `n`-th level of the thinned tree. -/
def thinLv (T : Set (List ℕ)) (E : List ℕ → ℕ → List ℕ) (x : List ℕ) (a : ℕ → ℕ) :
    ℕ → Set (List ℕ)
  | 0 => {x}
  | n + 1 => {q | ∃ s ∈ thinLv T E x a n, ∃ t, IsImmSucc T s t ∧ q = E t (a (n + 1))}

theorem prefix_eq_of_length {l p q : List ℕ} (h1 : p <+: l) (h2 : q <+: l)
    (h : p.length = q.length) : p = q :=
  (List.prefix_of_prefix_length_le h1 h2 h.le).eq_of_length h

/-- **Pre-thinning.** Every FS tree `T` has, above any `x ∈ T` of height `a 0`, a strong subtree
with level set `range a`, rooted at `x` (every node lies above `x`). -/
theorem exists_strongIdx (hT : IsFSTree T) (hx : x ∈ T) (ha : StrictMono a)
    (h0 : a 0 = x.length) :
    ∃ S, StrongIdx T S a ∧ x ∈ S ∧ ∀ s ∈ S, x <+: s := by
  obtain ⟨E, hE⟩ := exists_ext_fun hT
  let Lv := thinLv T E x a
  have P : ∀ n, ∀ s ∈ Lv n, s ∈ T ∧ s.length = a n ∧ x <+: s := by
    intro n
    induction n with
    | zero =>
      rintro s (rfl : s = x)
      exact ⟨hx, h0.symm, List.prefix_refl _⟩
    | succ n ih =>
      rintro q ⟨s, hs, t, ht, rfl⟩
      obtain ⟨hsT, hsl, hxs⟩ := ih s hs
      have htl := immSucc_length hT ht
      have hle : t.length ≤ a (n + 1) := by
        have := ha (Nat.lt_add_one n); omega
      obtain ⟨h1, h2, h3⟩ := hE t ht.1 _ hle
      exact ⟨h1, h2, hxs.trans (ht.2.1.1.trans h3)⟩
  have Q : ∀ n, (Lv n).Nonempty := by
    intro n
    induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := exists_immSucc hT (P n s hs).1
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
      have hsq : s <+: E t (a (n + 1)) := by
        have htl := immSucc_length hT ht
        have hle : t.length ≤ a (n + 1) := by
          have := ha (Nat.lt_add_one n); have := (P n s hs).2.1; omega
        exact ht.2.1.1.trans (hE t ht.1 _ hle).2.2
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · obtain ⟨p, hp, hps⟩ := ih s hs i (by omega)
        exact ⟨p, hp, hps.trans hsq⟩
      · obtain rfl : i = n + 1 := by omega
        exact ⟨_, ⟨s, hs, t, ht, rfl⟩, List.prefix_refl _⟩
  have idx : ∀ {n j} {s : List ℕ}, s ∈ Lv n → s.length = a j → n = j := by
    intro n j s hs hl
    exact ha.injective ((P n s hs).2.1.symm.trans hl)
  refine ⟨⋃ n, Lv n, ⟨?_, ?_, ?_, ?_, ?_⟩, Set.mem_iUnion.2 ⟨0, rfl⟩, ?_⟩
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact (P n s hn).1
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact ⟨n, (P n s hn).2.1⟩
  · intro n
    obtain ⟨s, hs⟩ := Q n
    exact ⟨s, Set.mem_iUnion.2 ⟨n, hs⟩, (P n s hs).2.1⟩
  · intro n s hs hl t ht
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hs
    obtain rfl : m = n := idx hm hl
    have htl := immSucc_length hT ht
    have hle : t.length ≤ a (m + 1) := by
      have := ha (Nat.lt_add_one m); omega
    obtain ⟨h1, h2, h3⟩ := hE t ht.1 _ hle
    refine ⟨E t (a (m + 1)), ⟨Set.mem_iUnion.2 ⟨m + 1, s, hm, t, ht, rfl⟩, h2, h3⟩, ?_⟩
    rintro q' ⟨hq', hql, htq⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq'
    obtain rfl : j = m + 1 := idx hj hql
    obtain ⟨s', hs', t', ht', rfl⟩ := hj
    have htl' := immSucc_length hT ht'
    have hle' : t'.length ≤ a (m + 1) := by
      have := ha (Nat.lt_add_one m); have := (P m s' hs').2.1; omega
    have : t = t' := prefix_eq_of_length htq (hE t' ht'.1 _ hle').2.2
      (by rw [htl, htl', hl, (P m s' hs').2.1])
    rw [this]
  · intro s hs n hn
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hs
    have hnm : n ≤ m := by
      have := (P m s hm).2.1
      rw [this] at hn
      exact (ha.lt_iff_lt.1 hn).le
    obtain ⟨p, hp, hps⟩ := R m s hm n hnm
    exact ⟨p, Set.mem_iUnion.2 ⟨n, hp⟩, (P n p hp).2.1, hps⟩
  · intro s hs
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact (P n s hn).2.2

/-- Pre-thinning with a prescribed level set: every FS tree has a rooted strong subtree with level
set `A`, for any infinite `A ∋ 0`. -/
theorem exists_strongSubtree (hT : IsFSTree T) {A : Set ℕ} (hA : A.Infinite) (h0 : 0 ∈ A) :
    ∃ S, IsStrongSubtree T S A ∧ [] ∈ S ∧ ∀ s ∈ S, [] <+: s := by
  have hmono : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono (p := (· ∈ A)) hA
  have hnth0 : Nat.nth (· ∈ A) 0 = 0 := Nat.nth_zero_of_zero (p := (· ∈ A)) h0
  obtain ⟨S, hS, hroot, hall⟩ := exists_strongIdx hT hT.root hmono (by rw [hnth0]; rfl)
  refine ⟨S, ?_, hroot, hall⟩
  have := (strongIdx_iff hmono).2 hS
  rwa [Nat.range_nth_of_infinite (p := (· ∈ A)) hA] at this

end Thin

/-! ## Transitivity and cones -/

section Trans

variable {T S D : Set (List ℕ)} {a c : ℕ → ℕ}

theorem strictPrefix_of {p q : List ℕ} (h : p <+: q) (hl : p.length < q.length) :
    StrictPrefix p q := ⟨h, fun e => by rw [e] at hl; exact lt_irrefl _ hl⟩

theorem lt_of_strictPrefix {p q : List ℕ} (h : StrictPrefix p q) : p.length < q.length :=
  h.1.length_le.lt_of_ne fun e => h.2 (h.1.eq_of_length e)

/-- Immediate `S`-successors of a node on level `a n` sit on level `a (n+1)`. -/
theorem StrongIdx.immSucc_len (ha : StrictMono a) (hS : StrongIdx T S a) {s t : List ℕ} {n : ℕ}
    (hsl : s.length = a n) (h : IsImmSucc S s t) : t.length = a (n + 1) := by
  obtain ⟨htS, hst, hno⟩ := h
  obtain ⟨j, hj⟩ := hS.level_mem t htS
  have h1 : n < j := ha.lt_iff_lt.1 (by rw [← hsl, ← hj]; exact lt_of_strictPrefix hst)
  by_contra hne
  have h2 : n + 1 < j := by
    rcases Nat.lt_or_ge (n + 1) j with h | h
    · exact h
    · exfalso; apply hne; rw [hj]; congr 1; omega
  have hlt : a (n + 1) < t.length := by rw [hj]; exact ha h2
  obtain ⟨p, hpS, hpl, hpt⟩ := hS.closed t htS (n + 1) hlt
  apply hno
  have hlp : s.length < p.length := by rw [hsl, hpl]; exact ha (Nat.lt_add_one n)
  exact ⟨p, hpS, strictPrefix_of (List.prefix_of_prefix_length_le hst.1 hpt hlp.le) hlp,
    strictPrefix_of hpt (by rw [hpl]; exact hlt)⟩

/-- **Transitivity.** A strong subtree `D` (level set `range c ⊆ range a`) of a strong subtree
`S` (level set `range a`) of an FS tree `T` is a strong subtree of `T`. -/
theorem StrongIdx.trans (hT : IsFSTree T) (ha : StrictMono a) (hc : StrictMono c)
    (hca : ∀ k, ∃ n, c k = a n) (hS : StrongIdx T S a) (hD : StrongIdx S D c) :
    StrongIdx T D c := by
  refine ⟨fun s hs => hS.subset (hD.subset hs), hD.level_mem, hD.level_nonempty,
    fun k s hs hl t ht => ?_, hD.closed⟩
  have hsS := hD.subset hs
  obtain ⟨n, hn⟩ := hca k
  have hsn : s.length = a n := hl.trans hn
  have htl := immSucc_length hT ht
  obtain ⟨q1, ⟨hq1S, hq1l, htq1⟩, hq1u⟩ := hS.succ n s hsS hsn t ht
  have himm : IsImmSucc S s q1 := by
    refine ⟨hq1S, strictPrefix_of (ht.2.1.1.trans htq1) (by rw [hsn, hq1l]; exact ha (Nat.lt_add_one n)), ?_⟩
    rintro ⟨r, hrS, h1, h2⟩
    obtain ⟨j, hj⟩ := hS.level_mem r hrS
    have a1 := lt_of_strictPrefix h1
    have a2 := lt_of_strictPrefix h2
    rw [hsn, hj] at a1
    rw [hj, hq1l] at a2
    have := ha.lt_iff_lt.1 a1
    have := ha.lt_iff_lt.1 a2
    omega
  obtain ⟨q, ⟨hqD, hql, hq1q⟩, hqu⟩ := hD.succ k s hs hl q1 himm
  refine ⟨q, ⟨hqD, hql, htq1.trans hq1q⟩, ?_⟩
  rintro q' ⟨hq'D, hq'l, htq'⟩
  have hq'S := hD.subset hq'D
  refine hqu q' ⟨hq'D, hq'l, ?_⟩
  -- `q1 ⊑ q'`
  obtain ⟨j, hj⟩ := hca (k + 1)
  have hlt : a n < a j := by rw [← hn, ← hj]; exact hc (Nat.lt_add_one k)
  have hnj : n + 1 ≤ j := ha.lt_iff_lt.1 hlt
  have hq'j : q'.length = a j := hq'l.trans hj
  have hp : ∃ p ∈ S, p.length = a (n + 1) ∧ p <+: q' := by
    rcases Nat.lt_or_ge (n + 1) j with h | h
    · exact hS.closed q' hq'S (n + 1) (by rw [hq'j]; exact ha h)
    · obtain rfl : j = n + 1 := by omega
      exact ⟨q', hq'S, hq'j, List.prefix_refl _⟩
  obtain ⟨p, hpS, hpl, hpq⟩ := hp
  have htp : t <+: p := List.prefix_of_prefix_length_le htq' hpq (by have := ha (Nat.lt_add_one n); rw [hpl, htl, hsn]; omega)
  have : p = q1 := hq1u p ⟨hpS, hpl, htp⟩
  rw [← this]; exact hpq

/-- The cone of `S` above `x ∈ S` is a strong subtree of `T` with the level set shifted to start
at `|x|`. -/
theorem StrongIdx.cone (hT : IsFSTree T) (ha : StrictMono a) (hS : StrongIdx T S a)
    {x : List ℕ} (hx : x ∈ S) {m : ℕ} (hxl : x.length = a m) :
    StrongIdx T (Cone S x) (fun n => a (m + n)) := by
  refine ⟨fun s hs => hS.subset hs.1, fun s hs => ?_, fun n => ?_, fun n s hs hl t ht => ?_,
    fun s hs n hn => ?_⟩
  · obtain ⟨j, hj⟩ := hS.level_mem s hs.1
    have hmj : m ≤ j := by
      have := hs.2.length_le
      rw [hxl, hj] at this
      exact ha.le_iff_le.1 this
    exact ⟨j - m, by rw [hj]; congr 1; omega⟩
  · induction n with
    | zero => exact ⟨x, ⟨hx, List.prefix_refl _⟩, by simpa using hxl⟩
    | succ n ih =>
      obtain ⟨s, hs, hl⟩ := ih
      obtain ⟨t, ht⟩ := exists_immSucc hT (hS.subset hs.1)
      obtain ⟨q, ⟨hqS, hql, htq⟩, -⟩ := hS.succ (m + n) s hs.1 hl t ht
      exact ⟨q, ⟨hqS, hs.2.trans (ht.2.1.1.trans htq)⟩, hql⟩
  · obtain ⟨q, ⟨hqS, hql, htq⟩, hu⟩ := hS.succ (m + n) s hs.1 hl t ht
    refine ⟨q, ⟨⟨hqS, hs.2.trans (ht.2.1.1.trans htq)⟩, hql, htq⟩, ?_⟩
    rintro q' ⟨hq', hq'l, htq'⟩
    exact hu q' ⟨hq'.1, hq'l, htq'⟩
  · obtain ⟨p, hpS, hpl, hps⟩ := hS.closed s hs.1 (m + n) hn
    refine ⟨p, ⟨hpS, List.prefix_of_prefix_length_le hs.2 hps ?_⟩, hpl, hps⟩
    rw [hxl, hpl]; exact ha.monotone (Nat.le_add_right _ _)

end Trans

/-! ## FS recoding of the cone of a strong subtree -/

section Recode

variable {T S : Set (List ℕ)} {x : List ℕ} {a : ℕ → ℕ}

/-- The cone of `S` above `x`, restricted to the levels `a n` and re-coded as a tree of
`List ℕ` (`phi` as in `SDtoDS.lean`, here with `a 0 = |x|`). -/
def ResX (a : ℕ → ℕ) (x : List ℕ) (S : Set (List ℕ)) : Set (List ℕ) :=
  {u | ∃ n s, s ∈ S ∧ x <+: s ∧ s.length = a n ∧ u = phi a n s}

/-- Decoding: the root `[]` decodes to `x`, otherwise decode the last entry. -/
def psiX (x u : List ℕ) : List ℕ := if u = [] then x else psi u

theorem psiX_phi (h0 : a 0 = x.length) {n : ℕ} {s : List ℕ} (hs : s.length = a n)
    (hxs : x <+: s) : psiX x (phi a n s) = s := by
  cases n with
  | zero =>
    have : phi a 0 s = [] := by simp [phi]
    rw [this]
    simp only [psiX, ↓reduceIte]
    exact hxs.eq_of_length (by rw [hs, h0])
  | succ k =>
    rw [phi_succ]
    have e1 : psiX x (phi a k s ++ [Encodable.encode (s.take (a (k + 1)))]) =
        psi (phi a k s ++ [Encodable.encode (s.take (a (k + 1)))]) := by simp [psiX]
    rw [e1]
    simp only [psi, List.append_eq_nil_iff, List.cons_ne_self, and_false, ↓reduceDIte,
      List.getLast_append_singleton, Encodable.encodek, Option.getD_some]
    exact List.take_of_length_le (le_of_eq hs)

theorem phi_injX (h0 : a 0 = x.length) {n : ℕ} {s s' : List ℕ} (hs : s.length = a n)
    (hs' : s'.length = a n) (hxs : x <+: s) (hxs' : x <+: s') (h : phi a n s = phi a n s') :
    s = s' := by
  rw [← psiX_phi h0 hs hxs, h, psiX_phi h0 hs' hxs']

theorem phi_prefix_iffX (hmono : Monotone a) (h0 : a 0 = x.length) {m n : ℕ} (hmn : m ≤ n)
    {s s' : List ℕ} (hs : s.length = a n) (hxs : x <+: s) (hs' : s'.length = a m)
    (hxs' : x <+: s') : phi a m s' <+: phi a n s ↔ s' <+: s := by
  have hlen : (s.take (a m)).length = a m := by
    rw [List.length_take, hs]; exact min_eq_left (hmono hmn)
  have hx' : x <+: s.take (a m) :=
    List.prefix_of_prefix_length_le hxs (List.take_prefix _ _) (by rw [hlen, ← h0]; exact hmono (Nat.zero_le _))
  constructor
  · intro h
    have e := List.prefix_iff_eq_take.1 h
    rw [phi_length, phi_take a hmn, phi_take_eq a hmono m s] at e
    have := phi_injX h0 hs' hlen hxs' hx' e
    rw [this]; exact List.take_prefix _ _
  · intro h
    have e := List.prefix_iff_eq_take.1 h
    rw [hs'] at e
    rw [e, ← phi_take_eq a hmono m s, ← phi_take a hmn s]
    exact List.take_prefix _ _

theorem StrongIdx.take_mem (ha : StrictMono a) (hS : StrongIdx T S a) {s : List ℕ} (hs : s ∈ S)
    {n m : ℕ} (hl : s.length = a n) (hm : m ≤ n) : s.take (a m) ∈ S := by
  rcases hm.lt_or_eq with h | h
  · obtain ⟨p, hpS, hpl, hps⟩ := hS.closed s hs m (by rw [hl]; exact ha h)
    have : p = s.take (a m) := by rw [List.prefix_iff_eq_take.1 hps, hpl]
    rw [← this]; exact hpS
  · subst h
    rwa [List.take_of_length_le (le_of_eq hl)]

theorem isFSTree_resX (hT : IsFSTree T) (ha : StrictMono a) (hS : StrongIdx T S a) (hx : x ∈ S)
    (h0 : a 0 = x.length) : IsFSTree (ResX a x S) where
  root := ⟨0, x, hx, List.prefix_refl _, h0.symm, by simp [phi]⟩
  prefix_closed := by
    rintro u ⟨n, s, hs, hxs, hl, rfl⟩ v hv
    have hvl : v.length ≤ n := by simpa [phi_length] using hv.length_le
    have e := List.prefix_iff_eq_take.1 hv
    rw [phi_take a hvl, phi_take_eq a ha.monotone v.length s] at e
    have hlen : (s.take (a v.length)).length = a v.length := by
      rw [List.length_take, hl]; exact min_eq_left (ha.monotone hvl)
    refine ⟨v.length, s.take (a v.length), hS.take_mem ha hs hl hvl,
      List.prefix_of_prefix_length_le hxs (List.take_prefix _ _) ?_, hlen, ?_⟩
    · rw [hlen, ← h0]; exact ha.monotone (Nat.zero_le _)
    · exact e
  no_max := by
    rintro u ⟨n, s, hs, hxs, hl, rfl⟩
    obtain ⟨t, ht⟩ := exists_immSucc hT (hS.subset hs)
    obtain ⟨q, ⟨hqS, hql, htq⟩, -⟩ := hS.succ n s hs hl t ht
    have hsq : s <+: q := ht.2.1.1.trans htq
    refine ⟨Encodable.encode (q.take (a (n + 1))), n + 1, q, hqS, hxs.trans hsq, hql, ?_⟩
    have : q.take (a n) = s := by rw [← hl]; exact (List.prefix_iff_eq_take.1 hsq).symm
    rw [phi_succ, phi_take_eq a ha.monotone n q, this]
  fin_split := by
    rintro u ⟨n, s, hs, hxs, hl, rfl⟩
    refine ((tLevel_finite hT (a (n + 1))).image Encodable.encode).subset ?_
    rintro b ⟨m, s', hs', hxs', hl', heq⟩
    have hm : n + 1 = m := by simpa [phi_length] using congrArg List.length heq
    subst hm
    rw [phi_succ] at heq
    have := (List.append_inj heq (by simp [phi_length])).1
    have h2 := (List.append_inj heq (by simp [phi_length])).2
    have hb : b = Encodable.encode (s'.take (a (n + 1))) := by simpa using h2
    rw [List.take_of_length_le (le_of_eq hl')] at hb
    exact ⟨s', ⟨hS.subset hs', hl'⟩, hb.symm⟩

theorem resX_psi (h0 : a 0 = x.length) {u : List ℕ} (hu : u ∈ ResX a x S) :
    psiX x u ∈ S ∧ x <+: psiX x u ∧ (psiX x u).length = a u.length ∧
      u = phi a u.length (psiX x u) := by
  obtain ⟨n, s, hs, hxs, hl, rfl⟩ := hu
  rw [phi_length, psiX_phi h0 hl hxs]
  exact ⟨hs, hxs, hl, rfl⟩

/-- **Decoding.** A strong subtree `R` (level set `range b`) of the recoded cone decodes to a
strong subtree of `S` with level set `range (a ∘ b)`. -/
theorem decode_strongIdx (ha : StrictMono a) (hS : StrongIdx T S a)
    (h0 : a 0 = x.length) {R : Set (List ℕ)} {b : ℕ → ℕ} (hb : StrictMono b)
    (hR : StrongIdx (ResX a x S) R b) :
    StrongIdx S (psiX x '' R) (fun k => a (b k)) := by
  have F : ∀ {u}, u ∈ R → _ := fun {u} hu => resX_psi (S := S) h0 (hR.subset hu)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (F hu).1
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨k, hk⟩ := hR.level_mem u hu
    exact ⟨k, by rw [(F hu).2.2.1, hk]⟩
  · intro k
    obtain ⟨u, hu, hl⟩ := hR.level_nonempty k
    exact ⟨psiX x u, ⟨u, hu, rfl⟩, by rw [(F hu).2.2.1, hl]⟩
  · rintro k _ ⟨u, hu, rfl⟩ hl t ht
    obtain ⟨hsS, hxs, hsl, hphi⟩ := F hu
    have hulen : u.length = b k := ha.injective (hsl.symm.trans hl)
    rw [hulen] at hphi
    have htl : t.length = a (b k + 1) := hS.immSucc_len ha hl ht
    have xt : x <+: t := hxs.trans ht.2.1.1
    have hv : IsImmSucc (ResX a x S) u (phi a (b k + 1) t) := by
      refine ⟨⟨b k + 1, t, ht.1, xt, htl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hphi]
        exact (phi_prefix_iffX ha.monotone h0 (Nat.le_succ _) htl xt hl hxs).2 ht.2.1.1
      · intro e
        have := congrArg List.length e
        rw [hulen, phi_length] at this
        omega
      · rintro ⟨r, -, h1, h2⟩
        have l1 := lt_of_strictPrefix h1
        have l2 := lt_of_strictPrefix h2
        rw [hulen] at l1
        rw [phi_length] at l2
        omega
    obtain ⟨q', ⟨hq'R, hq'l, hvq'⟩, hq'u⟩ := hR.succ k u hu hulen _ hv
    obtain ⟨hq'S, hxq', hq'sl, hq'phi⟩ := F hq'R
    rw [hq'l] at hq'phi
    refine ⟨psiX x q', ⟨⟨q', hq'R, rfl⟩, by rw [hq'sl, hq'l], ?_⟩, ?_⟩
    · have h2 : phi a (b k + 1) t <+: phi a (b (k + 1)) (psiX x q') := by
        rw [← hq'phi]; exact hvq'
      exact (phi_prefix_iffX ha.monotone h0 (hb (Nat.lt_add_one k)) (by rw [hq'sl, hq'l]) hxq' htl xt).1 h2
    · rintro q2 ⟨⟨u2, hu2, rfl⟩, hq2l, htq2⟩
      obtain ⟨hu2S, hxu2, hu2sl, hu2phi⟩ := F hu2
      have hu2l : u2.length = b (k + 1) := ha.injective (hu2sl.symm.trans hq2l)
      rw [hu2l] at hu2phi
      have hvu2 : phi a (b k + 1) t <+: u2 := by
        rw [hu2phi]
        exact (phi_prefix_iffX ha.monotone h0 (hb (Nat.lt_add_one k)) (by rw [hu2sl, hu2l]) hxu2
          htl xt).2 htq2
      rw [hq'u u2 ⟨hu2, hu2l, hvu2⟩]
  · rintro _ ⟨u, hu, rfl⟩ k hn
    obtain ⟨hsS, hxs, hsl, hphi⟩ := F hu
    have hlt : b k < u.length := ha.lt_iff_lt.1 (by rw [← hsl]; exact hn)
    obtain ⟨p', hp'R, hp'l, hp'u⟩ := hR.closed u hu k hlt
    obtain ⟨hpS, hxp, hpsl, hpphi⟩ := F hp'R
    refine ⟨psiX x p', ⟨p', hp'R, rfl⟩, by rw [hpsl, hp'l], ?_⟩
    have h2 : phi a p'.length (psiX x p') <+: phi a u.length (psiX x u) := by
      rw [← hpphi, ← hphi]; exact hp'u
    exact (phi_prefix_iffX ha.monotone h0 (by rw [hp'l] at *; exact hlt.le) hsl hxs hpsl hxp).1 h2

end Recode

/-! ## `SS_d` inside cones -/

section ConeSS

/-- An FS tree is a strong subtree of itself, with level set `ℕ`. -/
theorem strongIdx_self {T : Set (List ℕ)} (hT : IsFSTree T) : StrongIdx T T id := by
  refine ⟨subset_rfl, fun s _ => ⟨s.length, rfl⟩, fun n => ?_, fun n s hs hl t ht => ?_,
    fun s hs n hn => ?_⟩
  · obtain ⟨y, hy, -⟩ := exists_level_ext hT hT.root (l := n) (Nat.zero_le _)
    exact ⟨y, hy.1, hy.2⟩
  · have htl := immSucc_length hT ht
    refine ⟨t, ⟨ht.1, by simpa [hl] using htl, List.prefix_refl _⟩, ?_⟩
    rintro q ⟨-, hql, htq⟩
    exact (htq.eq_of_length (by rw [htl, hql, hl]; rfl)).symm
  · refine ⟨s.take n, hT.prefix_closed s hs _ (List.take_prefix _ _), ?_, List.take_prefix _ _⟩
    simp only [id] at hn ⊢
    rw [List.length_take]; omega

variable {d r : ℕ} {T S : Fin d → Set (List ℕ)} {a : ℕ → ℕ}

/-- **`SS_d` inside a cone.** Let `Sᵢ` be strong subtrees of the FS trees `Tᵢ` with level set
`range a`, and `x̄` a tuple with `xᵢ ∈ Sᵢ` all on the level `a 0`. Then `SS_d` (for any
colouring) gives, *inside the cones of `Sᵢ` above `xᵢ`*, strong subtrees `Rᵢ` of the `Tᵢ` with the
common level set `range (a ∘ b)` ⊆ `range a`, monochromatic on the level product.

To work above a node on level `a m`, apply this to `Cone Sᵢ xᵢ` and the shifted `fun n => a (m + n)`
(`StrongIdx.cone`). The `Rᵢ` need not contain `xᵢ` itself: their first level lies above level `a 0`
in general. -/
theorem ss_cone (hSS : SS d) (hT : ∀ i, IsFSTree (T i)) (ha : StrictMono a)
    (hS : ∀ i, StrongIdx (T i) (S i) a) {x : Fin d → List ℕ} (hx : ∀ i, x i ∈ S i)
    (hxl : ∀ i, (x i).length = a 0) (c : (Fin d → List ℕ) → Fin r) :
    ∃ (R : Fin d → Set (List ℕ)) (b : ℕ → ℕ), StrictMono b ∧
      (∀ i, StrongIdx (T i) (R i) (fun k => a (b k))) ∧
      (∀ i, ∀ y ∈ R i, y ∈ S i ∧ x i <+: y) ∧
      ∃ j : Fin r, ∀ y ∈ LevProd R, c y = j := by
  have hW : ∀ i, IsFSTree (ResX a (x i) (S i)) := fun i =>
    isFSTree_resX (hT i) ha (hS i) (hx i) (hxl i).symm
  obtain ⟨R', B, hB, hR', j, hj⟩ := hSS r (fun i => ResX a (x i) (S i)) hW
    (fun y => c fun i => psiX (x i) (y i))
  have hbm : StrictMono (Nat.nth (· ∈ B)) := Nat.nth_strictMono (p := (· ∈ B)) hB
  have hrange : Set.range (Nat.nth (· ∈ B)) = B := Nat.range_nth_of_infinite (p := (· ∈ B)) hB
  set b := Nat.nth (· ∈ B) with hbdef
  have hR'' : ∀ i, StrongIdx (ResX a (x i) (S i)) (R' i) b := fun i =>
    (strongIdx_iff hbm).1 (by rw [hrange]; exact hR' i)
  have hF : ∀ i, ∀ u ∈ R' i, _ := fun i u hu =>
    resX_psi (S := S i) (hxl i).symm ((hR'' i).subset hu)
  refine ⟨fun i => psiX (x i) '' R' i, b, hbm, fun i => ?_, ?_, j, ?_⟩
  · exact StrongIdx.trans (hT i) ha (ha.comp hbm) (fun k => ⟨b k, rfl⟩) (hS i)
      (decode_strongIdx ha (hS i) (hxl i).symm hbm (hR'' i))
  · rintro i _ ⟨u, hu, rfl⟩
    exact ⟨(hF i u hu).1, (hF i u hu).2.1⟩
  · rintro y ⟨n, hy⟩
    have hy' : ∀ i, ∃ u ∈ R' i, psiX (x i) u = y i := fun i => (hy i).1
    choose u hu huy using hy'
    have hul : ∀ i, a (u i).length = n := fun i => by
      rw [← (hF i (u i) (hu i)).2.2.1, huy i]; exact (hy i).2
    have hk : ∃ k, ∀ i, (u i).length = k := by
      by_cases h : ∃ m, a m = n
      · obtain ⟨m, hm⟩ := h
        exact ⟨m, fun i => ha.injective ((hul i).trans hm.symm)⟩
      · exact ⟨0, fun i => absurd ⟨_, hul i⟩ h⟩
    obtain ⟨k, hk⟩ := hk
    have hyeq : y = fun i => psiX (x i) (u i) := funext fun i => (huy i).symm
    rw [hyeq]
    exact hj u ⟨k, fun i => ⟨hu i, hk i⟩⟩

/-- `SS_d` inside the cones of the trees themselves, above a tuple `x̄` on a common level `h`. -/
theorem ss_cone_tree (hSS : SS d) (hT : ∀ i, IsFSTree (T i)) {x : Fin d → List ℕ}
    (hx : ∀ i, x i ∈ T i) {h : ℕ} (hxl : ∀ i, (x i).length = h)
    (c : (Fin d → List ℕ) → Fin r) :
    ∃ (R : Fin d → Set (List ℕ)) (b : ℕ → ℕ), StrictMono b ∧
      (∀ i, StrongIdx (T i) (R i) (fun k => h + b k)) ∧
      (∀ i, ∀ y ∈ R i, y ∈ T i ∧ x i <+: y) ∧
      ∃ j : Fin r, ∀ y ∈ LevProd R, c y = j := by
  have hC : ∀ i, StrongIdx (T i) (Cone (T i) (x i)) (fun n => h + n) := fun i =>
    (strongIdx_self (hT i)).cone (hT i) strictMono_id (hx i) (m := h) (hxl i)
  have := ss_cone hSS hT (a := fun n => h + n) (S := fun i => Cone (T i) (x i))
    (fun n m hnm => by simpa using hnm) hC (x := x) (fun i => ⟨hx i, List.prefix_refl _⟩)
    (fun i => by simpa using hxl i) c
  obtain ⟨R, b, hb, hR, hpre, j, hj⟩ := this
  exact ⟨R, b, hb, hR, fun i y hy => ⟨(hpre i y hy).1.1, (hpre i y hy).2⟩, j, hj⟩

/-- **`DS_d` inside a cone.** Same setting as `ss_cone`. `DS_d` gives a tuple `ȳ ∈ ∏ Sᵢ` above `x̄`
such that for every level `a k` there is a monochromatic matrix that is `a k`-`ȳ`-dense in the
`Sᵢ` (`IsDense` with the strong subtrees as the ambient sets: their node of length `a k` are their
level `k`). -/
theorem ds_cone (hDS : DS d) (hT : ∀ i, IsFSTree (T i)) (ha : StrictMono a)
    (hS : ∀ i, StrongIdx (T i) (S i) a) {x : Fin d → List ℕ} (hx : ∀ i, x i ∈ S i)
    (hxl : ∀ i, (x i).length = a 0) (c : (Fin d → List ℕ) → Fin r) :
    ∃ y : Fin d → List ℕ, (∀ i, y i ∈ S i ∧ x i <+: y i) ∧
      ∀ k, ∃ X : Fin d → Set (List ℕ), IsDense S y (a k) X ∧ Mono c X := by
  have hW : ∀ i, IsFSTree (ResX a (x i) (S i)) := fun i =>
    isFSTree_resX (hT i) ha (hS i) (hx i) (hxl i).symm
  obtain ⟨y', hy', hk⟩ := hDS r (fun i => ResX a (x i) (S i)) hW
    (fun y => c fun i => psiX (x i) (y i))
  have hF : ∀ i, ∀ u ∈ ResX a (x i) (S i), _ := fun i u hu => resX_psi (S := S i) (hxl i).symm hu
  refine ⟨fun i => psiX (x i) (y' i), fun i => ⟨(hF i _ (hy' i)).1, (hF i _ (hy' i)).2.1⟩, fun k => ?_⟩
  obtain ⟨X', hd, j, hj⟩ := hk k
  refine ⟨fun i => psiX (x i) '' X' i, ⟨fun i s ⟨u, hu, hs⟩ => ?_, ?_⟩, j, ?_⟩
  · rw [← hs]; exact (hF i u (hd.1 i hu)).1
  · intro t ht hab
    have hxy : ∀ i, x i <+: psiX (x i) (y' i) := fun i => (hF i _ (hy' i)).2.1
    have hxt : ∀ i, x i <+: t i := fun i => (hxy i).trans (hab i)
    have ht' : ∀ i, phi a k (t i) ∈ TLevel (ResX a (x i) (S i)) k := fun i =>
      ⟨⟨k, t i, (ht i).1, hxt i, (ht i).2, rfl⟩, phi_length _ _ _⟩
    have hab' : Above (fun i => phi a k (t i)) y' := by
      intro i
      obtain ⟨-, -, hsl, hphi⟩ := hF i _ (hy' i)
      have hmn : (y' i).length ≤ k := by
        have := (hab i).length_le
        rw [hsl, (ht i).2] at this
        exact ha.le_iff_le.1 this
      have := (phi_prefix_iffX ha.monotone (hxl i).symm hmn (s := t i) (s' := psiX (x i) (y' i))
        (ht i).2 (hxt i) hsl (hxy i)).2 (hab i)
      rw [← hphi] at this
      exact this
    obtain ⟨w', hw'1, hw'2⟩ := hd.2 _ ht' hab'
    refine ⟨fun i => psiX (x i) (w' i), fun i => ⟨w' i, hw'1 i, rfl⟩, fun i => ?_⟩
    obtain ⟨-, hxw, hsl, hphi⟩ := hF i _ (hd.1 i (hw'1 i))
    have hkw : k ≤ (w' i).length := by
      have := (hw'2 i).length_le
      rw [phi_length] at this
      exact this
    have h2 : phi a k (t i) <+: phi a (w' i).length (psiX (x i) (w' i)) := by
      rw [← hphi]; exact hw'2 i
    exact (phi_prefix_iffX ha.monotone (hxl i).symm hkw hsl hxw (ht i).2 (hxt i)).1 h2
  · intro z hz
    choose w hw hwz using hz
    have : z = fun i => psiX (x i) (w i) := funext fun i => (hwz i).symm
    rw [this]; exact hj w hw

/-- `DS_d` inside the cones of the trees themselves, above a tuple `x̄` on a common level. -/
theorem ds_cone_tree (hDS : DS d) (hT : ∀ i, IsFSTree (T i)) {x : Fin d → List ℕ}
    (hx : ∀ i, x i ∈ T i) {h : ℕ} (hxl : ∀ i, (x i).length = h)
    (c : (Fin d → List ℕ) → Fin r) :
    ∃ y : Fin d → List ℕ, (∀ i, y i ∈ T i ∧ x i <+: y i) ∧
      ∀ k, ∃ X : Fin d → Set (List ℕ), IsDense T y k X ∧ Mono c X := by
  have hC : ∀ i, StrongIdx (T i) (Cone (T i) (x i)) (fun n => h + n) := fun i =>
    (strongIdx_self (hT i)).cone (hT i) strictMono_id (hx i) (m := h) (hxl i)
  obtain ⟨y, hy, hk⟩ := ds_cone hDS hT (a := fun n => h + n) (S := fun i => Cone (T i) (x i))
    (fun n m hnm => by simpa using hnm) hC (x := x) (fun i => ⟨hx i, List.prefix_refl _⟩)
    (fun i => by simpa using hxl i) c
  have hdense : ∀ k, ∀ X : Fin d → Set (List ℕ), IsDense (fun i => Cone (T i) (x i)) y k X →
      IsDense T y k X := by
    intro k X hX
    refine ⟨fun i s hs => (hX.1 i hs).1, fun t ht hab => hX.2 t (fun i => ?_) hab⟩
    exact ⟨⟨(ht i).1, (hy i).2.trans (hab i)⟩, (ht i).2⟩
  refine ⟨y, fun i => ⟨(hy i).1.1, (hy i).2⟩, fun k => ?_⟩
  obtain ⟨X, hX, hm⟩ := hk k
  exact ⟨X, isDense_anti hT (by omega) (hdense _ X hX), hm⟩

end ConeSS

end TuriMath.HalpernLauchli.Lemmas
