import Theorems.MillikenTree.Lemmas.Finite

/-!
# Milliken's tree theorem, Lemma 2: the bridge for finite strong subtrees

`StrongIdxN T S n a` (levels given by lengths) is equivalent, for a rooted `S`, to the finite
strong embedding phrased as in statement A/B (levels `SLevel` counted by predecessors in `S`,
immediate successors `IsImmSucc`, "height `n`" = every branch has `n` nodes):
`FinEmbedded S T n f`, see `strongIdxN_iff`. This is the List-model form of A's
`StronglyEmbedded S T n ∧ IsRooted S` (the `SLevel`/`TLevel`/`IsImmSucc` of Halpern–Läuchli's B).
-/

namespace TuriMath.MillikenTree.Lemmas

open TuriMath.HalpernLauchli.B TuriMath.HalpernLauchli.Lemmas

/-- A height-`n` strong embedding of `S` in `T`, as in statement A/B, in the `List ℕ` model:
`S ⊆ T`; the unique-extension clause; `SLevel S k ⊆ TLevel T (f k)` for `k < n`; and `S` is an
`n`-tree (every node on some level `< n`, every node on a level `+1 < n` has something above). -/
structure FinEmbedded (S T : Set (List ℕ)) (n : ℕ) (f : ℕ → ℕ) : Prop where
  subset : S ⊆ T
  succ : ∀ s ∈ S, (∃ q ∈ S, StrictPrefix s q) →
    ∀ t, IsImmSucc T s t → ∃! q, q ∈ T ∧ t <+: q ∧ IsImmSucc S s q
  level : ∀ k < n, SLevel S k ⊆ TLevel T (f k)
  height_lt : ∀ s ∈ S, ∃ k < n, s ∈ SLevel S k
  height_ext : ∀ k, k + 1 < n → ∀ s ∈ SLevel S k, ∃ q ∈ S, StrictPrefix s q

section ListModel

variable {S T : Set (List ℕ)} {n : ℕ}

theorem pred_finite (S : Set (List ℕ)) (s : List ℕ) : {p | p ∈ S ∧ StrictPrefix p s}.Finite := by
  refine ((Set.finite_Iic s.length).image (fun j => s.take j)).subset ?_
  rintro p ⟨-, hp, -⟩
  exact ⟨p.length, hp.length_le, (List.prefix_iff_eq_take.1 hp).symm⟩

theorem strictPrefix_trans {p q r : List ℕ} (h1 : StrictPrefix p q) (h2 : StrictPrefix q r) :
    StrictPrefix p r :=
  strictPrefix_of (h1.1.trans h2.1) ((lt_of_strictPrefix h1).trans (lt_of_strictPrefix h2))

/-- A node on `SLevel S (k+1)` has an `S`-predecessor on `SLevel S k`. -/
theorem exists_pred_sLevel {s : List ℕ} {k : ℕ} (hs : s ∈ SLevel S (k + 1)) :
    ∃ p ∈ SLevel S k, StrictPrefix p s := by
  obtain ⟨hsS, hcard⟩ := hs
  have hfin := pred_finite S s
  have hne : {p | p ∈ S ∧ StrictPrefix p s}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ List.length hfin hne
  have hset : {q | q ∈ S ∧ StrictPrefix q p} = {q | q ∈ S ∧ StrictPrefix q s} \ {p} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hqp⟩
      exact ⟨⟨hq, strictPrefix_trans hqp hp.2⟩, fun h => hqp.2 h⟩
    · rintro ⟨⟨hq, hqs⟩, hne⟩
      have hl := hmax q ⟨hq, hqs⟩
      refine ⟨hq, List.prefix_of_prefix_length_le hqs.1 hp.2.1 hl, hne⟩
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2⟩
  rw [hset, Set.ncard_diff_singleton_of_mem hp]
  omega

/-- An immediate `S`-successor of a node on `SLevel S i` is on `SLevel S (i+1)`. -/
theorem sLevel_of_immSucc {s q : List ℕ} {i : ℕ} (hs : s ∈ SLevel S i) (hq : IsImmSucc S s q) :
    q ∈ SLevel S (i + 1) := by
  refine ⟨hq.1, ?_⟩
  have hset : {p | p ∈ S ∧ StrictPrefix p q} = insert s {p | p ∈ S ∧ StrictPrefix p s} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hp, hpq⟩
      have hl1 := lt_of_strictPrefix hpq
      have hl2 := lt_of_strictPrefix hq.2.1
      rcases lt_trichotomy p.length s.length with h | h | h
      · exact Or.inr ⟨hp, strictPrefix_of (List.prefix_of_prefix_length_le hpq.1 hq.2.1.1 h.le) h⟩
      · exact Or.inl (prefix_eq_of_length hpq.1 hq.2.1.1 h)
      · exact absurd ⟨p, hp, strictPrefix_of
          (List.prefix_of_prefix_length_le hq.2.1.1 hpq.1 h.le) h, hpq⟩ hq.2.2
    · rintro (rfl | ⟨hp, hps⟩)
      · exact ⟨hs.1, hq.2.1⟩
      · exact ⟨hp, strictPrefix_trans hps hq.2.1⟩
  rw [hset, Set.ncard_insert_of_notMem _ (pred_finite S s)]
  · rw [hs.2]
  · rintro ⟨-, h⟩; exact h.2 rfl

/-- If `s ∈ S` has an `S`-node above it, it has an immediate `S`-successor. -/
theorem exists_immSucc_of_gt {s q : List ℕ} (hq : q ∈ S) (hsq : StrictPrefix s q) :
    ∃ q0, IsImmSucc S s q0 := by
  classical
  have hex : ∃ L, ∃ q ∈ S, StrictPrefix s q ∧ q.length = L := ⟨_, q, hq, hsq, rfl⟩
  obtain ⟨q0, hq0, hs0, hl0⟩ := Nat.find_spec hex
  refine ⟨q0, hq0, hs0, ?_⟩
  rintro ⟨r, hr, h1, h2⟩
  have := Nat.find_min' hex ⟨r, hr, h1, rfl⟩
  have := lt_of_strictPrefix h2
  omega

end ListModel

/-! ## From `StrongIdxN` to `FinEmbedded` -/

section Forward

variable {S T : Set (List ℕ)} {n : ℕ} {a : ℕ → ℕ}

theorem StrongIdxN.ncard_pred (ha : StrictMonoOn a (Set.Iio n)) (hS : StrongIdxN T S n a)
    {s : List ℕ} (hs : s ∈ S) {m : ℕ} (hm : m < n) (hl : s.length = a m) :
    {p | p ∈ S ∧ StrictPrefix p s}.ncard = m := by
  have ha' : ∀ i j, i < j → j < n → a i < a j := fun i j hij hj =>
    ha (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  have hinj : ∀ i j, i < n → j < n → a i = a j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · have := ha' i j h' hj; omega
    · exact h'
    · have := ha' j i h' hi; omega
  have hset : {p | p ∈ S ∧ StrictPrefix p s} = (fun j => s.take (a j)) '' Set.Iio m := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hp, hpre, hne⟩
      obtain ⟨j, hj, hjl⟩ := hS.level_mem p hp
      have hlt : p.length < s.length :=
        hpre.length_le.lt_of_ne fun e => hne (hpre.eq_of_length e)
      refine ⟨j, ?_, ?_⟩
      · rw [hl, hjl] at hlt
        by_contra hjm
        rcases Nat.eq_or_lt_of_le (not_lt.1 hjm) with h | h
        · subst h; omega
        · have := ha' m j h hj
          omega
      · rw [← hjl]
        exact (List.prefix_iff_eq_take.1 hpre).symm
    · rintro ⟨j, hj, rfl⟩
      have hlt : a j < s.length := by rw [hl]; exact ha' j m hj hm
      obtain ⟨p, hpS, hpl, hpp⟩ := hS.closed s hs j (by omega) hlt
      have : p = s.take (a j) := by rw [List.prefix_iff_eq_take.1 hpp, hpl]
      rw [← this]
      refine ⟨hpS, hpp, fun h => ?_⟩
      rw [h] at hpl; omega
  rw [hset, Set.InjOn.ncard_image, Set.ncard_Iio_nat]
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  have hi' : a i < s.length := by rw [hl]; exact ha' i m hi hm
  have hj' : a j < s.length := by rw [hl]; exact ha' j m hj hm
  have := congrArg List.length hij
  simp only [List.length_take] at this
  exact hinj i j (by omega) (by omega) (by omega)

theorem StrongIdxN.mem_sLevel (ha : StrictMonoOn a (Set.Iio n)) (hS : StrongIdxN T S n a)
    {s : List ℕ} (hs : s ∈ S) {k : ℕ} (hk : k < n) :
    s ∈ SLevel S k ↔ s.length = a k := by
  have ha' : ∀ i j, i < j → j < n → a i < a j := fun i j hij hj =>
    ha (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  have hinj : ∀ i j, i < n → j < n → a i = a j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · have := ha' i j h' hj; omega
    · exact h'
    · have := ha' j i h' hi; omega
  obtain ⟨m, hm, hl⟩ := hS.level_mem s hs
  have := hS.ncard_pred ha hs hm hl
  constructor
  · rintro ⟨-, h⟩
    rw [hl]; rw [this] at h; rw [h]
  · intro h
    exact ⟨hs, by rw [this, hinj m k hm hk (by rw [← hl, h])]⟩

/-- `StrongIdxN` gives the statement-A/B shape of finite strong embedding. -/
theorem StrongIdxN.finEmbedded (hT : IsFSTree T) (ha : StrictMonoOn a (Set.Iio n))
    (hS : StrongIdxN T S n a) : FinEmbedded S T n a := by
  have ha' : ∀ i j, i < j → j < n → a i < a j := fun i j hij hj =>
    ha (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  refine ⟨hS.subset, ?_, ?_, ?_, ?_⟩
  · rintro s hs ⟨q', hq'S, hsq'⟩ t ht
    obtain ⟨i, hi, hsl⟩ := hS.level_mem s hs
    obtain ⟨j, hj, hq'l⟩ := hS.level_mem q' hq'S
    have hij : i < j := by
      have := lt_of_strictPrefix hsq'
      rw [hsl, hq'l] at this
      by_contra h
      have := ha.monotoneOn (Set.mem_Iio.2 hj) (Set.mem_Iio.2 hi) (not_lt.1 h)
      omega
    have hi1 : i + 1 < n := by omega
    have himm : ∀ q, q ∈ S → q.length = a (i + 1) → IsImmSucc S s q ∨ ¬ s <+: q := by
      intro q hq hql
      by_cases hsq : s <+: q
      · left
        refine ⟨hq, strictPrefix_of hsq (by rw [hsl, hql]; exact ha' i (i + 1) (by omega) hi1), ?_⟩
        rintro ⟨r, hr, h1, h2⟩
        obtain ⟨k, hk, hrl⟩ := hS.level_mem r hr
        have e1 := lt_of_strictPrefix h1
        have e2 := lt_of_strictPrefix h2
        rw [hsl, hrl] at e1
        rw [hrl, hql] at e2
        have f1 : i < k := by
          by_contra h
          have := ha.monotoneOn (Set.mem_Iio.2 hk) (Set.mem_Iio.2 hi) (not_lt.1 h); omega
        have f2 : k < i + 1 := by
          by_contra h
          have := ha.monotoneOn (Set.mem_Iio.2 hi1) (Set.mem_Iio.2 hk) (not_lt.1 h); omega
        omega
      · right; exact hsq
    obtain ⟨q, ⟨hqS, hql, htq⟩, hu⟩ := hS.succ i hi1 s hs hsl t ht
    have hsq : s <+: q := ht.2.1.1.trans htq
    have hqimm : IsImmSucc S s q := (himm q hqS hql).resolve_right (not_not.2 hsq)
    refine ⟨q, ⟨hS.subset hqS, htq, hqimm⟩, ?_⟩
    rintro q'' ⟨-, htq'', himm''⟩
    obtain ⟨hq''S, hsq'', hno⟩ := himm''
    obtain ⟨k, hk, hkl⟩ := hS.level_mem q'' hq''S
    have e := lt_of_strictPrefix hsq''
    rw [hsl, hkl] at e
    have hik : i < k := by
      by_contra h
      have := ha.monotoneOn (Set.mem_Iio.2 hk) (Set.mem_Iio.2 hi) (not_lt.1 h); omega
    by_cases hk1 : k = i + 1
    · subst hk1
      exact hu q'' ⟨hq''S, hkl, htq''⟩
    · exfalso
      have hlt2 : a (i + 1) < q''.length := by rw [hkl]; exact ha' (i + 1) k (by omega) hk
      obtain ⟨p, hpS, hpl, hpp⟩ := hS.closed q'' hq''S (i + 1) hi1 hlt2
      apply hno
      have hl2 : s.length < p.length := by rw [hsl, hpl]; exact ha' i (i + 1) (by omega) hi1
      exact ⟨p, hpS, strictPrefix_of (List.prefix_of_prefix_length_le hsq''.1 hpp hl2.le) hl2,
        strictPrefix_of hpp (by rw [hpl]; exact hlt2)⟩
  · intro k hk s hs
    exact ⟨hS.subset hs.1, (hS.mem_sLevel ha hs.1 hk).1 hs⟩
  · intro s hs
    obtain ⟨m, hm, hl⟩ := hS.level_mem s hs
    exact ⟨m, hm, (hS.mem_sLevel ha hs hm).2 hl⟩
  · intro k hk s hs
    have hsS := hs.1
    have hsl := (hS.mem_sLevel ha hsS (by omega)).1 hs
    obtain ⟨t, ht⟩ := exists_immSucc hT (hS.subset hsS)
    obtain ⟨q, ⟨hqS, hql, htq⟩, -⟩ := hS.succ k hk s hsS hsl t ht
    refine ⟨q, hqS, strictPrefix_of (ht.2.1.1.trans htq) ?_⟩
    rw [hsl, hql]; exact ha' k (k + 1) (by omega) hk

end Forward

/-! ## From `FinEmbedded` back to `StrongIdxN` -/

section Backward

variable {S T : Set (List ℕ)} {n : ℕ} {f : ℕ → ℕ}

theorem FinEmbedded.level_eq (hf : StrictMonoOn f (Set.Iio n)) (hE : FinEmbedded S T n f)
    {s : List ℕ} {k : ℕ} (hk : k < n) (hs : s ∈ SLevel S k) : s.length = f k :=
  (hE.level k hk hs).2

/-- A node of `SLevel S k` has an `S`-predecessor on every `SLevel S i`, `i < k`. -/
theorem exists_pred_sLevel_lt {s : List ℕ} {k : ℕ} (hs : s ∈ SLevel S k) :
    ∀ i < k, ∃ p ∈ SLevel S i, p <+: s := by
  induction k generalizing s with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    obtain ⟨p, hp, hps⟩ := exists_pred_sLevel hs
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with h | rfl
    · obtain ⟨p', hp', hp's⟩ := ih hp i h
      exact ⟨p', hp', hp's.trans hps.1⟩
    · exact ⟨p, hp, hps.1⟩

theorem FinEmbedded.nonempty_sLevel (hE : FinEmbedded S T n f) {r : List ℕ} (hr : r ∈ SLevel S 0) :
    ∀ k < n, ∃ s ∈ SLevel S k, r <+: s := by
  intro k
  induction k with
  | zero => intro _; exact ⟨r, hr, List.prefix_refl _⟩
  | succ k ih =>
    intro hk
    obtain ⟨s, hs, hrs⟩ := ih (by omega)
    obtain ⟨q, hq, hsq⟩ := hE.height_ext k hk s hs
    obtain ⟨q0, hq0⟩ := exists_immSucc_of_gt hq hsq
    exact ⟨q0, sLevel_of_immSucc hs hq0, hrs.trans hq0.2.1.1⟩

/-- A rooted `FinEmbedded` is a `StrongIdxN`. -/
theorem FinEmbedded.strongIdxN (hf : StrictMonoOn f (Set.Iio n)) (hE : FinEmbedded S T n f)
    (hroot : ∃ r, r ∈ SLevel S 0) : StrongIdxN T S n f := by
  have hf' : ∀ i j, i < j → j < n → f i < f j := fun i j hij hj =>
    hf (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  have hinj : ∀ i j, i < n → j < n → f i = f j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · have := hf' i j h' hj; omega
    · exact h'
    · have := hf' j i h' hi; omega
  obtain ⟨r, hr⟩ := hroot
  have hlev : ∀ s ∈ S, ∃ k < n, s ∈ SLevel S k ∧ s.length = f k := fun s hs => by
    obtain ⟨k, hk, h⟩ := hE.height_lt s hs
    exact ⟨k, hk, h, hE.level_eq hf hk h⟩
  refine ⟨hE.subset, fun s hs => ?_, fun i hi => ?_, fun i hi s hs hsl t ht => ?_,
    fun s hs i hi hlt => ?_⟩
  · obtain ⟨k, hk, -, hl⟩ := hlev s hs
    exact ⟨k, hk, hl⟩
  · obtain ⟨s, hs, -⟩ := hE.nonempty_sLevel hr i hi
    exact ⟨s, hs.1, hE.level_eq hf hi hs⟩
  · have hsS := hs
    obtain ⟨k, hk, hsk, hkl⟩ := hlev s hs
    obtain rfl : k = i := hinj k i hk (by omega) (hkl.symm.trans hsl)
    obtain ⟨q, hq, hsq⟩ := hE.height_ext k hi s hsk
    obtain ⟨q1, hq1T, htq1, hq1imm⟩ := (hE.succ s hsS ⟨q, hq, hsq⟩ t ht).exists
    have hq1 : q1 ∈ SLevel S (k + 1) := sLevel_of_immSucc hsk hq1imm
    refine ⟨q1, ⟨hq1imm.1, hE.level_eq hf hi hq1, htq1⟩, ?_⟩
    rintro q' ⟨hq'S, hq'l, htq'⟩
    refine (hE.succ s hsS ⟨q, hq, hsq⟩ t ht).unique ⟨hE.subset hq'S, htq', ?_⟩ ⟨hq1T, htq1, hq1imm⟩
    have hsl' : s.length < q'.length := by
      rw [hkl, hq'l]; exact hf' k (k + 1) (by omega) hi
    refine ⟨hq'S, strictPrefix_of (ht.2.1.1.trans htq') hsl', ?_⟩
    rintro ⟨r', hr'S, h1, h2⟩
    obtain ⟨j, hj, -, hjl⟩ := hlev r' hr'S
    have e1 := lt_of_strictPrefix h1
    have e2 := lt_of_strictPrefix h2
    rw [hkl, hjl] at e1
    rw [hjl, hq'l] at e2
    have f1 : k < j := by
      by_contra h
      have := hf.monotoneOn (Set.mem_Iio.2 hj) (Set.mem_Iio.2 (by omega : k < n)) (not_lt.1 h); omega
    have f2 : j < k + 1 := by
      by_contra h
      have := hf.monotoneOn (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) (not_lt.1 h); omega
    omega
  · obtain ⟨k, hk, hsk, hkl⟩ := hlev s hs
    rw [hkl] at hlt
    have hik : i < k := by
      by_contra h
      have := hf.monotoneOn (Set.mem_Iio.2 hk) (Set.mem_Iio.2 hi) (not_lt.1 h); omega
    obtain ⟨p, hp, hps⟩ := exists_pred_sLevel_lt hsk i hik
    exact ⟨p, hp.1, hE.level_eq hf hi hp, hps⟩

end Backward

/-- **Bridge.** For a rooted `S`, `StrongIdxN T S n f` is the same as the statement-A/B shape of
a height-`n` strong embedding (`FinEmbedded`) with a unique `SLevel S 0` node. -/
theorem strongIdxN_iff {S T : Set (List ℕ)} {n : ℕ} {f : ℕ → ℕ} (hT : IsFSTree T)
    (hf : StrictMonoOn f (Set.Iio n)) :
    (StrongIdxN T S n f ∧ ∃ x ∈ S, ∀ s ∈ S, x <+: s) ↔
      (FinEmbedded S T n f ∧ ∃! r, r ∈ SLevel S 0) := by
  constructor
  · rintro ⟨hS, x, hx, hall⟩
    obtain ⟨i, hi, hl⟩ := hS.level_mem x hx
    have hx0 : x ∈ SLevel S 0 := by
      refine ⟨hx, ?_⟩
      have : {p | p ∈ S ∧ StrictPrefix p x} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hp, hpx⟩
        exact hpx.2 (hpx.1.eq_of_length (le_antisymm hpx.1.length_le
          (((hall p hp).length_le)))).symm.symm
      rw [this, Set.ncard_empty]
    refine ⟨hS.finEmbedded hT hf, x, hx0, fun y hy => ?_⟩
    by_contra hne
    have hxy := hall y hy.1
    have : x ∈ {p | p ∈ S ∧ StrictPrefix p y} := ⟨hx, hxy, fun h => hne h.symm⟩
    have hpos := (Set.ncard_pos (pred_finite S y)).2 ⟨x, this⟩
    have := hy.2
    omega
  · rintro ⟨hE, r, hr, hu⟩
    have hS := hE.strongIdxN hf ⟨r, hr⟩
    refine ⟨hS, r, hr.1, fun s hs => ?_⟩
    obtain ⟨k, hk, hsk⟩ := hE.height_lt s hs
    have hlev := hE.level_eq hf hk hsk
    obtain ⟨j, hj, hjl⟩ := hS.level_mem r hr.1
    have hr0 : r.length = f 0 := hE.level_eq hf (by omega) hr
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact (hu s hsk ▸ List.prefix_refl _)
    · obtain ⟨p, hp, hps⟩ := exists_pred_sLevel_lt hsk 0 hkpos
      have : p = r := hu p hp
      exact this ▸ hps

end TuriMath.MillikenTree.Lemmas
