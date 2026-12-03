import Theorems.MillikenTree.A
import Theorems.MillikenTree.B

/-!
# Milliken's tree theorem: statements A and B are equivalent (Euler)

The two statements are matched piece by piece, never proved separately.
In a tree `T` with finite predecessor sets forming chains (which both sides provide):
* `A.level P k` is `{p ∈ P | B.lvl P p = k}`, since `encard` of a finite set is `ncard`;
* `A.IS` is `B.IsImmSucc`; `|Succ t P ∩ IS s S| = 1` is `∃! u`;
* "every branch has `n` elements" (A) is "every node has level `< n`, and non-top nodes have a
  successor" (B), by extending chains to maximal chains (Zorn) and counting;
* "every branch is infinite" is "non-empty with no maximal node";
* the level-map `f` on `{k < n}` extends to a strictly monotone map on `ℕ`;
* A's cover `⋃ C i = 𝕊ⁿ_T` and B's `𝕊ⁿ_T ⊆ ⋃ C i` are related by intersecting with `𝕊ⁿ_T`.
-/

namespace TuriMath.MillikenTree

variable {T : Type} [PartialOrder T]

lemma pred_finite (hfin : ∀ t : T, (Set.Iio t).Finite) (P : Set T) (p : T) :
    (A.pred P p).Finite := (hfin p).subset (fun _ hq => hq.2)

lemma lvl_eq_iff (hfin : ∀ t : T, (Set.Iio t).Finite) (P : Set T) (p : T) (k : ℕ) :
    (A.pred P p).encard = (k : ℕ∞) ↔ B.lvl P p = k := by
  rw [← (pred_finite hfin P p).cast_ncard_eq]
  exact Nat.cast_inj

lemma mem_level_iff (hfin : ∀ t : T, (Set.Iio t).Finite) (P : Set T) (p : T) (k : ℕ) :
    p ∈ A.level P k ↔ p ∈ P ∧ B.lvl P p = k := by
  show p ∈ P ∧ (A.pred P p).encard = (k : ℕ∞) ↔ _
  rw [lvl_eq_iff hfin]

lemma rooted_iff (hfin : ∀ t : T, (Set.Iio t).Finite) (S : Set T) :
    A.IsRooted S ↔ B.Rooted S := by
  unfold A.IsRooted B.Rooted
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x ∈ A.level S 0 := by rw [hx]; rfl
    refine ⟨x, (mem_level_iff hfin S x 0).1 hx', fun y hy => ?_⟩
    have : y ∈ A.level S 0 := (mem_level_iff hfin S y 0).2 hy
    rw [hx] at this
    exact this
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, ?_⟩
    ext y
    rw [mem_level_iff hfin, Set.mem_singleton_iff]
    constructor
    · exact huniq y
    · rintro rfl; exact hx

lemma clause2_iff (S P : Set T) (hSP : S ⊆ P) :
    (∀ s ∈ S, (∃ s' ∈ S, s < s') → ∀ t ∈ A.IS s P, (A.Succ t P ∩ A.IS s S).encard = 1) ↔
    (∀ s ∈ S, (∃ u ∈ S, s < u) → ∀ t, B.IsImmSucc P s t → ∃! u, B.IsImmSucc S s u ∧ t ≤ u) := by
  have key : ∀ s t : T, (A.Succ t P ∩ A.IS s S).encard = 1 ↔
      ∃! u, B.IsImmSucc S s u ∧ t ≤ u := by
    intro s t
    rw [Set.encard_eq_one]
    constructor
    · rintro ⟨x, hx⟩
      have hxm : x ∈ A.Succ t P ∩ A.IS s S := by rw [hx]; rfl
      refine ⟨x, ⟨hxm.2, hxm.1.2⟩, fun y hy => ?_⟩
      have : y ∈ A.Succ t P ∩ A.IS s S := ⟨⟨hSP hy.1.1, hy.2⟩, hy.1⟩
      rw [hx] at this
      exact this
    · rintro ⟨x, hx, huniq⟩
      refine ⟨x, ?_⟩
      ext y
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hty⟩, hy⟩
        exact huniq y ⟨hy, hty⟩
      · rintro rfl
        exact ⟨⟨hSP hx.1.1, hx.2⟩, hx.1⟩
  constructor
  · intro h s hs hnm t ht
    exact (key s t).1 (h s hs hnm t ht)
  · intro h s hs hnm t ht
    exact (key s t).2 (h s hs hnm t ht)

/-- Every chain inside `S` extends to a branch (maximal chain) of `S`. -/
lemma exists_branch (S c : Set T) (hcS : c ⊆ S) (hc : IsChain (· ≤ ·) c) :
    ∃ b, A.IsBranch S b ∧ c ⊆ b := by
  let F : Set (Set T) := {d | d ⊆ S ∧ IsChain (· ≤ ·) d}
  have H : ∀ cs ⊆ F, IsChain (· ⊆ ·) cs → cs.Nonempty → ∃ ub ∈ F, ∀ s ∈ cs, s ⊆ ub := by
    intro cs hcs hchain _
    refine ⟨⋃₀ cs, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x ⟨s, hs, hx⟩; exact (hcs hs).1 hx
    · intro x ⟨s, hs, hx⟩ y ⟨s', hs', hy⟩ hxy
      rcases hchain.total hs hs' with h | h
      · exact (hcs hs').2 (h hx) hy hxy
      · exact (hcs hs).2 hx (h hy) hxy
  obtain ⟨m, hcm, hm⟩ := zorn_subset_nonempty F H c ⟨hcS, hc⟩
  refine ⟨m, ⟨hm.1.1, hm.1.2, fun d hdS hd hmd => ?_⟩, hcm⟩
  exact (hm.eq_of_subset ⟨hdS, hd⟩ hmd).symm

lemma isTree_of (hfin : ∀ t : T, (Set.Iio t).Finite) (hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t))
    (S : Set T) : A.IsTree S := fun p _ =>
  ⟨(hch p).mono (fun _ hq => hq.2), (pred_finite hfin S p).wellFoundedOn⟩

lemma lvl_lt_lvl (hfin : ∀ t : T, (Set.Iio t).Finite) (S : Set T) {s s' : T} (hs : s ∈ S)
    (h : s < s') : B.lvl S s < B.lvl S s' := by
  unfold B.lvl
  refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hx.2.trans h⟩, fun h2 => ?_⟩ (pred_finite hfin S s')
  exact lt_irrefl _ (h2 ⟨hs, h⟩).2

lemma le_of_maximal {b : Set T} (hb : IsChain (· ≤ ·) b) {m : T} (hm : Maximal (· ∈ b) m) {x : T}
    (hx : x ∈ b) : x ≤ m := by
  rcases hb.total hx hm.1 with h | h
  · exact h
  · exact hm.2 hx h

lemma aTree_top_iff (hfin : ∀ t : T, (Set.Iio t).Finite)
    (hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t)) (R : Set T) :
    A.IsATree R ⊤ ↔ B.HeightOmega R := by
  constructor
  · rintro ⟨-, hb⟩
    have hne : R.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hbr : A.IsBranch R ∅ :=
        ⟨Set.empty_subset _, IsChain.empty, fun d hd _ _ => by
          rw [h] at hd; exact Set.subset_empty_iff.1 hd⟩
      have := hb ∅ hbr
      simp at this
    refine ⟨hne, fun s hs => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨b, hbr, hsb⟩ := exists_branch R {s} (by simpa using hs) IsChain.singleton
    have hs' : s ∈ b := hsb rfl
    have hsub : b ⊆ insert s (Set.Iio s) := by
      intro x hx
      have hxs : x ∈ R := hbr.1 hx
      by_cases hxe : x = s
      · exact Or.inl hxe
      · rcases hbr.2.1 hx hs' hxe with h | h
        · exact Or.inr (lt_of_le_of_ne h hxe)
        · exact absurd (lt_of_le_of_ne h (Ne.symm hxe)) (hno x hxs)
    have hfinb : b.Finite := ((hfin s).insert s).subset hsub
    have := hb b hbr
    rw [Set.encard_eq_top_iff] at this
    exact this hfinb
  · rintro ⟨hne, hnm⟩
    refine ⟨isTree_of hfin hch R, fun b hb => ?_⟩
    rw [Set.encard_eq_top_iff]
    intro hfb
    have hbne : b.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      obtain ⟨r, hr⟩ := hne
      have := hb.2.2 {r} (by simpa using hr) IsChain.singleton (by rw [h]; exact Set.empty_subset _)
      rw [h] at this
      exact Set.singleton_ne_empty r this
    obtain ⟨m, hm⟩ := hfb.exists_maximal hbne
    obtain ⟨u, hu, hmu⟩ := hnm m (hb.1 hm.1)
    have hch' : IsChain (· ≤ ·) (insert u b) :=
      hb.2.1.insert (fun x hx _ => Or.inr ((le_of_maximal hb.2.1 hm hx).trans hmu.le))
    have := hb.2.2 (insert u b) (Set.insert_subset hu hb.1) hch' (Set.subset_insert u b)
    have hub : u ∈ b := this ▸ Set.mem_insert u b
    exact absurd hmu (not_lt_of_ge (le_of_maximal hb.2.1 hm hub))

lemma aTree_nat_iff (hfin : ∀ t : T, (Set.Iio t).Finite)
    (hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t)) (S : Set T) (hne : S.Nonempty) (n : ℕ) :
    A.IsATree S n ↔ B.HeightN S n := by
  have hpc : ∀ s ∈ S, IsChain (· ≤ ·) (insert s (A.pred S s)) := fun s _ =>
    ((hch s).mono (fun _ (hq : _ ∈ A.pred S s) => hq.2)).insert (fun x hx _ => Or.inr hx.2.le)
  have hps : ∀ s ∈ S, insert s (A.pred S s) ⊆ S := fun s hs =>
    Set.insert_subset hs (fun _ (hq : _ ∈ A.pred S s) => hq.1)
  have hcard : ∀ s : T, (insert s (A.pred S s)).encard = (B.lvl S s : ℕ∞) + 1 := by
    intro s
    rw [Set.encard_insert_of_notMem (fun (h : s ∈ A.pred S s) => lt_irrefl _ h.2), (lvl_eq_iff hfin S s _).2 rfl]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨fun s hs => ?_, fun s hs hlt => ?_⟩
    · obtain ⟨b, hbr, hsb⟩ := exists_branch S _ (hps s hs) (hpc s hs)
      have h1 := Set.encard_le_encard hsb
      rw [hcard, hb b hbr] at h1
      have : B.lvl S s + 1 ≤ n := by exact_mod_cast h1
      omega
    · by_contra hno
      push Not at hno
      obtain ⟨b, hbr, hsb⟩ := exists_branch S _ (hps s hs) (hpc s hs)
      have hs' : s ∈ b := hsb (Set.mem_insert _ _)
      have hsub : b ⊆ insert s (A.pred S s) := by
        intro x hx
        have hxs : x ∈ S := hbr.1 hx
        by_cases hxe : x = s
        · exact Or.inl hxe
        · rcases hbr.2.1 hx hs' hxe with h | h
          · exact Or.inr ⟨hxs, lt_of_le_of_ne h hxe⟩
          · exact absurd (lt_of_le_of_ne h (Ne.symm hxe)) (hno x hxs)
      have h1 := Set.encard_le_encard hsub
      rw [hcard, hb b hbr] at h1
      have : n ≤ B.lvl S s + 1 := by exact_mod_cast h1
      omega
  · rintro ⟨hlt, hsucc⟩
    refine ⟨isTree_of hfin hch S, fun b hb => ?_⟩
    have hinj : Set.InjOn (B.lvl S) b := by
      intro x hx y hy hxy
      by_contra hne'
      rcases hb.2.1 hx hy hne' with h | h
      · exact absurd hxy (lvl_lt_lvl hfin S (hb.1 hx) (lt_of_le_of_ne h hne')).ne
      · exact absurd hxy (lvl_lt_lvl hfin S (hb.1 hy) (lt_of_le_of_ne h (Ne.symm hne'))).ne'
    have hbfin : b.Finite :=
      Set.Finite.of_finite_image ((Set.finite_Iio n).subset (by
        rintro _ ⟨x, hx, rfl⟩; exact hlt x (hb.1 hx))) hinj
    have hbne : b.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      obtain ⟨r, hr⟩ := hne
      have := hb.2.2 {r} (by simpa using hr) IsChain.singleton (by rw [h]; exact Set.empty_subset _)
      rw [h] at this
      exact Set.singleton_ne_empty r this
    obtain ⟨m, hm⟩ := hbfin.exists_maximal hbne
    have hmS := hb.1 hm.1
    have hlm : B.lvl S m + 1 = n := by
      have h1 := hlt m hmS
      by_contra hne'
      obtain ⟨u, hu, hmu⟩ := hsucc m hmS (by omega)
      have hch' : IsChain (· ≤ ·) (insert u b) :=
        hb.2.1.insert (fun x hx _ => Or.inr ((le_of_maximal hb.2.1 hm hx).trans hmu.le))
      have := hb.2.2 (insert u b) (Set.insert_subset hu hb.1) hch' (Set.subset_insert u b)
      have hub : u ∈ b := this ▸ Set.mem_insert u b
      exact absurd hmu (not_lt_of_ge (le_of_maximal hb.2.1 hm hub))
    have hbeq : b = insert m (A.pred S m) := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases eq_or_lt_of_le (le_of_maximal hb.2.1 hm hx) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hb.1 hx, h⟩
      · rintro x (rfl | ⟨hxS, hxm⟩)
        · exact hm.1
        · have hch' : IsChain (· ≤ ·) (insert x b) := by
            refine hb.2.1.insert (fun y hy hxy => ?_)
            rcases eq_or_lt_of_le (le_of_maximal hb.2.1 hm hy) with h | h
            · rw [h]; exact Or.inl hxm.le
            · exact (hch m).total (show x ∈ Set.Iio m from hxm) (show y ∈ Set.Iio m from h)
          have := hb.2.2 (insert x b) (Set.insert_subset hxS hb.1) hch' (Set.subset_insert x b)
          exact this ▸ Set.mem_insert x b
    rw [hbeq, hcard, ← hlm]
    push_cast
    rfl

lemma fclause_nat_iff (hfin : ∀ t : T, (Set.Iio t).Finite) (S P : Set T) (hSP : S ⊆ P) (n : ℕ)
    (hn : 0 < n) (hlt : ∀ s ∈ S, B.lvl S s < n) :
    (∃ f : ℕ → ℕ, StrictMonoOn f {k : ℕ | (k : ℕ∞) < n} ∧
      ∀ k : ℕ, (k : ℕ∞) < n → A.level S k ⊆ A.level P (f k)) ↔
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ s ∈ S, B.lvl P s = f (B.lvl S s) := by
  constructor
  · rintro ⟨f, hf, hlev⟩
    have hmem : ∀ k, k < n → k ∈ {k : ℕ | (k : ℕ∞) < n} := fun k hk => by
      simpa using (Nat.cast_lt (α := ℕ∞)).2 hk
    refine ⟨fun k => if k < n then f k else f (n - 1) + (k - (n - 1)), ?_, ?_⟩
    · intro k k' hkk'
      by_cases h1 : k < n <;> by_cases h2 : k' < n
      · simp only [h1, h2, ite_true]; exact hf (hmem k h1) (hmem k' h2) hkk'
      · simp only [h1, h2, ite_true, ite_false]
        have : f k ≤ f (n - 1) := by
          rcases eq_or_lt_of_le (show k ≤ n - 1 by omega) with h | h
          · rw [h]
          · exact (hf (hmem k h1) (hmem (n - 1) (by omega)) h).le
        omega
      · omega
      · simp only [h1, h2, ite_false]; omega
    · intro s hs
      have hk := hlt s hs
      have := hlev _ (by exact_mod_cast hk) ((mem_level_iff hfin S s _).2 ⟨hs, rfl⟩)
      simp only [hk, ite_true]
      exact ((mem_level_iff hfin P s _).1 this).2
  · rintro ⟨f, hf, hlev⟩
    refine ⟨f, hf.strictMonoOn _, fun k _ p hp => ?_⟩
    obtain ⟨hpS, hpk⟩ := (mem_level_iff hfin S p k).1 hp
    exact (mem_level_iff hfin P p _).2 ⟨hSP hpS, by rw [hlev p hpS, hpk]⟩

lemma fclause_top_iff (hfin : ∀ t : T, (Set.Iio t).Finite) (S P : Set T) (hSP : S ⊆ P) :
    (∃ f : ℕ → ℕ, StrictMonoOn f {k : ℕ | (k : ℕ∞) < ⊤} ∧
      ∀ k : ℕ, (k : ℕ∞) < ⊤ → A.level S k ⊆ A.level P (f k)) ↔
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ s ∈ S, B.lvl P s = f (B.lvl S s) := by
  constructor
  · rintro ⟨f, hf, hlev⟩
    refine ⟨f, fun a b hab => hf (by simp) (by simp) hab, fun s hs => ?_⟩
    have := hlev _ (by simp) ((mem_level_iff hfin S s _).2 ⟨hs, rfl⟩)
    exact ((mem_level_iff hfin P s _).1 this).2
  · rintro ⟨f, hf, hlev⟩
    refine ⟨f, hf.strictMonoOn _, fun k _ p hp => ?_⟩
    obtain ⟨hpS, hpk⟩ := (mem_level_iff hfin S p k).1 hp
    exact (mem_level_iff hfin P p _).2 ⟨hSP hpS, by rw [hlev p hpS, hpk]⟩

lemma embedded_nat_iff (hfin : ∀ t : T, (Set.Iio t).Finite)
    (hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t)) (S P : Set T) (hne : S.Nonempty) (n : ℕ)
    (hn : 0 < n) :
    A.StronglyEmbedded S P n ↔ B.StrongEmb S P ∧ B.HeightN S n := by
  constructor
  · rintro ⟨hSP, hat, hc2, hf⟩
    have hH := (aTree_nat_iff hfin hch S hne n).1 hat
    exact ⟨⟨hSP, (clause2_iff S P hSP).1 hc2, (fclause_nat_iff hfin S P hSP n hn hH.1).1 hf⟩, hH⟩
  · rintro ⟨⟨hSP, hc2, hf⟩, hH⟩
    exact ⟨hSP, (aTree_nat_iff hfin hch S hne n).2 hH, (clause2_iff S P hSP).2 hc2,
      (fclause_nat_iff hfin S P hSP n hn hH.1).2 hf⟩

lemma embedded_top_iff (hfin : ∀ t : T, (Set.Iio t).Finite)
    (hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t)) (S P : Set T) :
    A.StronglyEmbedded S P ⊤ ↔ B.StrongEmb S P ∧ B.HeightOmega S := by
  constructor
  · rintro ⟨hSP, hat, hc2, hf⟩
    exact ⟨⟨hSP, (clause2_iff S P hSP).1 hc2, (fclause_top_iff hfin S P hSP).1 hf⟩,
      (aTree_top_iff hfin hch S).1 hat⟩
  · rintro ⟨⟨hSP, hc2, hf⟩, hH⟩
    exact ⟨hSP, (aTree_top_iff hfin hch S).2 hH, (clause2_iff S P hSP).2 hc2,
      (fclause_top_iff hfin S P hSP).2 hf⟩

lemma strongSubtrees_eq (hfin : ∀ t : T, (Set.Iio t).Finite)
    (hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t)) (n : ℕ) (hn : 0 < n) (P : Set T) :
    A.strongSubtrees n P = B.Sub P n := by
  ext S
  constructor
  · rintro ⟨hse, hr⟩
    have hroot := (rooted_iff hfin S).1 hr
    obtain ⟨s, hs, -⟩ := id hroot
    obtain ⟨h1, h2⟩ := (embedded_nat_iff hfin hch S P ⟨s, hs.1⟩ n hn).1 hse
    exact ⟨h1, h2, hroot⟩
  · rintro ⟨hse, hH, hroot⟩
    obtain ⟨s, hs, -⟩ := id hroot
    exact ⟨(embedded_nat_iff hfin hch S P ⟨s, hs.1⟩ n hn).2 ⟨hse, hH⟩, (rooted_iff hfin S).2 hroot⟩

/-- Existence of nodes at every level in a tree of height ω. -/
lemma exists_level (h : B.IsTreeOmega T) (k : ℕ) : ∃ p : T, B.lvl Set.univ p = k := by
  obtain ⟨hfin, hch, ⟨t0, ht0, -⟩, hnm, -⟩ := h
  induction k with
  | zero =>
    refine ⟨t0, ?_⟩
    have : {x | x ∈ (Set.univ : Set T) ∧ x < t0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => ht0 x hx.2
    rw [B.lvl, this, Set.ncard_empty]
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨u, hpu⟩ := hnm p
    have hW : {x | p < x ∧ x ≤ u}.Finite :=
      ((hfin u).insert u).subset (fun x hx => by
        rcases eq_or_lt_of_le hx.2 with h | h
        · exact Or.inl h
        · exact Or.inr h)
    obtain ⟨m, hm⟩ := hW.exists_minimal ⟨u, hpu, le_rfl⟩
    obtain ⟨⟨hpm, hmu⟩, hmin⟩ := hm
    refine ⟨m, ?_⟩
    have : {x | x ∈ (Set.univ : Set T) ∧ x < m} = insert p {x | x ∈ (Set.univ : Set T) ∧ x < p} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_insert_iff]
      constructor
      · intro hx
        rcases (hch m).total (show x ∈ Set.Iio m from hx) (show p ∈ Set.Iio m from hpm) with h | h
        · exact eq_or_lt_of_le h
        · rcases eq_or_lt_of_le h with h' | h'
          · exact Or.inl h'.symm
          · exact absurd (hmin (y := x) ⟨h', hx.le.trans hmu⟩ hx.le) (not_le_of_gt hx)
      · rintro (rfl | hx)
        · exact hpm
        · exact hx.trans hpm
    rw [B.lvl, this, Set.ncard_insert_of_notMem
      (fun (h : p ∈ {x | x ∈ (Set.univ : Set T) ∧ x < p}) => lt_irrefl _ h.2)
      ((hfin p).subset (fun x (hx : x ∈ {x | x ∈ (Set.univ : Set T) ∧ x < p}) => hx.2))]
    exact congrArg (· + 1) hp

/-- B's hypotheses on `T` give A's. -/
lemma A_hyps_of_B (h : B.IsTreeOmega T) :
    A.IsTree (Set.univ : Set T) ∧ A.IsRooted (Set.univ : Set T) ∧
    (∀ p : T, (A.IS p Set.univ).Finite) ∧ (∀ p : T, (A.pred Set.univ p).Finite) ∧
    (∀ k : ℕ, (A.level (Set.univ : Set T) k).Nonempty) ∧ A.IsATree (Set.univ : Set T) ⊤ := by
  have h' := h
  obtain ⟨hfin, hch, hroot, hnm, hIS⟩ := h
  obtain ⟨t, ht, huniq⟩ := hroot
  refine ⟨isTree_of hfin hch _, (rooted_iff hfin _).2 ?_, hIS, pred_finite hfin _, fun k => ?_,
    (aTree_top_iff hfin hch _).2 ⟨⟨t, trivial⟩, fun s _ => ?_⟩⟩
  · have hl : ∀ x : T, B.lvl Set.univ x = 0 ↔ ∀ y, ¬ y < x := by
      intro x
      show (A.pred Set.univ x).ncard = 0 ↔ _
      rw [Set.ncard_eq_zero (pred_finite hfin Set.univ x)]
      simp only [Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h y hy => h y ⟨trivial, hy⟩, fun h y hy => h y hy.2⟩
    exact ⟨t, ⟨trivial, (hl t).2 ht⟩, fun y hy => huniq y ((hl y).1 hy.2)⟩
  · obtain ⟨p, hp⟩ := exists_level h' k
    exact ⟨p, (mem_level_iff hfin _ p k).2 ⟨trivial, hp⟩⟩
  · obtain ⟨u, hu⟩ := hnm s
    exact ⟨u, trivial, hu⟩

/-- A's hypotheses on `T` give B's. -/
lemma B_hyp_of_A (hTree : A.IsTree (Set.univ : Set T)) (hRoot : A.IsRooted (Set.univ : Set T))
    (hIS : ∀ p : T, (A.IS p Set.univ).Finite) (hpred : ∀ p : T, (A.pred Set.univ p).Finite)
    (hAT : A.IsATree (Set.univ : Set T) ⊤) : B.IsTreeOmega T := by
  have hfin : ∀ t : T, (Set.Iio t).Finite := fun t => (hpred t).subset (fun x (hx : x ∈ Set.Iio t) => (⟨trivial, hx⟩ : x ∈ A.pred Set.univ t))
  have hch : ∀ t : T, IsChain (· ≤ ·) (Set.Iio t) := fun t => (hTree t trivial).1.mono (fun x (hx : x ∈ Set.Iio t) => (⟨trivial, hx⟩ : x ∈ A.pred Set.univ t))
  refine ⟨hfin, hch, ?_, fun t => ?_, hIS⟩
  · obtain ⟨t, ⟨-, ht⟩, huniq⟩ := (rooted_iff hfin _).1 hRoot
    have hl : ∀ x : T, B.lvl Set.univ x = 0 ↔ ∀ y, ¬ y < x := by
      intro x
      show (A.pred Set.univ x).ncard = 0 ↔ _
      rw [Set.ncard_eq_zero (pred_finite hfin Set.univ x)]
      simp only [Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h y hy => h y ⟨trivial, hy⟩, fun h y hy => h y hy.2⟩
    exact ⟨t, (hl t).1 ht, fun y hy => huniq y ⟨trivial, (hl y).2 hy⟩⟩
  · obtain ⟨-, hnm⟩ := (aTree_top_iff hfin hch _).1 hAT
    obtain ⟨u, -, hu⟩ := hnm t trivial
    exact ⟨u, hu⟩

/-- **Milliken's tree theorem: statement A is equivalent to statement B.** -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA T _ hT n hn r C hcov
    obtain ⟨hTree, hRoot, hIS, hpred, hlev, hAT⟩ := A_hyps_of_B hT
    have hfin := hT.1
    have hch := hT.2.1
    have heq := strongSubtrees_eq hfin hch n hn (Set.univ : Set T)
    have hcov' : (⋃ i, (C i ∩ A.strongSubtrees n Set.univ)) = A.strongSubtrees n Set.univ := by
      ext S
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, -, hS⟩; exact hS
      · intro hS
        obtain ⟨i, hi⟩ := hcov S (heq ▸ hS)
        exact ⟨i, hi, hS⟩
    obtain ⟨R, hRe, hRr, i, hi⟩ :=
      hA T hTree hRoot hIS hpred hlev hAT n hn r (fun i => C i ∩ A.strongSubtrees n Set.univ) hcov'
    obtain ⟨hRe', hRo⟩ := (embedded_top_iff hfin hch R Set.univ).1 hRe
    refine ⟨R, hRe', hRo, (rooted_iff hfin R).1 hRr, i, fun S hS => ?_⟩
    rw [← strongSubtrees_eq hfin hch n hn R] at hS
    exact (hi hS).1
  · intro hB T _ hTree hRoot hIS hpred hlev hAT n hn r C hcov
    have hT := B_hyp_of_A hTree hRoot hIS hpred hAT
    have hfin := hT.1
    have hch := hT.2.1
    have heq := strongSubtrees_eq hfin hch n hn (Set.univ : Set T)
    obtain ⟨R, hRe, hRo, hRr, i, hi⟩ := hB T hT n hn r C (fun S hS => by
      have : S ∈ ⋃ i, C i := by rw [hcov, heq]; exact hS
      simpa using this)
    refine ⟨R, (embedded_top_iff hfin hch R Set.univ).2 ⟨hRe, hRo⟩, (rooted_iff hfin R).2 hRr, i, ?_⟩
    rw [strongSubtrees_eq hfin hch n hn R]
    exact hi

end TuriMath.MillikenTree
