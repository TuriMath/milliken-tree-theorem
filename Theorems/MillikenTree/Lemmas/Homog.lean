import Theorems.MillikenTree.Lemmas.Finite
import Theorems.HalpernLauchli.Lemmas.Fusion
import Theorems.HalpernLauchli.Lemmas.Assembly
import Theorems.HalpernLauchli.Lemmas.SDSucc

/-!
# Milliken's tree theorem, Lemma 3: the end-homogeneity step

Setting: `T` an FS tree, `R` a strong subtree of `T` with level enumeration `a` (`a 0 = 0`), a
level index `m` and a set `U ⊆ R`. An *extension* of `U` above `L = a m` (`IsExt T L U V`) is a
strong subtree `V` of `T` with `k + 1 ≥ 2` levels, whose level `k - 1` is `L` and whose part on or
below `L` is `U`; so `V` is `U` plus one new level above `L`.

`homog_step`: `R` can be shrunk to `R'` (same levels up to `m`, the part of `R` on or below `L`
kept, still a strong subtree of `T`) so that every colouring `c` is constant on the extensions of
`U` inside `R'` (`Homog`).

Proof: the new level of an extension is a tuple `ȳ`, one node above each immediate `T`-successor
`σᵢ` of the top nodes of `U` (`ext_facts`), all on one level: a point of the level product above
`σ̄`. Halpern–Läuchli's `singleStep` (with `SS d`, `d = |σ̄|`, every coordinate the tree `R`) makes
the colouring `ȳ ↦ c (U ∪ range ȳ)` constant on the level products of strong subtrees `S'ᵢ ⊆ R`
above `σ̄`. `glue` puts the `d` trees back together into one: below `L` it is `R`, above the
successor `σᵢ` it is `S'ᵢ` (`glue_strongIdx`).
-/

namespace TuriMath.MillikenTree.Lemmas

open TuriMath.HalpernLauchli.B TuriMath.HalpernLauchli.Lemmas

theorem take_of_prefix {p s : List ℕ} (h : p <+: s) {n : ℕ} (hn : n ≤ p.length) :
    p.take n = s.take n := by
  rw [List.prefix_iff_eq_take.1 h, List.take_take, min_eq_left hn]

/-- If `|t| = n` and `t ⊑ s`, then `s.take n = t`. -/
theorem take_eq_of_prefix {t s : List ℕ} (h : t <+: s) {n : ℕ} (hn : t.length = n) :
    s.take n = t := by
  rw [← hn]; exact (List.prefix_iff_eq_take.1 h).symm

/-! ## Gluing strong subtrees above a level -/

section Glue

variable {T R : Set (List ℕ)} {a e : ℕ → ℕ}

/-- Below (and on) level `L` the nodes of `R`; above it, the nodes `s` of `F τ` where `τ` is the
node of `s` on level `L + 1`. -/
def glue (R : Set (List ℕ)) (L : ℕ) (F : List ℕ → Set (List ℕ)) : Set (List ℕ) :=
  {s | (s ∈ R ∧ s.length ≤ L) ∨ (L < s.length ∧ s ∈ F (s.take (L + 1)))}

/-- **Gluing.** If every `F τ` is a strong subtree of `T` contained in `R`, with one level
enumeration `e` agreeing with `a` up to `m`, then the glued tree is a strong subtree of `T` with
enumeration `e`. -/
theorem glue_strongIdx (hT : IsFSTree T) (ha : StrictMono a) (h0 : a 0 = 0)
    (hR : StrongIdx T R a) (he : StrictMono e) {m : ℕ} (hae : ∀ k ≤ m, e k = a k)
    (F : List ℕ → Set (List ℕ)) (hF : ∀ τ, StrongIdx T (F τ) e ∧ F τ ⊆ R) :
    StrongIdx T (glue R (a m) F) e ∧ glue R (a m) F ⊆ R := by
  have hem : e m = a m := hae m le_rfl
  have hagree : ∀ τ, ∀ k ≤ m, ∀ s ∈ R, s.length = a k → s ∈ F τ := fun τ =>
    StrongIdx.agree hT ha hR (hF τ).1 (hF τ).2 (M := m) hae h0
  have hle_e : ∀ k, e k ≤ a m → k ≤ m := fun k hk => he.le_iff_le.1 (by rw [hem]; exact hk)
  have hle_a : ∀ k, a k ≤ a m → k ≤ m := fun k hk => ha.le_iff_le.1 hk
  have hsub : glue R (a m) F ⊆ R := by
    rintro s (⟨hs, -⟩ | ⟨-, hs⟩)
    · exact hs
    · exact (hF _).2 hs
  -- a node above level `a m` of some `F τ`, sitting above `τ` of length `a m + 1`, is glued
  have hhigh : ∀ τ q, q ∈ F τ → τ <+: q → τ.length = a m + 1 → a m < q.length →
      q ∈ glue R (a m) F := by
    intro τ q hq hτq hτl hl
    refine Or.inr ⟨hl, ?_⟩
    rw [take_eq_of_prefix hτq hτl]; exact hq
  refine ⟨⟨fun s hs => (hR.subset (hsub hs)), ?_, ?_, ?_, ?_⟩, hsub⟩
  · -- level_mem
    rintro s (⟨hs, hsl⟩ | ⟨-, hs⟩)
    · obtain ⟨k, hk⟩ := hR.level_mem s hs
      exact ⟨k, by rw [hae k (hle_a k (hk ▸ hsl)), hk]⟩
    · exact (hF _).1.level_mem s hs
  · -- level_nonempty
    intro n
    by_cases hn : n ≤ m
    · obtain ⟨s, hs, hl⟩ := hR.level_nonempty n
      exact ⟨s, Or.inl ⟨hs, by rw [hl]; exact ha.monotone hn⟩, by rw [hae n hn]; exact hl⟩
    · obtain ⟨s0, hs0, hl0⟩ := hR.level_nonempty m
      obtain ⟨t, ht⟩ := exists_immSucc hT (hR.subset hs0)
      have htl := immSucc_length hT ht
      have hs0F : s0 ∈ F t := hagree t m le_rfl s0 hs0 hl0
      obtain ⟨q, hq, hql, htq⟩ := (hF t).1.ext_level hT hs0F (hl0.trans hem.symm) ht n (by omega)
      refine ⟨q, hhigh t q hq htq (by rw [htl, hl0]) ?_, hql⟩
      rw [hql, ← hem]; exact he (by omega)
  · -- succ
    intro k s hs hl t ht
    have htl := immSucc_length hT ht
    rcases hs with ⟨hsR, hsle⟩ | ⟨hLs, hsF⟩
    · have hkm : k ≤ m := hle_e k (hl ▸ hsle)
      rcases hkm.lt_or_eq with hkm | rfl
      · obtain ⟨q, ⟨hqR, hql, htq⟩, hu⟩ :=
          hR.succ k s hsR (hl.trans (hae k hkm.le)) t ht
        have hq1 : e (k + 1) = a (k + 1) := hae (k + 1) hkm
        refine ⟨q, ⟨Or.inl ⟨hqR, ?_⟩, hql.trans hq1.symm, htq⟩, ?_⟩
        · rw [hql]; exact ha.monotone hkm
        · rintro q' ⟨hq' | hq', hq'l, htq'⟩
          · exact hu q' ⟨hq'.1, hq'l.trans hq1, htq'⟩
          · exfalso
            have := hq'.1
            rw [hq'l, hq1] at this
            exact absurd (ha.monotone hkm) (not_le.2 this)
      · have hsF : s ∈ F t := hagree t k le_rfl s hsR (hl.trans hem)
        obtain ⟨q, ⟨hqF, hql, htq⟩, hu⟩ := (hF t).1.succ k s hsF hl t ht
        have hql' : a k < q.length := by rw [hql, ← hem]; exact he (Nat.lt_add_one k)
        refine ⟨q, ⟨hhigh t q hqF htq (by rw [htl, hl, hem]) hql', hql, htq⟩, ?_⟩
        rintro q' ⟨hq' | hq', hq'l, htq'⟩
        · exfalso
          have := hq'.2
          rw [hq'l, ← hem] at this
          exact absurd (he (Nat.lt_add_one k)) (not_lt.2 this)
        · refine hu q' ⟨?_, hq'l, htq'⟩
          have := hq'.2
          rwa [take_eq_of_prefix htq' (by rw [htl, hl, hem])] at this
    · set τ := s.take (a m + 1) with hτ
      have hτs : τ <+: s := List.take_prefix _ _
      have hτl : τ.length = a m + 1 := by rw [List.length_take]; omega
      have hτt : τ <+: t := hτs.trans ht.2.1.1
      obtain ⟨q, ⟨hqF, hql, htq⟩, hu⟩ := (hF τ).1.succ k s hsF hl t ht
      have hlq : a m < q.length := lt_of_lt_of_le hLs (ht.2.1.1.trans htq).length_le
      refine ⟨q, ⟨hhigh τ q hqF (hτt.trans htq) hτl hlq, hql, htq⟩, ?_⟩
      rintro q' ⟨hq' | hq', hq'l, htq'⟩
      · exfalso
        have h1 := hq'.2
        have h2 := (ht.2.1.1.trans htq').length_le
        omega
      · refine hu q' ⟨?_, hq'l, htq'⟩
        have := hq'.2
        rwa [take_eq_of_prefix (hτt.trans htq') hτl] at this
  · -- closed
    intro s hs n hn
    rcases hs with ⟨hsR, hsle⟩ | ⟨hLs, hsF⟩
    · have hnm : n < m := he.lt_iff_lt.1 (by rw [hem]; omega)
      rw [hae n hnm.le] at hn ⊢
      obtain ⟨p, hp, hpl, hps⟩ := hR.closed s hsR n hn
      exact ⟨p, Or.inl ⟨hp, by rw [hpl]; omega⟩, hpl, hps⟩
    · obtain ⟨p, hp, hpl, hps⟩ := (hF _).1.closed s hsF n hn
      refine ⟨p, ?_, hpl, hps⟩
      by_cases hpL : p.length ≤ a m
      · exact Or.inl ⟨(hF _).2 hp, hpL⟩
      · refine Or.inr ⟨by omega, ?_⟩
        rwa [take_of_prefix hps (by omega)]

end Glue

/-! ## Extensions of `U` above a level -/

section Ext

variable {T : Set (List ℕ)} {r : ℕ}

/-- `V` extends `U` by one level above `L`: `V` is a strong subtree of `T` with `k + 1 ≥ 2` levels
at `b 0 < … < b k`, its level `k - 1` is `L`, and its part on or below `L` is `U`. -/
def IsExt (T : Set (List ℕ)) (L : ℕ) (U V : Set (List ℕ)) : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ), 1 ≤ k ∧ StrictMonoOn b (Set.Iio (k + 1)) ∧ StrongIdxN T V (k + 1) b ∧
    b (k - 1) = L ∧ {v | v ∈ V ∧ v.length ≤ L} = U

/-- `c` takes one value on the extensions of `U` above `L` that lie inside `R`. -/
def Homog (T : Set (List ℕ)) (c : Set (List ℕ) → Fin r) (L : ℕ) (U R : Set (List ℕ)) : Prop :=
  ∀ V V', IsExt T L U V → V ⊆ R → IsExt T L U V' → V' ⊆ R → c V = c V'

theorem Homog.mono {c : Set (List ℕ) → Fin r} {L : ℕ} {U R R' : Set (List ℕ)}
    (h : Homog T c L U R) (hR : R' ⊆ R) : Homog T c L U R' :=
  fun V V' hV hVR hV' hV'R => h V V' hV (hVR.trans hR) hV' (hV'R.trans hR)

/-- The immediate `T`-successors of the nodes of `U` on level `L`. -/
def succSet (T : Set (List ℕ)) (L : ℕ) (U : Set (List ℕ)) : Set (List ℕ) :=
  {σ | σ ∈ T ∧ σ.length = L + 1 ∧ σ.take L ∈ U}

theorem succSet_finite (hT : IsFSTree T) (L : ℕ) (U : Set (List ℕ)) :
    (succSet T L U).Finite :=
  (tlevel_finite hT (L + 1)).subset fun _ hσ => ⟨hσ.1, hσ.2.1⟩

/-- The shape of an extension: it contains `U`, has a node on level `L`, its nodes above `L` all
lie on one level `M > L`, each passes through some `σ ∈ succSet T L U`, and above each such `σ`
it has exactly one node. -/
theorem ext_facts (hT : IsFSTree T) {L : ℕ} {U V : Set (List ℕ)} (h : IsExt T L U V) :
    U ⊆ V ∧ (∃ u ∈ U, u.length = L) ∧
    (∃ M, L < M ∧ ∀ v ∈ V, L < v.length → v.length = M) ∧
    (∀ v ∈ V, L < v.length → v.take (L + 1) ∈ succSet T L U) ∧
    (∀ σ ∈ succSet T L U, ∃! q, q ∈ V ∧ L < q.length ∧ σ <+: q) := by
  obtain ⟨k, b, hk, hb, hV, hbk, hU⟩ := h
  have hb' : ∀ i j, i < j → j < k + 1 → b i < b j := fun i j hij hj =>
    hb (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
  have hUV : ∀ u ∈ U, u ∈ V ∧ u.length ≤ L := fun u hu => by
    rw [← hU] at hu; exact hu
  have hVU : ∀ v ∈ V, v.length ≤ L → v ∈ U := fun v hv hl => by
    rw [← hU]; exact ⟨hv, hl⟩
  have hLk : L < b k := by rw [← hbk]; exact hb' (k - 1) k (by omega) (by omega)
  have htop : ∀ v ∈ V, L < v.length → v.length = b k := by
    intro v hv hl
    obtain ⟨i, hi, hvi⟩ := hV.level_mem v hv
    rcases Nat.lt_or_ge i k with h | h
    · exfalso
      have : b i ≤ b (k - 1) := by
        rcases (show i ≤ k - 1 by omega).lt_or_eq with h' | h'
        · exact (hb' i (k - 1) h' (by omega)).le
        · rw [h']
      omega
    · obtain rfl : i = k := by omega
      exact hvi
  refine ⟨fun u hu => (hUV u hu).1, ?_, ⟨b k, hLk, htop⟩, ?_, ?_⟩
  · obtain ⟨v, hv, hvl⟩ := hV.level_nonempty (k - 1) (by omega)
    exact ⟨v, hVU v hv (by omega), hvl.trans hbk⟩
  · intro v hv hl
    obtain ⟨p, hp, hpl, hpv⟩ := hV.closed v hv (k - 1) (by omega) (by omega)
    refine ⟨hT.prefix_closed v (hV.subset hv) _ (List.take_prefix _ _), ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [List.take_take, min_eq_left (by omega), take_eq_of_prefix hpv (hpl.trans hbk)]
      exact hVU p hp (by omega)
  · intro σ ⟨hσT, hσl, hσU⟩
    have hu := hUV _ hσU
    have hul : (σ.take L).length = L := by rw [List.length_take]; omega
    have hsucc : IsImmSucc T (σ.take L) σ := by
      have h1 := immSucc_take hT hσT (n := L) (by omega)
      rwa [List.take_of_length_le (by omega : σ.length ≤ L + 1)] at h1
    have hk1 : k - 1 + 1 = k := by omega
    obtain ⟨q, ⟨hqV, hql, hσq⟩, hqu⟩ :=
      hV.succ (k - 1) (by omega) _ hu.1 (hul.trans hbk.symm) σ hsucc
    rw [hk1] at hql
    refine ⟨q, ⟨hqV, by omega, hσq⟩, ?_⟩
    rintro q' ⟨hq'V, hq'l, hσq'⟩
    exact hqu q' ⟨hq'V, by rw [hk1]; exact htop q' hq'V hq'l, hσq'⟩

end Ext

/-! ## The step -/

section Step

variable {T R : Set (List ℕ)} {a : ℕ → ℕ} {r : ℕ}

/-- **Lemma 3 (end-homogeneity step).** Let `R` be a strong subtree of the FS tree `T` with level
enumeration `a` (`a 0 = 0`), `m` a level index, `U ⊆ R` and `c` a colouring of sets of nodes.
Then there is a strong subtree `R' ⊆ R` of `T`, with an enumeration `e` agreeing with `a` up to
`m`, containing every node of `R` on or below level `a m`, such that `c` is constant on the
extensions of `U` above `a m` inside `R'`. -/
theorem homog_step (hT : IsFSTree T) (ha : StrictMono a) (h0 : a 0 = 0) (hR : StrongIdx T R a)
    (m : ℕ) {U : Set (List ℕ)} (hU : U ⊆ R) (c : Set (List ℕ) → Fin r) :
    ∃ (R' : Set (List ℕ)) (e : ℕ → ℕ), StrictMono e ∧ (∀ k ≤ m, e k = a k) ∧
      StrongIdx T R' e ∧ R' ⊆ R ∧ (∀ s ∈ R, s.length ≤ a m → s ∈ R') ∧
      Homog T c (a m) U R' := by
  set L := a m with hL
  set Sg := succSet T L U with hSg
  have hfin := succSet_finite hT L U
  by_cases hne : Sg.Nonempty
  swap
  · -- no successors: there are no extensions at all
    refine ⟨R, a, ha, fun _ _ => rfl, hR, subset_rfl, fun s hs _ => hs, ?_⟩
    intro V V' hV _ _ _
    exfalso
    obtain ⟨hUV, ⟨u, hu, hul⟩, -⟩ := ext_facts hT hV
    obtain ⟨k, b, -, -, hVs, -⟩ := hV
    have huT : u ∈ T := hVs.subset (hUV hu)
    obtain ⟨σ, hσ⟩ := exists_immSucc hT huT
    apply hne
    refine ⟨σ, hσ.1, by rw [immSucc_length hT hσ, hul], ?_⟩
    rw [take_eq_of_prefix hσ.2.1.1 hul]; exact hu
  -- enumerate the successors
  set Fs := hfin.toFinset with hFs
  set d := Fs.card with hd
  have hd1 : 1 ≤ d := Finset.card_pos.2 (by simpa [hFs] using hne)
  let enum : Fin d ≃ Fs := Fs.equivFin.symm
  let σ : Fin d → List ℕ := fun i => (enum i).1
  have hσS : ∀ i, σ i ∈ Sg := fun i => hfin.mem_toFinset.1 (enum i).2
  have hσinj : Function.Injective σ := fun i j h => enum.injective (Subtype.ext h)
  have hσsurj : ∀ τ ∈ Sg, ∃ i, σ i = τ := fun τ hτ =>
    ⟨enum.symm ⟨τ, hfin.mem_toFinset.2 hτ⟩, by simp [σ]⟩
  have hSS : SS d := ss_all (fun _ h => sd_succ h) d hd1
  obtain ⟨S', e, he, hae, hS', j, hj⟩ := singleStep hSS (T := fun _ => T) (fun _ => hT) ha h0
    (S := fun _ => R) (fun _ => hR) (m := m) (σ := σ)
    (fun i => ⟨(hσS i).1, (hσS i).2.1, hU (hσS i).2.2⟩) (fun y => c (U ∪ Set.range y))
  let i0 : Fin d := ⟨0, hd1⟩
  let F : List ℕ → Set (List ℕ) := fun τ =>
    if h : ∃ i, σ i = τ then S' h.choose else S' i0
  have hF : ∀ τ, StrongIdx T (F τ) e ∧ F τ ⊆ R := by
    intro τ
    simp only [F]
    split
    · exact hS' _
    · exact hS' i0
  have hFσ : ∀ i, F (σ i) = S' i := by
    intro i
    have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
    simp only [F, h, ↓reduceDIte]
    rw [hσinj h.choose_spec]
  obtain ⟨hR', hsub⟩ := glue_strongIdx hT ha h0 hR he hae F hF
  refine ⟨glue R L F, e, he, hae, hR', hsub, fun s hs hl => Or.inl ⟨hs, hl⟩, ?_⟩
  -- every extension inside the glued tree gets the colour `j`
  suffices key : ∀ W, IsExt T L U W → W ⊆ glue R L F → c W = j by
    intro V V' hV hVR hV' hV'R
    rw [key V hV hVR, key V' hV' hV'R]
  intro W hW hWR
  obtain ⟨hUW, -, ⟨M, hLM, hM⟩, hup, huniq⟩ := ext_facts hT hW
  choose y hy hyu using fun i => huniq (σ i) (hσS i)
  have hWeq : W = U ∪ Set.range y := by
    apply Set.Subset.antisymm
    · intro v hv
      by_cases hvl : v.length ≤ L
      · left
        obtain ⟨k, b, -, -, -, -, hU'⟩ := hW
        rw [← hU']; exact ⟨hv, hvl⟩
      · right
        obtain ⟨i, hi⟩ := hσsurj _ (hup v hv (by omega))
        refine ⟨i, (hyu i v ⟨hv, by omega, ?_⟩).symm⟩
        rw [hi]; exact List.take_prefix _ _
    · rintro v (hv | ⟨i, rfl⟩)
      · exact hUW hv
      · exact (hy i).1
  have hyS : y ∈ LevProd S' := by
    refine ⟨M, fun i => ⟨?_, hM _ (hy i).1 (hy i).2.1⟩⟩
    rcases hWR (hy i).1 with h | ⟨-, h⟩
    · exact absurd h.2 (not_le.2 (hy i).2.1)
    · rwa [take_eq_of_prefix (hy i).2.2 (hσS i).2.1, hFσ] at h
  rw [hWeq]
  exact hj y hyS (fun i => (hy i).2.2)

end Step

end TuriMath.MillikenTree.Lemmas
