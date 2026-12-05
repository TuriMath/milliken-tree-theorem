import Theorems.MillikenTree.Lemmas.Homog
import Theorems.MillikenTree.Lemmas.Transfer

/-!
# Milliken's tree theorem, Lemma 4: fusion and induction

* `stage`: Lemma 3 (`homog_step`) applied to every subset `U` of the finitely many nodes of `R` on
  or below level `a m`, one after the other.
* `fusion`: the diagonal limit of the stages (as in Halpern–Läuchli's `Fusion.lean`, for one
  tree): a strong subtree `R∞ ⊆ R₀` on which, for every level `A m` and every `U ⊆ R∞` on or below
  it, the colouring is constant on the extensions of `U` above `A m`.
* `MTrel n`: Milliken's theorem relative to a strong subtree `R₀` of `T` (the result lies inside
  `R₀`). `mtrel_one` is `SS 1` inside `R₀` (`ss_cone`); `mtrel_succ` is the induction step: fuse,
  colour each `n`-subtree `U` of `R∞` by the colour of its extensions, apply `MTrel n` inside `R∞`.
  The relative form is what makes the induction go through without re-coding `R∞` as an FS tree.
-/

namespace TuriMath.MillikenTree.Lemmas

open TuriMath.HalpernLauchli.B TuriMath.HalpernLauchli.Lemmas

variable {T : Set (List ℕ)} {r : ℕ}

/-- The levels of a strong subtree of `S` are levels of `S`. -/
theorem strongIdx_range_sub {S S' : Set (List ℕ)} {a e : ℕ → ℕ} (hS : StrongIdx T S a)
    (hS' : StrongIdx T S' e) (hsub : S' ⊆ S) : ∀ k, ∃ l, e k = a l := by
  intro k
  obtain ⟨s, hs, hl⟩ := hS'.level_nonempty k
  obtain ⟨l, hl'⟩ := hS.level_mem s (hsub hs)
  exact ⟨l, hl.symm.trans hl'⟩

/-! ## One stage -/

section Stage

theorem stage_aux (hT : IsFSTree T) (c : Set (List ℕ) → Fin r) (m : ℕ)
    (F : Finset (Set (List ℕ))) :
    ∀ (R : Set (List ℕ)) (a : ℕ → ℕ), StrictMono a → a 0 = 0 → StrongIdx T R a →
      ∃ (R' : Set (List ℕ)) (e : ℕ → ℕ), StrictMono e ∧ (∀ k ≤ m, e k = a k) ∧
        StrongIdx T R' e ∧ R' ⊆ R ∧ (∀ s ∈ R, s.length ≤ a m → s ∈ R') ∧
        ∀ U ∈ F, U ⊆ R → (∀ u ∈ U, u.length ≤ a m) → Homog T c (a m) U R' := by
  induction F using Finset.induction_on with
  | empty =>
    intro R a ha _ hR
    exact ⟨R, a, ha, fun _ _ => rfl, hR, subset_rfl, fun s hs _ => hs, by simp⟩
  | insert U F _ ih =>
    intro R a ha h0 hR
    obtain ⟨R1, e1, he1, hae1, hR1, hsub1, hkeep1, hF1⟩ := ih R a ha h0 hR
    have h01 : e1 0 = 0 := (hae1 0 (Nat.zero_le _)).trans h0
    have hem : e1 m = a m := hae1 m le_rfl
    by_cases hU : U ⊆ R ∧ ∀ u ∈ U, u.length ≤ a m
    · obtain ⟨R2, e2, he2, hae2, hR2, hsub2, hkeep2, hH⟩ := homog_step hT he1 h01 hR1 m
        (U := U) (fun u hu => hkeep1 u (hU.1 hu) (hU.2 u hu)) c
      rw [hem] at hH hkeep2
      refine ⟨R2, e2, he2, fun k hk => (hae2 k hk).trans (hae1 k hk), hR2, hsub2.trans hsub1,
        fun s hs hl => hkeep2 s (hkeep1 s hs hl) hl, ?_⟩
      intro U' hU' h1 h2
      rcases Finset.mem_insert.1 hU' with rfl | hU'
      · exact hH
      · exact (hF1 U' hU' h1 h2).mono hsub2
    · refine ⟨R1, e1, he1, hae1, hR1, hsub1, hkeep1, ?_⟩
      intro U' hU' h1 h2
      rcases Finset.mem_insert.1 hU' with rfl | hU'
      · exact absurd ⟨h1, h2⟩ hU
      · exact hF1 U' hU' h1 h2

/-- **One stage.** Shrink `R` above level `a m` so that the colouring is constant on the
extensions above `a m` of every set `U` of nodes of `R` on or below `a m`. -/
theorem stage (hT : IsFSTree T) (c : Set (List ℕ) → Fin r) (m : ℕ) {R : Set (List ℕ)}
    {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 0) (hR : StrongIdx T R a) :
    ∃ (R' : Set (List ℕ)) (e : ℕ → ℕ), StrictMono e ∧ (∀ k ≤ m, e k = a k) ∧
      StrongIdx T R' e ∧ R' ⊆ R ∧ (∀ s ∈ R, s.length ≤ a m → s ∈ R') ∧
      ∀ U, U ⊆ R → (∀ u ∈ U, u.length ≤ a m) → Homog T c (a m) U R' := by
  have hP : {s | s ∈ R ∧ s.length ≤ a m}.Finite :=
    (tlevel_le_finite hT (a m)).subset fun s hs => ⟨hR.subset hs.1, hs.2⟩
  have hPP := hP.finite_subsets
  obtain ⟨R', e, he, hae, hR', hsub, hkeep, hF⟩ := stage_aux hT c m hPP.toFinset R a ha h0 hR
  exact ⟨R', e, he, hae, hR', hsub, hkeep, fun U h1 h2 =>
    hF U (hPP.mem_toFinset.2 fun u hu => ⟨h1 hu, h2 u hu⟩) h1 h2⟩

end Stage

/-! ## The fusion -/

section Fusion

/-- **Fusion.** Inside a strong subtree `R₀` of `T` (`a₀ 0 = 0`) there is a strong subtree `R∞`
of `T`, with levels among those of `R₀` and `A 0 = 0`, such that for every level `A m` and every
set `U ⊆ R∞` of nodes on or below it, `c` is constant on the extensions of `U` above `A m` inside
`R∞`. -/
theorem fusion (hT : IsFSTree T) (c : Set (List ℕ) → Fin r) {R0 : Set (List ℕ)} {a0 : ℕ → ℕ}
    (ha0 : StrictMono a0) (h00 : a0 0 = 0) (hR0 : StrongIdx T R0 a0) :
    ∃ (Rinf : Set (List ℕ)) (A : ℕ → ℕ), StrictMono A ∧ A 0 = 0 ∧ StrongIdx T Rinf A ∧
      Rinf ⊆ R0 ∧ (∀ k, ∃ l, A k = a0 l) ∧
      ∀ m U, U ⊆ Rinf → (∀ u ∈ U, u.length ≤ A m) → Homog T c (A m) U Rinf := by
  let Inv : Set (List ℕ) × (ℕ → ℕ) → Prop := fun p =>
    StrictMono p.2 ∧ p.2 0 = 0 ∧ StrongIdx T p.1 p.2 ∧ p.1 ⊆ R0 ∧ ∀ k, ∃ l, p.2 k = a0 l
  have step : ∀ (m : ℕ) (p : {p // Inv p}), ∃ p' : {p // Inv p},
      (∀ k ≤ m, p'.1.2 k = p.1.2 k) ∧ p'.1.1 ⊆ p.1.1 ∧
      (∀ s ∈ p.1.1, s.length ≤ p.1.2 m → s ∈ p'.1.1) ∧
      ∀ U, U ⊆ p.1.1 → (∀ u ∈ U, u.length ≤ p.1.2 m) → Homog T c (p.1.2 m) U p'.1.1 := by
    intro m p
    obtain ⟨ha, h0, hR, hRsub, hrange⟩ := p.2
    obtain ⟨R', e, he, hae, hR', hsub, hkeep, hG⟩ := stage hT c m ha h0 hR
    refine ⟨⟨(R', e), he, (hae 0 (Nat.zero_le _)).trans h0, hR', hsub.trans hRsub,
      fun k => ?_⟩, hae, hsub, hkeep, hG⟩
    obtain ⟨l, hl⟩ := strongIdx_range_sub hR hR' hsub k
    obtain ⟨l', hl'⟩ := hrange l
    exact ⟨l', hl.trans hl'⟩
  choose f hf using step
  let init : {p // Inv p} := ⟨(R0, a0), ha0, h00, hR0, subset_rfl, fun k => ⟨k, rfl⟩⟩
  let seq : ℕ → {p // Inv p} := fun m => Nat.rec init (fun k p => f k p) m
  have hseq : ∀ m, seq (m + 1) = f m (seq m) := fun m => rfl
  let aa : ℕ → ℕ → ℕ := fun m => (seq m).1.2
  let RR : ℕ → Set (List ℕ) := fun m => (seq m).1.1
  have hInv : ∀ m, StrictMono (aa m) ∧ aa m 0 = 0 ∧ StrongIdx T (RR m) (aa m) ∧ RR m ⊆ R0 ∧
      ∀ k, ∃ l, aa m k = a0 l := fun m => (seq m).2
  have hstep : ∀ m, (∀ k ≤ m, aa (m + 1) k = aa m k) ∧ RR (m + 1) ⊆ RR m ∧
      (∀ s ∈ RR m, s.length ≤ aa m m → s ∈ RR (m + 1)) ∧
      ∀ U, U ⊆ RR m → (∀ u ∈ U, u.length ≤ aa m m) → Homog T c (aa m m) U (RR (m + 1)) :=
    fun m => by
      have := hf m (seq m)
      rw [← hseq] at this
      exact this
  have hagr : ∀ k m, k ≤ m → aa m k = aa k k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih => rw [(hstep m).1 k hkm, ih]
  have hnest : ∀ k m, k ≤ m → RR m ⊆ RR k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m hkm ih => exact ((hstep m).2.1).trans ih
  let A : ℕ → ℕ := fun k => aa k k
  have hA : StrictMono A := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h1 := (hInv (k + 1)).1 (Nat.lt_succ_self k)
    have h2 := (hstep k).1 k le_rfl
    show aa k k < aa (k + 1) (k + 1)
    rw [← h2]; exact h1
  have hfront : ∀ k m, k ≤ m → ∀ s ∈ RR k, s.length = A k → s ∈ RR m := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun s hs _ => hs
    | succ m hkm ih =>
      intro s hs hl
      refine (hstep m).2.2.1 s (ih s hs hl) ?_
      rw [hl]
      show aa k k ≤ aa m m
      rw [← hagr k m hkm]
      exact (hInv m).1.monotone hkm
  let Rinf : Set (List ℕ) := {s | ∃ m, s ∈ RR m ∧ s.length = A m}
  have hinS : ∀ s n, s ∈ Rinf → s.length = A n → s ∈ RR n := by
    rintro s n ⟨m, hm, hl⟩ hl'
    obtain rfl : m = n := hA.injective (hl.symm.trans hl')
    exact hm
  have hsubAll : ∀ m, Rinf ⊆ RR m := by
    rintro m s ⟨k, hk, hl⟩
    rcases le_total k m with h | h
    · exact hfront k m h s hk hl
    · exact hnest m k h hk
  have hstrong : StrongIdx T Rinf A := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro s ⟨m, hm, -⟩
      exact ((hInv m).2.2.1).subset hm
    · rintro s ⟨m, -, hl⟩
      exact ⟨m, hl⟩
    · intro n
      obtain ⟨s, hs, hl⟩ := ((hInv n).2.2.1).level_nonempty n
      exact ⟨s, ⟨n, hs, hl⟩, hl⟩
    · intro n s hs hl t ht
      have hsn : s ∈ RR n := hinS s n hs hl
      have hsn1 : s ∈ RR (n + 1) := hfront n (n + 1) (by omega) s hsn hl
      have hl1 : s.length = aa (n + 1) n := by
        rw [(hstep n).1 n le_rfl]; exact hl
      obtain ⟨q, ⟨hq, hql, htq⟩, huniq⟩ := ((hInv (n + 1)).2.2.1).succ n s hsn1 hl1 t ht
      refine ⟨q, ⟨⟨n + 1, hq, hql⟩, hql, htq⟩, ?_⟩
      rintro q' ⟨hq', hql', htq'⟩
      exact huniq q' ⟨hinS q' (n + 1) hq' hql', hql', htq'⟩
    · rintro s ⟨m, hm, hl⟩ k hk
      have hkm : k < m := hA.lt_iff_lt.1 (by rw [hl] at hk; exact hk)
      have hk' : aa m k = A k := hagr k m hkm.le
      obtain ⟨p, hp, hpl, hps⟩ := ((hInv m).2.2.1).closed s hm k (by rw [hk']; exact hk)
      rw [hk'] at hpl
      exact ⟨p, ⟨k, hnest k m hkm.le hp, hpl⟩, hpl, hps⟩
  refine ⟨Rinf, A, hA, (hInv 0).2.1, hstrong, (hsubAll 0).trans (hInv 0).2.2.2.1,
    fun k => (hInv k).2.2.2.2 k, ?_⟩
  intro m U hU hUl
  have hUm : U ⊆ RR m := fun u hu => by
    obtain ⟨k, hk, hl⟩ := hU hu
    have hkm : k ≤ m := hA.le_iff_le.1 (hl ▸ hUl u hu)
    exact hfront k m hkm u hk hl
  exact ((hstep m).2.2.2 U hUm hUl).mono (hsubAll (m + 1))

end Fusion

/-! ## Restriction and the level of an extension -/

section Restrict

/-- The first `n` levels of an `(n+1)`-level strong subtree form an `n`-level strong subtree. -/
theorem StrongIdxN.restrict {R V : Set (List ℕ)} {n : ℕ} {b : ℕ → ℕ}
    (hb : StrictMonoOn b (Set.Iio (n + 1))) (hV : StrongIdxN R V (n + 1) b) (hn : 1 ≤ n) :
    StrongIdxN R {v | v ∈ V ∧ v.length ≤ b (n - 1)} n b := by
  have hble : ∀ i j, i ≤ j → j < n + 1 → b i ≤ b j := fun i j hij hj => by
    rcases hij.lt_or_eq with h | rfl
    · exact (hb (Set.mem_Iio.2 (h.trans hj)) (Set.mem_Iio.2 hj) h).le
    · exact le_rfl
  refine ⟨fun v hv => hV.subset hv.1, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨hv, hle⟩
    obtain ⟨i, hi, hl⟩ := hV.level_mem v hv
    refine ⟨i, ?_, hl⟩
    by_contra h
    have hlt := hb (Set.mem_Iio.2 (show n - 1 < n + 1 by omega)) (Set.mem_Iio.2 hi)
      (show n - 1 < i by omega)
    omega
  · intro i hi
    obtain ⟨s, hs, hl⟩ := hV.level_nonempty i (by omega)
    exact ⟨s, ⟨hs, by rw [hl]; exact hble i (n - 1) (by omega) (by omega)⟩, hl⟩
  · rintro i hi s ⟨hs, -⟩ hl t ht
    obtain ⟨q, ⟨hqV, hql, htq⟩, hu⟩ := hV.succ i (by omega) s hs hl t ht
    refine ⟨q, ⟨⟨hqV, by rw [hql]; exact hble (i + 1) (n - 1) (by omega) (by omega)⟩, hql, htq⟩,
      ?_⟩
    rintro q' ⟨⟨hq'V, -⟩, hl', ht'⟩
    exact hu q' ⟨hq'V, hl', ht'⟩
  · rintro s ⟨hs, -⟩ i hi hlt
    obtain ⟨p, hp, hpl, hps⟩ := hV.closed s hs i (by omega) hlt
    exact ⟨p, ⟨hp, by rw [hpl]; exact hble i (n - 1) (by omega) (by omega)⟩, hpl, hps⟩

/-- The level `L` of an extension of `U` is the top level of `U`, so it is determined by `U`. -/
theorem isExt_level_unique (hT : IsFSTree T) {L L' : ℕ} {U W W' : Set (List ℕ)}
    (hW : IsExt T L U W) (hW' : IsExt T L' U W') : L = L' := by
  have hle : ∀ {L : ℕ} {W : Set (List ℕ)}, IsExt T L U W → ∀ u ∈ U, u.length ≤ L := by
    rintro L W ⟨k, b, -, -, -, -, hU⟩ u hu
    rw [← hU] at hu; exact hu.2
  obtain ⟨-, ⟨u, hu, hul⟩, -⟩ := ext_facts hT hW
  obtain ⟨-, ⟨u', hu', hul'⟩, -⟩ := ext_facts hT hW'
  have h1 := hle hW' u hu
  have h2 := hle hW u' hu'
  omega

end Restrict

/-! ## The induction -/

section Induction

/-- **Milliken's theorem relative to a strong subtree.** Inside any strong subtree `R₀` of an FS
tree `T` (level enumeration `a₀`, `a₀ 0 = 0`), every colouring of sets of nodes is constant on the
`n`-subtrees of some rooted strong subtree `R ⊆ R₀` of `T`. -/
def MTrel (n : ℕ) : Prop :=
  ∀ (r : ℕ) (T : Set (List ℕ)), IsFSTree T → ∀ (R0 : Set (List ℕ)) (a0 : ℕ → ℕ),
    StrictMono a0 → a0 0 = 0 → StrongIdx T R0 a0 → ∀ c : Set (List ℕ) → Fin r,
      ∃ (R : Set (List ℕ)) (a : ℕ → ℕ), StrictMono a ∧ StrongIdx T R a ∧ R ⊆ R0 ∧
        (∃ x ∈ R, ∀ s ∈ R, x <+: s) ∧ ∃ j : Fin r, ∀ S ∈ SubN R n, c S = j

theorem mt_of_mtrel {n : ℕ} (h : MTrel n) : MT n := by
  intro r T hT c
  obtain ⟨R, a, ha, hR, -, hroot, j, hj⟩ :=
    h r T hT T id strictMono_id rfl (strongIdx_self hT) c
  exact ⟨R, a, ha, hR, hroot, j, hj⟩

/-- **Base case `n = 1`**: `SS 1` inside `R₀` (`ss_cone`), then the cone above one node. -/
theorem mtrel_one : MTrel 1 := by
  intro r T hT R0 a0 ha0 h00 hR0 c
  have hx0 : [] ∈ R0 := by
    obtain ⟨s, hs, hl⟩ := hR0.level_nonempty 0
    rw [h00] at hl
    rwa [List.length_eq_zero_iff.1 hl] at hs
  obtain ⟨R, b, hb, hR, hRsub, j, hj⟩ := ss_cone ss_one (T := fun _ : Fin 1 => T)
    (fun _ => hT) ha0 (S := fun _ => R0) (fun _ => hR0) (x := fun _ => []) (fun _ => hx0)
    (fun _ => by simp [h00]) (fun y => c {y 0})
  have hmono : StrictMono (fun k => a0 (b k)) := ha0.comp hb
  obtain ⟨x, hx, hxl⟩ := (hR 0).level_nonempty 0
  refine ⟨Cone (R 0) x, fun n => a0 (b (0 + n)), fun m n hmn => hmono (by omega),
    (hR 0).cone hT hmono hx (m := 0) hxl, fun s hs => (hRsub 0 s hs.1).1,
    ⟨x, ⟨hx, List.prefix_refl _⟩, fun s hs => hs.2⟩, j, ?_⟩
  intro S' hS'
  obtain ⟨y, hy, rfl⟩ := subN_one hS'
  have := hj (fun _ => y) ⟨y.length, fun i => by rw [Subsingleton.elim i 0]; exact ⟨hy.1, rfl⟩⟩
  simpa using this

/-- **Induction step `n → n + 1`** (`n ≥ 1`): fuse inside `R₀`, colour every set `U` of nodes of
`R∞` by the colour of its extensions in `R∞`, and apply `MTrel n` inside `R∞`. An `(n+1)`-subtree
`V` of the result extends its first `n` levels `U` (an `n`-subtree), so `c V` is the colour of `U`. -/
theorem mtrel_succ {n : ℕ} (hn : 1 ≤ n) (ih : MTrel n) : MTrel (n + 1) := by
  classical
  intro r T hT R0 a0 ha0 h00 hR0 c
  obtain ⟨Rinf, A, hA, hA0, hRinf, hsub, -, hH⟩ := fusion hT c ha0 h00 hR0
  let c' : Set (List ℕ) → Fin r := fun U =>
    if h : ∃ W L, IsExt T L U W ∧ W ⊆ Rinf then c h.choose else c U
  obtain ⟨R, a, ha, hR, hRsub, hroot, j, hj⟩ := ih r T hT Rinf A hA hA0 hRinf c'
  refine ⟨R, a, ha, hR, hRsub.trans hsub, hroot, j, ?_⟩
  rintro V ⟨b, hb, hVR, x, hx, hxV⟩
  have hb' : StrictMonoOn b (Set.Iio n) :=
    hb.mono fun i hi => Set.mem_Iio.2 (Nat.lt_succ_of_lt (Set.mem_Iio.1 hi))
  obtain ⟨v0, hv0, hv0l⟩ := hVR.level_nonempty (n - 1) (by omega)
  set U := {v | v ∈ V ∧ v.length ≤ b (n - 1)} with hUdef
  have hxU : x ∈ U := ⟨hx, by rw [← hv0l]; exact (hxV v0 hv0).length_le⟩
  have hUsub : U ∈ SubN R n := ⟨b, hb', hVR.restrict hb hn, x, hxU, fun s hs => hxV s hs.1⟩
  have hcU : c' U = j := hj U hUsub
  have hVT : StrongIdxN T V (n + 1) b := StrongIdxN.trans hT ha hb hR hVR
  have hext : IsExt T (b (n - 1)) U V := ⟨n, b, hn, hb, hVT, rfl, rfl⟩
  have hVinf : V ⊆ Rinf := fun v hv => hRsub (hVR.subset hv)
  obtain ⟨m, hm⟩ := hRinf.level_mem v0 (hVinf hv0)
  have hL : b (n - 1) = A m := hv0l.symm.trans hm
  have hHom := hH m U (fun u hu => hVinf hu.1) (fun u hu => hL ▸ hu.2)
  have hex : ∃ W L, IsExt T L U W ∧ W ⊆ Rinf := ⟨V, b (n - 1), hext, hVinf⟩
  have hc' : c' U = c hex.choose := by simp only [c', hex, ↓reduceDIte]
  obtain ⟨L', hW, hWsub⟩ := hex.choose_spec
  have hLL : L' = b (n - 1) := isExt_level_unique hT hW hext
  rw [hLL, hL] at hW
  rw [hL] at hext
  rw [← hcU, hc']
  exact hHom V _ hext hVinf hW hWsub

theorem mtrel_all : ∀ n, 1 ≤ n → MTrel n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact mtrel_one
  | succ n hn ih => exact mtrel_succ hn ih

/-- **Milliken's tree theorem in the `List ℕ` model**, for every `n ≥ 1`. -/
theorem mt_all : ∀ n, 0 < n → MT n := fun n hn => mt_of_mtrel (mtrel_all n hn)

end Induction

end TuriMath.MillikenTree.Lemmas
