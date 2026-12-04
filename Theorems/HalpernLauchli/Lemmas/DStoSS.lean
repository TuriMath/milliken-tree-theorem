import Theorems.HalpernLauchli.Lemmas.SDtoDS

/-!
# Halpern–Läuchli, Lemma 4: `DS_d ⇒ SS_d` (Unger Claim 4)

`ss_of_dsLev : DSLev d → SS d`, so with Lemmas 2–3 `SD d → SS d` (`ss_of_sd`).

Proof. Let `x̄` witness `DSLev` for `(T, c)`; for each `k` fix a monochromatic `k`-`x̄`-dense
level matrix `X k` (colour `col k`, level `L k`). Infinite pigeonhole gives a colour `jc` with
`K = {k | col k = jc}` infinite. Define explicitly `κ 0 < κ 1 < ⋯` in `K`, all above
`H = ∑ᵢ |xᵢ|`, with `L (κ n) < κ (n+1)`; put `λ n = L (κ n)` (strictly increasing, since density
forces `κ n ≤ L (κ n)`). Define stages `St i n ⊆ X (κ n) i` recursively: `St i 0 = {y0 i}` for a
point `y0 ∈ ∏ X (κ 0)` above `x̄`, and `St i (n+1)` is the image under the chosen extension
`ext n i` (a node of `X (κ (n+1)) i` above `t`, from density) of the immediate `Tᵢ`-successors `t`
of nodes of `St i n`. Then `Sᵢ = ⋃ₙ St i n` with level set `A = {λ n}` is a strong subtree, and
a level tuple of `S` lies in `∏ X (κ n)` for one `n`, hence has colour `jc`.
(The case `d = 0` is trivial and handled separately: there `λ` need not be increasing.)
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

theorem immSucc_length {T : Set (List ℕ)} (hT : IsFSTree T) {s t : List ℕ}
    (h : IsImmSucc T s t) : t.length = s.length + 1 := by
  obtain ⟨ht, ⟨hst, hne⟩, hno⟩ := h
  have hlt : s.length < t.length := hst.length_le.lt_of_ne fun e => hne (hst.eq_of_length e)
  by_contra hlen
  apply hno
  have hl : (t.take (s.length + 1)).length = s.length + 1 := by
    simp only [List.length_take]; omega
  refine ⟨t.take (s.length + 1), hT.prefix_closed t ht _ (List.take_prefix _ _),
    ⟨List.prefix_of_prefix_length_le hst (List.take_prefix _ _) (by omega), fun e => ?_⟩,
    ⟨List.take_prefix _ _, fun e => ?_⟩⟩
  · have := congrArg List.length e; omega
  · have := congrArg List.length e; omega

theorem exists_immSucc {T : Set (List ℕ)} (hT : IsFSTree T) {s : List ℕ} (hs : s ∈ T) :
    ∃ t, IsImmSucc T s t := by
  obtain ⟨a, ha⟩ := hT.no_max s hs
  refine ⟨s ++ [a], ha, ⟨List.prefix_append _ _, fun h => ?_⟩, ?_⟩
  · have := congrArg List.length h; simp at this
  · rintro ⟨r, -, h1, h2⟩
    have l1 := h1.1.length_le
    have l2 := h2.1.length_le
    simp only [List.length_append, List.length_singleton] at l2
    by_cases hr : r.length = s.length
    · exact h1.2 (h1.1.eq_of_length hr.symm)
    · exact h2.2 (h2.1.eq_of_length (by simp only [List.length_append, List.length_singleton]; omega))

theorem ss_of_dsLev {d : ℕ} (h : DSLev d) : SS d := by
  intro r T hT c
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun _ => ∅, Set.univ, Set.infinite_univ, fun i => i.elim0, c fun i => i.elim0,
      fun y _ => congrArg c (funext fun i => i.elim0)⟩
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨x, hx, hk⟩ := h r T hT c
  have hk' : ∀ k, ∃ (X : Fin d → Set (List ℕ)) (l : ℕ) (j : Fin r), IsDense T x k X ∧
      (∀ i, X i ⊆ TLevel (T i) l) ∧ ∀ y, (∀ i, y i ∈ X i) → c y = j := by
    intro k
    obtain ⟨X, hd, ⟨j, hj⟩, ⟨l, hl⟩⟩ := hk k
    exact ⟨X, l, j, hd, hl, hj⟩
  choose X L col hXd hXl hXc using hk'
  obtain ⟨jc, hjc⟩ := Finite.exists_infinite_fiber col
  have hK : (col ⁻¹' {jc}).Infinite := Set.infinite_coe_iff.1 hjc
  let H : ℕ := ∑ i, (x i).length
  have hH : ∀ i, (x i).length ≤ H := fun i =>
    Finset.single_le_sum (f := fun i => (x i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  -- extension of a level-`k` node above `xᵢ` into the level matrix
  have hextlvl : ∀ k, H ≤ k → ∀ i t0, t0 ∈ TLevel (T i) k → x i <+: t0 →
      ∃ z ∈ X k i, t0 <+: z := by
    intro k hkH i t0 ht0 hxt0
    have hl : ∀ j, ∃ t ∈ TLevel (T j) k, x j <+: t := fun j =>
      exists_level_ext (hT j) (hx j) (le_trans (hH j) hkH)
    choose e he using hl
    classical
    let t : Fin d → List ℕ := fun j => if j = i then t0 else e j
    have ht : ∀ j, t j ∈ TLevel (T j) k := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [t] using ht0
      · simpa [t, hji] using (he j).1
    have hab : Above t x := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [t] using hxt0
      · simpa [t, hji] using (he j).2
    obtain ⟨y, hy1, hy2⟩ := (hXd k).2 t ht hab
    refine ⟨y i, hy1 i, ?_⟩
    simpa [t] using hy2 i
  -- the sequence `κ`
  obtain ⟨nx, hnxK, hnxgt⟩ : ∃ nx : ℕ → ℕ, (∀ m, col (nx m) = jc) ∧ ∀ m, m < nx m := by
    have := fun m => hK.exists_gt m
    choose nx hnx1 hnx2 using this
    exact ⟨nx, hnx1, hnx2⟩
  obtain ⟨κ, hκ0, hκs⟩ : ∃ κ : ℕ → ℕ, κ 0 = nx H ∧ ∀ n, κ (n + 1) = nx (L (κ n) + H) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℕ) (nx H) (fun _ a => nx (L a + H)) n, rfl, fun _ => rfl⟩
  have hκcol : ∀ n, col (κ n) = jc := by
    intro n
    cases n with
    | zero => rw [hκ0]; exact hnxK _
    | succ n => rw [hκs]; exact hnxK _
  have hκH : ∀ n, H < κ n := by
    intro n
    cases n with
    | zero => rw [hκ0]; exact hnxgt _
    | succ n => rw [hκs]; have := hnxgt (L (κ n) + H); omega
  have hκL : ∀ n, L (κ n) < κ (n + 1) := fun n => by
    rw [hκs]; have := hnxgt (L (κ n) + H); omega
  have hLge : ∀ n, κ n ≤ L (κ n) := by
    intro n
    have hl : ∀ i, ∃ t ∈ TLevel (T i) (κ n), x i <+: t := fun i =>
      exists_level_ext (hT i) (hx i) (le_trans (hH i) (hκH n).le)
    choose e he using hl
    obtain ⟨y, hy1, hy2⟩ := (hXd (κ n)).2 e (fun i => (he i).1) (fun i => (he i).2)
    have h1 := (hy2 i0).length_le
    have h2 := (hXl (κ n) i0 (hy1 i0)).2
    have h3 := (he i0).1.2
    omega
  have hlam : StrictMono (fun n => L (κ n)) := strictMono_nat_of_lt_succ fun n => by
    have := hκL n; have := hLge (n + 1); show L (κ n) < L (κ (n + 1)); omega
  -- chosen extensions
  have hextfn : ∀ (n : ℕ) (i : Fin d) (t : List ℕ), ∃ z : List ℕ,
      t ∈ T i → x i <+: t → t.length ≤ κ (n + 1) → z ∈ X (κ (n + 1)) i ∧ t <+: z := by
    intro n i t
    by_cases hc : t ∈ T i ∧ x i <+: t ∧ t.length ≤ κ (n + 1)
    · obtain ⟨u, hu, htu⟩ := exists_level_ext (hT i) hc.1 hc.2.2
      obtain ⟨z, hz, huz⟩ := hextlvl (κ (n + 1)) (hκH (n + 1)).le i u hu (hc.2.1.trans htu)
      exact ⟨z, fun _ _ _ => ⟨hz, htu.trans huz⟩⟩
    · exact ⟨[], fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose ext hext using hextfn
  have hy0 : ∀ i, ∃ z ∈ X (κ 0) i, x i <+: z := by
    intro i
    obtain ⟨u, hu, hxu⟩ := exists_level_ext (hT i) (hx i) (le_trans (hH i) (hκH 0).le)
    obtain ⟨z, hz, huz⟩ := hextlvl (κ 0) (hκH 0).le i u hu hxu
    exact ⟨z, hz, hxu.trans huz⟩
  choose y0 hy0X hy0x using hy0
  -- the stages
  obtain ⟨St, hSt0, hSt1⟩ : ∃ St : Fin d → ℕ → Set (List ℕ), (∀ i, St i 0 = {y0 i}) ∧
      ∀ i n, St i (n + 1) = {q | ∃ s ∈ St i n, ∃ t, IsImmSucc (T i) s t ∧ q = ext n i t} :=
    ⟨fun i n => Nat.rec (motive := fun _ => Set (List ℕ)) {y0 i}
      (fun n S => {q | ∃ s ∈ S, ∃ t, IsImmSucc (T i) s t ∧ q = ext n i t}) n,
      fun _ => rfl, fun _ _ => rfl⟩
  have hextS : ∀ n i s, s ∈ X (κ n) i → x i <+: s → ∀ t, IsImmSucc (T i) s t →
      ext n i t ∈ X (κ (n + 1)) i ∧ t <+: ext n i t ∧ x i <+: ext n i t := by
    intro n i s hs hxs t ht
    have hlen := (hXl (κ n) i hs).2
    have htl := immSucc_length (hT i) ht
    have := hκL n
    have hxt : x i <+: t := hxs.trans ht.2.1.1
    have := hext n i t ht.1 hxt (by omega)
    exact ⟨this.1, this.2, hxt.trans this.2⟩
  have hinv : ∀ n i, ∀ s ∈ St i n, s ∈ X (κ n) i ∧ x i <+: s := by
    intro n
    induction n with
    | zero =>
      intro i s hs
      rw [hSt0] at hs
      rw [Set.mem_singleton_iff.1 hs]
      exact ⟨hy0X i, hy0x i⟩
    | succ n ih =>
      intro i s hs
      rw [hSt1] at hs
      obtain ⟨s', hs', t, ht, rfl⟩ := hs
      have := hextS n i s' (ih i s' hs').1 (ih i s' hs').2 t ht
      exact ⟨this.1, this.2.2⟩
  have hlevel : ∀ n i s, s ∈ St i n → s ∈ T i ∧ s.length = L (κ n) := fun n i s hs =>
    hXl (κ n) i (hinv n i s hs).1
  have hpred : ∀ n i, ∀ s ∈ St i (n + 1), ∃ s' ∈ St i n, s' <+: s := by
    intro n i s hs
    rw [hSt1] at hs
    obtain ⟨s', hs', t, ht, rfl⟩ := hs
    exact ⟨s', hs', ht.2.1.1.trans (hextS n i s' (hinv n i s' hs').1 (hinv n i s' hs').2 t ht).2.1⟩
  have hne : ∀ n i, (St i n).Nonempty := by
    intro n
    induction n with
    | zero => exact fun i => ⟨y0 i, by rw [hSt0]; rfl⟩
    | succ n ih =>
      intro i
      obtain ⟨s, hs⟩ := ih i
      obtain ⟨t, ht⟩ := exists_immSucc (hT i) (hlevel n i s hs).1
      exact ⟨ext n i t, by rw [hSt1]; exact ⟨s, hs, t, ht, rfl⟩⟩
  have hdown : ∀ b i, ∀ s ∈ St i b, ∀ a ≤ b, ∃ p ∈ St i a, p <+: s := by
    intro b
    induction b with
    | zero =>
      intro i s hs a ha
      obtain rfl : a = 0 := by omega
      exact ⟨s, hs, List.prefix_refl _⟩
    | succ b ih =>
      intro i s hs a ha
      by_cases hab : a = b + 1
      · subst hab; exact ⟨s, hs, List.prefix_refl _⟩
      · obtain ⟨s', hs', hps⟩ := hpred b i s hs
        obtain ⟨p, hp, hpp⟩ := ih i s' hs' a (by omega)
        exact ⟨p, hp, hpp.trans hps⟩
  refine ⟨fun i => {s | ∃ n, s ∈ St i n}, Set.range (fun n => L (κ n)),
    Set.infinite_range_of_injective hlam.injective, fun i => ?_, ⟨jc, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro s ⟨n, hn⟩
      exact (hlevel n i s hn).1
    · rintro s ⟨n, hn⟩
      exact ⟨n, (hlevel n i s hn).2.symm⟩
    · rintro m ⟨n, rfl⟩
      obtain ⟨s, hs⟩ := hne n i
      exact ⟨s, ⟨n, hs⟩, (hlevel n i s hs).2⟩
    · intro m n' hm hn hmn hcons s hs hsl t ht
      obtain ⟨a, rfl⟩ := hm
      obtain ⟨b, rfl⟩ := hn
      obtain ⟨c', hc'⟩ := hs
      beta_reduce at hmn hcons hsl
      have hab : a < b := hlam.lt_iff_lt.1 hmn
      have hb : b = a + 1 := by
        by_contra hne'
        have h1 : L (κ (a + 1)) < L (κ b) := hlam (show a + 1 < b by omega)
        have h2 := hcons (L (κ (a + 1))) ⟨a + 1, rfl⟩ (hlam (Nat.lt_succ_self a))
        omega
      subst hb
      obtain rfl : c' = a := hlam.injective (by
        show L (κ c') = L (κ a)
        rw [← (hlevel c' i s hc').2, hsl])
      have hmem : ext c' i t ∈ St i (c' + 1) := by
        rw [hSt1]; exact ⟨s, hc', t, ht, rfl⟩
      have hext' := hextS c' i s (hinv c' i s hc').1 (hinv c' i s hc').2 t ht
      refine ⟨ext c' i t, ⟨⟨c' + 1, hmem⟩, (hlevel _ i _ hmem).2, hext'.2.1⟩, ?_⟩
      rintro q' ⟨⟨e, he⟩, hql, htq'⟩
      obtain rfl : e = c' + 1 := hlam.injective (by
        show L (κ e) = L (κ (c' + 1))
        rw [← (hlevel e i q' he).2, hql])
      rw [hSt1] at he
      obtain ⟨s', hs', t', ht', rfl⟩ := he
      have hext'' := hextS c' i s' (hinv c' i s' hs').1 (hinv c' i s' hs').2 t' ht'
      have hl1 := immSucc_length (hT i) ht
      have hl2 := immSucc_length (hT i) ht'
      have hl3 := (hlevel c' i s' hs').2
      have hl4 := (hlevel c' i s hc').2
      have hpre : t <+: t' :=
        List.prefix_of_prefix_length_le htq' hext''.2.1 (by omega)
      rw [hpre.eq_of_length (by omega)]
    · intro s hs m hm hlt
      obtain ⟨b, hb⟩ := hs
      obtain ⟨a, rfl⟩ := hm
      have hbl := (hlevel b i s hb).2
      beta_reduce at hlt
      have hab : a < b := hlam.lt_iff_lt.1 (show L (κ a) < L (κ b) by omega)
      obtain ⟨p, hp, hpp⟩ := hdown b i s hb a hab.le
      exact ⟨p, ⟨a, hp⟩, (hlevel a i p hp).2, hpp⟩
  · rintro y ⟨n, hy⟩
    have hy' : ∀ i, ∃ m, y i ∈ St i m ∧ L (κ m) = n := fun i => by
      obtain ⟨⟨m, hm⟩, hl⟩ := hy i
      exact ⟨m, hm, by rw [← (hlevel m i _ hm).2, hl]⟩
    choose m hm1 hm2 using hy'
    have hall : ∀ i, m i = m i0 := fun i =>
      hlam.injective (show L (κ (m i)) = L (κ (m i0)) by rw [hm2, hm2])
    have hyX : ∀ i, y i ∈ X (κ (m i0)) i := fun i => by
      rw [← hall i]; exact (hinv _ i _ (hm1 i)).1
    rw [hXc (κ (m i0)) y hyX, hκcol]

/-- `SD_d ⇒ SS_d`. -/
theorem ss_of_sd {d : ℕ} (h : SD d) : SS d :=
  ss_of_dsLev (dsLev_of_sdLev (sdLev_of_sd h))

end TuriMath.HalpernLauchli.Lemmas
