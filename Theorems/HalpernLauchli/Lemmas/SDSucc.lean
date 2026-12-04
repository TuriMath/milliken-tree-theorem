import Theorems.HalpernLauchli.Lemmas.Fusion
import Theorems.HalpernLauchli.Lemmas.BranchColour

/-!
# Halpern–Läuchli, Lemma 5d: `SD d → SD (d+1)` (Unger Claims 5–6, final construction)

See the design notes on issue #7 and the repaired fusion in `Fusion.lean`.
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

section Aux

variable {d r : ℕ} {T S : Fin d → Set (List ℕ)} {a : ℕ → ℕ}

theorem strong_ext {T S : Set (List ℕ)} (hT : IsFSTree T) (hS : StrongIdx T S a) {s : List ℕ}
    (hs : s ∈ S) {k k' : ℕ} (hl : s.length = a k) (hkk : k ≤ k') :
    ∃ s' ∈ S, s'.length = a k' ∧ s <+: s' := by
  rcases hkk.lt_or_eq with h | rfl
  · obtain ⟨t, ht⟩ := exists_immSucc hT (hS.subset hs)
    obtain ⟨q, hq, hql, htq⟩ := hS.ext_level hT hs hl ht k' h
    exact ⟨q, hq, hql, ht.2.1.1.trans htq⟩
  · exact ⟨s, hs, hl, List.prefix_refl _⟩

/-- Density at a higher level of a strong subtree gives density at a lower one. -/
theorem isDense_anti_S (hT : ∀ i, IsFSTree (T i)) (hS : ∀ i, StrongIdx (T i) (S i) a)
    {y : Fin d → List ℕ} {k k' : ℕ} (hkk : k ≤ k') {X : Fin d → Set (List ℕ)}
    (h : IsDense S y (a k') X) : IsDense S y (a k) X := by
  refine ⟨h.1, fun t ht hab => ?_⟩
  have : ∀ i, ∃ s' ∈ S i, s'.length = a k' ∧ t i <+: s' := fun i =>
    strong_ext (hT i) (hS i) (ht i).1 (ht i).2 hkk
  choose t' ht'1 ht'2 ht'3 using this
  obtain ⟨z, hz1, hz2⟩ := h.2 t' (fun i => ⟨ht'1 i, ht'2 i⟩) (fun i => (hab i).trans (ht'3 i))
  exact ⟨z, hz1, fun i => (ht'3 i).trans (hz2 i)⟩

/-- `DS_d` with level matrices inside a cone (level-matrix form of `ds_cone`). -/
theorem dsLev_cone (hDS : DSLev d) (hT : ∀ i, IsFSTree (T i)) (ha : StrictMono a)
    (hS : ∀ i, StrongIdx (T i) (S i) a) {x : Fin d → List ℕ} (hx : ∀ i, x i ∈ S i)
    (hxl : ∀ i, (x i).length = a 0) (c : (Fin d → List ℕ) → Fin r) :
    ∃ y : Fin d → List ℕ, (∀ i, y i ∈ S i ∧ x i <+: y i) ∧
      ∀ k, ∃ X : Fin d → Set (List ℕ), IsDense S y (a k) X ∧ Mono c X ∧
        ∃ l, ∀ i, X i ⊆ TLevel (S i) (a l) := by
  have hW : ∀ i, IsFSTree (ResX a (x i) (S i)) := fun i =>
    isFSTree_resX (hT i) ha (hS i) (hx i) (hxl i).symm
  obtain ⟨y', hy', hk⟩ := hDS r (fun i => ResX a (x i) (S i)) hW
    (fun y => c fun i => psiX (x i) (y i))
  have hF : ∀ i, ∀ u ∈ ResX a (x i) (S i), _ := fun i u hu => resX_psi (S := S i) (hxl i).symm hu
  refine ⟨fun i => psiX (x i) (y' i), fun i => ⟨(hF i _ (hy' i)).1, (hF i _ (hy' i)).2.1⟩, fun k => ?_⟩
  obtain ⟨X', hd, ⟨j, hj⟩, l, hl⟩ := hk k
  refine ⟨fun i => psiX (x i) '' X' i, ⟨fun i s ⟨u, hu, hs⟩ => ?_, ?_⟩, ⟨j, ?_⟩, l, ?_⟩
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
  · rintro i _ ⟨u, hu, rfl⟩
    have h1 := hl i hu
    have h2 := resX_psi (S := S i) (hxl i).symm (hd.1 i hu)
    exact ⟨h2.1, by rw [h2.2.2.1, h1.2]⟩

end Aux

/-! ## Branch colourings -/

/-- The index `n` with `A n = l` (a junk value if there is none). -/
noncomputable def idx (A : ℕ → ℕ) (l : ℕ) : ℕ := sInf {n | A n = l}

theorem idx_A {A : ℕ → ℕ} (hA : StrictMono A) (n : ℕ) : idx A (A n) = n := by
  unfold idx
  have : {m | A m = A n} = {n} := by ext m; simp [hA.injective.eq_iff]
  rw [this]; exact csInf_singleton n

/-- The colouring `f_b(x̄) = c(x̄, b↾(n-1))`, where `x̄` sits on the `S`-level `n` (so on the
`T`-level `A n`); `i0` is any coordinate. -/
noncomputable def fb {d r : ℕ} (A : ℕ → ℕ) (i0 : Fin d)
    (c : (Fin d → List ℕ) → List ℕ → Fin r) (b : ℕ → ℕ) (y : Fin d → List ℕ) : Fin r :=
  c y (pre b (idx A (y i0).length - 1))

theorem pre_eq_of_prefix {b : ℕ → ℕ} {t : List ℕ} {n : ℕ} (h : t <+: pre b n) :
    t = pre b t.length := by
  have h1 : t = (pre b n).take t.length := (List.prefix_iff_eq_take.1 h)
  have hl : t.length ≤ n := by simpa [pre_length] using h.length_le
  have : pre b t.length <+: pre b n := pre_prefix hl
  have h2 := List.prefix_iff_eq_take.1 this
  rw [pre_length] at h2
  exact h1.trans h2.symm

section Colour

variable {d r : ℕ} {T S : Fin d → Set (List ℕ)} {A : ℕ → ℕ}

/-- `P(x̄, f_b)`: a tuple `x̄ ∈ ∏ Sᵢ` such that for every level there is a dense monochromatic level
matrix of one fixed colour `ι` above it. -/
theorem exists_P (hDS : DSLev d) (hT : ∀ i, IsFSTree (T i)) (hA : StrictMono A) (hA0 : A 0 = 0)
    (hS : ∀ i, StrongIdx (T i) (S i) A) (i0 : Fin d)
    (c : (Fin d → List ℕ) → List ℕ → Fin r) (b : ℕ → ℕ) :
    ∃ y : Fin d → List ℕ, (∀ i, y i ∈ S i) ∧ ∃ ι : Fin r, ∀ k, ∃ X : Fin d → Set (List ℕ),
      IsDense S y (A k) X ∧ (∀ z, (∀ i, z i ∈ X i) → fb A i0 c b z = ι) ∧
        ∃ l, ∀ i, X i ⊆ TLevel (S i) (A l) := by
  have hroot : ∀ i, ([] : List ℕ) ∈ S i := fun i => by
    obtain ⟨s, hs, hl⟩ := (hS i).level_nonempty 0
    rw [hA0] at hl
    rwa [← List.length_eq_zero_iff.1 hl]
  obtain ⟨y, hy, hk⟩ := dsLev_cone hDS hT hA hS (x := fun _ => []) hroot
    (fun i => by simp [hA0]) (fb A i0 c b)
  choose X hX using hk
  have hj : ∀ k, ∃ j : Fin r, ∀ z, (∀ i, z i ∈ X k i) → fb A i0 c b z = j := fun k => (hX k).2.1
  choose jj hjj using hj
  obtain ⟨ι, hι⟩ := Finite.exists_infinite_fiber jj
  have hinf : (jj ⁻¹' {ι}).Infinite := Set.infinite_coe_iff.1 hι
  refine ⟨y, fun i => (hy i).1, ι, fun k => ?_⟩
  obtain ⟨k', hk', hkk⟩ := hinf.exists_gt k
  have hk'' : jj k' = ι := hk'
  obtain ⟨l, hl⟩ := (hX k').2.2
  exact ⟨X k', isDense_anti_S hT hS hkk.le (hX k').1, fun z hz => (hjj k' z hz).trans hk'', l, hl⟩

end Colour

/-! ## The nested matrices -/

section Nest

variable {d r : ℕ} {T S : Fin d → Set (List ℕ)} {U : Set (List ℕ)} {A : ℕ → ℕ}

/-- Nested matrices (Unger's `X^{j+1}`), over finitely many successors `u` of `t'`. -/
theorem nest (hT : ∀ i, IsFSTree (T i)) (hA : StrictMono A)
    (hS : ∀ i, StrongIdx (T i) (S i) A) (i0 : Fin d)
    (c : (Fin d → List ℕ) → List ℕ → Fin r) (ι : Fin r) {m : ℕ} {x' : Fin d → List ℕ}
    (hx' : ∀ i, x' i ∈ S i ∧ (x' i).length = A m)
    (hΦ : ∀ t ∈ U, ∀ n, t.length ≤ n → ∀ x : Fin d → List ℕ,
        (∀ i, x i ∈ S i ∧ (x i).length = A n) →
        ∀ σ : Fin d → List ℕ, (∀ i, IsImmSucc (T i) (x i) (σ i)) →
          ∃ j : Fin r, ∀ y ∈ LevProd S, Above y σ → c y t = j)
    {Sig : Set (List ℕ)} (hSig : Sig.Finite)
    (hB : ∀ u ∈ Sig, ∃ b, IsBranch U b ∧ u = pre b (A m + 1) ∧ ∀ K, ∃ Y : Fin d → Set (List ℕ),
        IsDense S x' (A K) Y ∧ (∀ z, (∀ i, z i ∈ Y i) → fb A i0 c b z = ι) ∧
          ∃ l, ∀ i, Y i ⊆ TLevel (S i) (A l)) :
    ∃ h, ∃ X : Fin d → Set (List ℕ), (∀ i, X i ⊆ TLevel (S i) (A h)) ∧
      (∀ τ : Fin d → List ℕ, (∀ i, τ i ∈ TLevel (S i) (A (m + 1))) → Above τ x' →
        ∃ y, (∀ i, y i ∈ X i) ∧ Above y τ) ∧
      ∀ u ∈ Sig, ∃ s ∈ U, u <+: s ∧ ∀ y ∈ LevProd S, ∀ w : Fin d → List ℕ,
        (∀ i, w i ∈ X i) → Above y w → c y s = ι := by
  have key : ∀ F : Finset (List ℕ), (↑F : Set (List ℕ)) ⊆ Sig →
      ∃ h, ∃ X : Fin d → Set (List ℕ), (∀ i, X i ⊆ TLevel (S i) (A h)) ∧
      (∀ τ : Fin d → List ℕ, (∀ i, τ i ∈ TLevel (S i) (A (m + 1))) → Above τ x' →
        ∃ y, (∀ i, y i ∈ X i) ∧ Above y τ) ∧
      ∀ u ∈ F, ∃ s ∈ U, u <+: s ∧ ∀ y ∈ LevProd S, ∀ w : Fin d → List ℕ,
        (∀ i, w i ∈ X i) → Above y w → c y s = ι := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · intro _
      exact ⟨m + 1, fun i => TLevel (S i) (A (m + 1)), fun i => subset_rfl,
        fun τ hτ _ => ⟨τ, hτ, fun i => List.prefix_refl _⟩, by simp⟩
    · intro u F hu ih hsub
      have huS : u ∈ Sig := hsub (Finset.mem_insert_self _ _)
      obtain ⟨h, X, hXl, hXd, hXs⟩ := ih (fun v hv => hsub (Finset.mem_insert_of_mem hv))
      obtain ⟨b, hb, hub, hY⟩ := hB u huS
      obtain ⟨Y, hYd, hYc, l, hYl⟩ := hY (max h (A m + 2))
      have hmK : m ≤ max h (A m + 2) := by have : m ≤ A m := hA.id_le m; omega
      have hKl : max h (A m + 2) ≤ l := by
        choose e he1 he2 he3 using fun i =>
          strong_ext (hT i) (hS i) (hx' i).1 (hx' i).2 hmK
        obtain ⟨y, hy1, hy2⟩ := hYd.2 e (fun i => ⟨he1 i, he2 i⟩) he3
        have h1 := (hy2 i0).length_le
        rw [he2 i0, (hYl i0 (hy1 i0)).2] at h1
        exact hA.le_iff_le.1 h1
      have hl2 : A m + 2 ≤ l := (le_max_right _ _).trans hKl
      have hhl : h ≤ l := (le_max_left _ _).trans hKl
      refine ⟨l, fun i => {y | y ∈ Y i ∧ ∃ w ∈ X i, w <+: y}, fun i y hy => hYl i hy.1, ?_, ?_⟩
      · intro τ hτ hab
        obtain ⟨ū, hū1, hū2⟩ := hXd τ hτ hab
        choose v hv1 hv2 hv3 using fun i =>
          strong_ext (hT i) (hS i) (hXl i (hū1 i)).1 (hXl i (hū1 i)).2 (le_max_left h (A m + 2))
        obtain ⟨y, hy1, hy2⟩ := hYd.2 v (fun i => ⟨hv1 i, hv2 i⟩)
          (fun i => ((hab i).trans (hū2 i)).trans (hv3 i))
        exact ⟨y, fun i => ⟨hy1 i, ū i, hū1 i, (hv3 i).trans (hy2 i)⟩,
          fun i => (hū2 i).trans ((hv3 i).trans (hy2 i))⟩
      · intro v hv
        rcases Finset.mem_insert.1 hv with hvu | hvF
        · rw [hvu]
          refine ⟨pre b (l - 1), hb _, ?_, ?_⟩
          · rw [hub]; exact pre_prefix (by omega)
          · intro y hy w' hw' hyw
            have hwl : ∀ i, w' i ∈ S i ∧ (w' i).length = A l := fun i => hYl i (hw' i).1
            have hfb : fb A i0 c b w' = ι := hYc w' (fun i => (hw' i).1)
            unfold fb at hfb
            rw [(hwl i0).2, idx_A hA] at hfb
            have hmem : ∀ i, (w' i).take (A (l - 1)) ∈ S i := fun i =>
              StrongIdx.take_mem hA (hS i) (hwl i).1 (hwl i).2 (Nat.sub_le l 1)
            have hn : ∀ i, A (l - 1) < (w' i).length := fun i => by
              rw [(hwl i).2]; exact hA (by omega)
            obtain ⟨j, hj⟩ := hΦ (pre b (l - 1)) (hb _) (l - 1) (by rw [pre_length])
              (fun i => (w' i).take (A (l - 1)))
              (fun i => ⟨hmem i, by
                rw [List.length_take, (hwl i).2]; exact min_eq_left (hA.monotone (Nat.sub_le l 1))⟩)
              (fun i => (w' i).take (A (l - 1) + 1))
              (fun i => immSucc_take (hT i) ((hS i).subset (hwl i).1) (hn i))
            have hlev : w' ∈ LevProd S := ⟨A l, fun i => hYl i (hw' i).1⟩
            have h1 := hj y hy (fun i => (List.take_prefix _ _).trans (hyw i))
            have h2 := hj w' hlev (fun i => List.take_prefix _ _)
            rw [h1, ← h2]; exact hfb
        · obtain ⟨s, hsU, hus, hs⟩ := hXs v hvF
          refine ⟨s, hsU, hus, fun y hy w hw hyw => ?_⟩
          choose ū hū1 hū2 using fun i => (hw i).2
          exact hs y hy ū hū1 (fun i => (hū2 i).trans (hyw i))
  obtain ⟨h, X, hXl, hXd, hX⟩ := key hSig.toFinset (fun v hv => hSig.mem_toFinset.1 hv)
  exact ⟨h, X, hXl, hXd, fun u hu => hX u (hSig.mem_toFinset.2 hu)⟩

end Nest

/-! ## The core: `SD_d` gives a dense monochromatic product with one extra tree -/

section Core

theorem immSucc_of_len {T : Set (List ℕ)} {x σ : List ℕ} (hσ : σ ∈ T) (hx : x <+: σ)
    (hl : σ.length = x.length + 1) : IsImmSucc T x σ := by
  refine ⟨hσ, strictPrefix_of hx (by omega), ?_⟩
  rintro ⟨r, -, h1, h2⟩
  have a1 := lt_of_strictPrefix h1
  have a2 := lt_of_strictPrefix h2
  omega

theorem isDense_above {d : ℕ} {S : Fin d → Set (List ℕ)} {y z : Fin d → List ℕ}
    (hyz : ∀ i, y i <+: z i) {k : ℕ} {X : Fin d → Set (List ℕ)} (hX : IsDense S y k X) :
    IsDense S z k (fun i => {w | w ∈ X i ∧ z i <+: w}) := by
  refine ⟨fun i w hw => hX.1 i hw.1, fun t ht hab => ?_⟩
  obtain ⟨w, hw1, hw2⟩ := hX.2 t ht (fun i => (hyz i).trans (hab i))
  exact ⟨w, fun i => ⟨hw1 i, (hab i).trans (hw2 i)⟩, hw2⟩

variable {d r : ℕ} {T : Fin d → Set (List ℕ)}

theorem core (hSD : SD d) (i0 : Fin d) (hT : ∀ i, IsFSTree (T i)) {U : Set (List ℕ)}
    (hU : IsFSTree U) (c : (Fin d → List ℕ) → List ℕ → Fin r) :
    ∃ (x : Fin d → List ℕ) (t' : List ℕ) (k : ℕ), (∀ i, x i ∈ T i) ∧ t' ∈ U ∧
      (∀ i, (x i).length < k) ∧ t'.length < k ∧
      ∃ (W : Fin d → Set (List ℕ)) (Wd : Set (List ℕ)), IsDense T x k W ∧ Wd ⊆ U ∧
        (∀ u ∈ TLevel U k, t' <+: u → ∃ s ∈ Wd, u <+: s) ∧
        ∃ ι : Fin r, ∀ y : Fin d → List ℕ, (∀ i, y i ∈ W i) → ∀ s ∈ Wd, c y s = ι := by
  have hDSL := dsLev_of_sdLev (sdLev_of_sd hSD)
  have hSS := ss_of_sd hSD
  obtain ⟨S, A, hA, hA0, hS, hΦ⟩ := fusion hSS hT hU c
  choose xb hxb ιb hP using fun b => exists_P hDSL hT hA hA0 hS i0 c b
  obtain ⟨gi, hgi⟩ := exists_injective_nat ((Fin d → List ℕ) × Fin r)
  obtain ⟨t, htU, D, hD1, hD2, j, hD3⟩ := claim6 hU (fun b => gi (xb b, ιb b))
  obtain ⟨s0, hs0, -⟩ := hD2 t htU (List.prefix_refl _)
  obtain ⟨b0, -, -, hb0⟩ := hD3 s0 hs0
  have hsame : ∀ b, gi (xb b, ιb b) = j → xb b = xb b0 ∧ ιb b = ιb b0 := fun b hb => by
    have := hgi (hb.trans hb0.symm)
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  choose nn hnn using fun i => (hS i).level_mem _ (hxb b0 i)
  set m : ℕ := t.length + ∑ i, nn i with hm
  have hnm : ∀ i, nn i ≤ m := fun i => by
    have := Finset.single_le_sum (f := nn) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hmA : m ≤ A m := hA.id_le m
  choose x' hx'1 hx'2 hx'3 using fun i =>
    strong_ext (hT i) (hS i) (hxb b0 i) (hnn i) (hnm i)
  obtain ⟨t', ⟨ht'U, ht'l⟩, htt'⟩ := exists_level_ext hU htU (l := A m) (by omega)
  set Sig : Set (List ℕ) := {u | u ∈ U ∧ u.length = A m + 1 ∧ t' <+: u} with hSigdef
  have hSig : Sig.Finite := (tlevel_finite hU (A m + 1)).subset fun u hu => ⟨hu.1, hu.2.1⟩
  have hB : ∀ u ∈ Sig, ∃ b, IsBranch U b ∧ u = pre b (A m + 1) ∧ ∀ K, ∃ Y : Fin d → Set (List ℕ),
        IsDense S x' (A K) Y ∧ (∀ z, (∀ i, z i ∈ Y i) → fb A i0 c b z = ιb b0) ∧
          ∃ l, ∀ i, Y i ⊆ TLevel (S i) (A l) := by
    intro u hu
    obtain ⟨s', hs'D, hus'⟩ := hD2 u hu.1 (htt'.trans hu.2.2)
    obtain ⟨b, hb1, hb2, hb3⟩ := hD3 s' hs'D
    have hus'' : u <+: pre b s'.length := by rw [hb2]; exact hus'
    have hub : u = pre b (A m + 1) := by
      have := pre_eq_of_prefix hus''
      rwa [hu.2.1] at this
    obtain ⟨hbx, hbι⟩ := hsame b hb3
    refine ⟨b, hb1, hub, fun K => ?_⟩
    obtain ⟨X, hXd, hXc, l, hXl⟩ := hP b K
    rw [hbx] at hXd
    rw [hbι] at hXc
    exact ⟨_, isDense_above hx'3 hXd, fun z hz => hXc z fun i => (hz i).1,
      l, fun i w hw => hXl i hw.1⟩
  obtain ⟨h, X, hXl, hXd, hXs⟩ := nest hT hA hS i0 c (ιb b0) (fun i => ⟨hx'1 i, hx'2 i⟩) hΦ hSig hB
  refine ⟨x', t', A m + 1, fun i => (hS i).subset (hx'1 i), ht'U, fun i => by rw [hx'2 i]; omega,
    by omega, X, {s | s ∈ U ∧ ∃ u ∈ Sig, u <+: s ∧ ∀ y ∈ LevProd S, ∀ w : Fin d → List ℕ,
        (∀ i, w i ∈ X i) → Above y w → c y s = ιb b0}, ⟨fun i w hw => (hS i).subset (hXl i hw).1, ?_⟩,
    fun s hs => hs.1, ?_, ιb b0, ?_⟩
  · intro σ hσ hab
    have hq : ∀ i, ∃ q, q ∈ S i ∧ q.length = A (m + 1) ∧ σ i <+: q := fun i =>
      ((hS i).succ m (x' i) (hx'1 i) (hx'2 i) (σ i)
        (immSucc_of_len (hσ i).1 (hab i) (by rw [(hσ i).2, hx'2 i]))).exists
    choose q hq1 hq2 hq3 using hq
    obtain ⟨y, hy1, hy2⟩ := hXd q (fun i => ⟨hq1 i, hq2 i⟩) (fun i => (hab i).trans (hq3 i))
    exact ⟨y, hy1, fun i => (hq3 i).trans (hy2 i)⟩
  · intro u hu htu
    obtain ⟨s, hsU, hus, hs⟩ := hXs u ⟨hu.1, hu.2, htu⟩
    exact ⟨s, ⟨hsU, u, ⟨hu.1, hu.2, htu⟩, hus, hs⟩, hus⟩
  · rintro y hy s ⟨-, u, hu, -, hs⟩
    exact hs y ⟨A h, fun i => hXl i (hy i)⟩ y hy fun i => List.prefix_refl _

end Core

/-! ## `SD_d → SD_{d+1}` -/

/-- **Lemma 5d.** `SD_d` implies `SD_{d+1}` (Unger Claims 5–6). -/
theorem sd_succ {d : ℕ} (hSD : SD d) : SD (d + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact sd_one
  intro r T hT c
  obtain ⟨x, t', k, hxT, ht'U, hxk, ht'k, W, Wd, hWd, hWdU, hWdens, ι, hι⟩ :=
    core hSD ⟨0, hd⟩ (fun i => hT i.castSucc) (hT (Fin.last d))
      (fun y s => c (Fin.snoc (α := fun _ => List ℕ) y s))
  have hsnoc : ∀ (P : Fin (d + 1) → Prop),
      (∀ i, P i) ↔ (∀ i : Fin d, P i.castSucc) ∧ P (Fin.last d) :=
    fun P => Fin.forall_fin_succ'
  refine ⟨Fin.snoc (α := fun _ => List ℕ) x t', ?_, k, ?_,
    Fin.snoc (α := fun _ => Set (List ℕ)) W Wd, ⟨?_, ?_⟩, ι, ?_⟩
  · intro i
    revert i
    rw [hsnoc]
    simpa using ⟨hxT, ht'U⟩
  · rw [hsnoc]
    simpa using ⟨hxk, ht'k⟩
  · rw [hsnoc]
    simpa using ⟨hWd.1, hWdU⟩
  · intro t ht hab
    have h1 : ∀ i : Fin d, t i.castSucc ∈ TLevel (T i.castSucc) k := fun i => ht i.castSucc
    have h2 : t (Fin.last d) ∈ TLevel (T (Fin.last d)) k := ht (Fin.last d)
    have a1 : ∀ i : Fin d, x i <+: t i.castSucc := fun i => by simpa using hab i.castSucc
    have a2 : t' <+: t (Fin.last d) := by simpa using hab (Fin.last d)
    obtain ⟨y, hy1, hy2⟩ := hWd.2 (fun i => t i.castSucc) h1 a1
    obtain ⟨s, hs1, hs2⟩ := hWdens _ h2 a2
    refine ⟨Fin.snoc (α := fun _ => List ℕ) y s, ?_, ?_⟩
    · rw [hsnoc]; simpa using ⟨hy1, hs1⟩
    · intro i
      revert i
      rw [hsnoc]
      simpa using ⟨fun i => hy2 i, hs2⟩
  · intro y hy
    have h1 : ∀ i : Fin d, y i.castSucc ∈ W i := fun i => by simpa using hy i.castSucc
    have h2 : y (Fin.last d) ∈ Wd := by simpa using hy (Fin.last d)
    have := hι (fun i => y i.castSucc) h1 _ h2
    have e : y = Fin.snoc (α := fun _ => List ℕ) (fun i => y i.castSucc) (y (Fin.last d)) :=
      (Fin.snoc_init_self y).symm
    exact (congrArg c e).trans this

end TuriMath.HalpernLauchli.Lemmas
