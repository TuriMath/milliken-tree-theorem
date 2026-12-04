import Theorems.HalpernLauchli.Lemmas.Basic

/-!
# Halpern–Läuchli, Lemma 2: `SD_1` and the level-matrix form of `SD_d` (Unger Claims 1–2)

* `sd_one` : `SD 1` (pigeonhole along a chain `t₀ < ⋯ < t_r`).
* `compactness` : from `SD d`, a single height `l` works for every colouring.
  (Tychonoff on the compact space of colourings, rather than Kőnig.)
* `sdLev_of_sd` : `SD d → SDLev d` (push everything down to level `l` with maps `hᵢ`).
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

/-! ## Claim 1 -/

theorem sd_one : SD 1 := by
  intro r T hT c
  by_contra hfail
  have hno : ∀ x ∈ FullProd T, ∀ k, (∀ i, (x i).length < k) → ∀ X, IsDense T x k X →
      Mono c X → False := fun x hx k hk X hd hm => hfail ⟨x, hx, k, hk, X, hd, hm⟩
  have h0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have key : ∀ i : ℕ, i ≤ r → ∃ t ∈ T 0, ∀ s ∈ Cone (T 0) t, ∀ j : Fin r, j.val < i →
      c (fun _ => s) ≠ j := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨[], (hT 0).root, fun _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, ht, hav⟩ := ih (by omega)
      have hex : ∃ t' ∈ T 0, t'.length = t.length + 1 ∧ t <+: t' ∧
          ∀ s ∈ Cone (T 0) t', c (fun _ => s) ≠ (⟨i, by omega⟩ : Fin r) := by
        by_contra hne
        push Not at hne
        refine hno (fun _ => t) (fun a => by rw [h0 a]; exact ht) (t.length + 1)
          (fun _ => Nat.lt_succ_self _)
          (fun _ => {s | s ∈ T 0 ∧ t <+: s ∧ c (fun _ => s) = ⟨i, by omega⟩}) ⟨?_, ?_⟩ ?_
        · exact fun a s hs => by rw [h0 a]; exact hs.1
        · intro t'' h1 h2
          obtain ⟨s, hs, hcs⟩ := hne (t'' 0) (h1 0).1 (h1 0).2 (h2 0)
          refine ⟨fun _ => s, fun _ => ⟨hs.1, (h2 0).trans hs.2, hcs⟩, fun a => by rw [h0 a]; exact hs.2⟩
        · refine ⟨⟨i, by omega⟩, fun y hy => ?_⟩
          have : y = fun _ => y 0 := funext fun a => by rw [h0 a]
          rw [this]; exact (hy 0).2.2
      obtain ⟨t', ht', -, htt', hav'⟩ := hex
      refine ⟨t', ht', fun s hs j hj => ?_⟩
      by_cases hji : j.val < i
      · exact hav s ⟨hs.1, htt'.trans hs.2⟩ j hji
      · have : j = ⟨i, by omega⟩ := Fin.ext (by show j.val = i; omega)
        rw [this]; exact hav' s hs
  obtain ⟨t, ht0, ht⟩ := key r le_rfl
  exact ht t ⟨ht0, List.prefix_refl _⟩ _ (c fun _ => t).2 rfl

/-! ## Finiteness and extension in finitely branching trees -/

theorem tLevel_finite {T : Set (List ℕ)} (hT : IsFSTree T) : ∀ n, (TLevel T n).Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List ℕ)).subset ?_
    rintro x ⟨-, hx⟩
    simpa [List.length_eq_zero_iff] using hx
  | n + 1 => by
    have := (tLevel_finite hT n).biUnion
      (fun s hs => ((hT.fin_split s hs.1).image (fun a => s ++ [a])))
    refine this.subset ?_
    rintro x ⟨hx, hl⟩
    have hne : x ≠ [] := by rintro rfl; simp at hl
    have hd : x.dropLast ∈ TLevel T n :=
      ⟨hT.prefix_closed x hx _ (List.dropLast_prefix x), by simp [hl]⟩
    simp only [Set.mem_iUnion]
    refine ⟨x.dropLast, hd, ?_⟩
    refine ⟨x.getLast hne, ?_, List.dropLast_append_getLast hne⟩
    have := List.dropLast_append_getLast hne
    simpa [this] using hx

theorem below_finite {T : Set (List ℕ)} (hT : IsFSTree T) (l : ℕ) :
    {s | s ∈ T ∧ s.length < l}.Finite := by
  refine ((Set.finite_Iio l).biUnion fun n _ => tLevel_finite hT n).subset ?_
  intro s hs
  simp only [Set.mem_iUnion]
  exact ⟨s.length, hs.2, hs.1, rfl⟩

theorem exists_level_ext {T : Set (List ℕ)} (hT : IsFSTree T) {x : List ℕ} (hx : x ∈ T) {l : ℕ}
    (hl : x.length ≤ l) : ∃ y ∈ TLevel T l, x <+: y := by
  induction l, hl using Nat.le_induction with
  | base => exact ⟨x, ⟨hx, rfl⟩, List.prefix_refl _⟩
  | succ l _ ih =>
    obtain ⟨y, ⟨hy, hyl⟩, hxy⟩ := ih
    obtain ⟨a, ha⟩ := hT.no_max y hy
    exact ⟨y ++ [a], ⟨ha, by simp [hyl]⟩, hxy.trans (List.prefix_append _ _)⟩

/-! ## Compactness -/

/-- `Good l c`: `c` has a monochromatic dense matrix living below height `l`. -/
def Good {d r : ℕ} (T : Fin d → Set (List ℕ)) (c : (Fin d → List ℕ) → Fin r) (l : ℕ) : Prop :=
  ∃ x ∈ FullProd T, ∃ k < l, (∀ i, (x i).length < k) ∧ ∃ X : Fin d → Set (List ℕ),
    IsDense T x k X ∧ Mono c X ∧ ∀ i, ∀ y ∈ X i, y.length < l

/-- Tuples of `T` below height `l`. -/
def Fr {d : ℕ} (T : Fin d → Set (List ℕ)) (l : ℕ) : Set (Fin d → List ℕ) :=
  {y | ∀ i, y i ∈ T i ∧ (y i).length < l}

theorem good_congr {d r : ℕ} {T : Fin d → Set (List ℕ)} {c c' : (Fin d → List ℕ) → Fin r} {l : ℕ}
    (h : ∀ y ∈ Fr T l, c y = c' y) (hg : Good T c l) : Good T c' l := by
  obtain ⟨x, hx, k, hk, hkx, X, hd, ⟨j, hj⟩, hXl⟩ := hg
  refine ⟨x, hx, k, hk, hkx, X, hd, ⟨j, fun y hy => ?_⟩, hXl⟩
  rw [← h y fun i => ⟨hd.1 i (hy i), hXl i _ (hy i)⟩]
  exact hj y hy

theorem good_mono {d r : ℕ} {T : Fin d → Set (List ℕ)} {c : (Fin d → List ℕ) → Fin r} {l : ℕ}
    (hg : Good T c l) : Good T c (l + 1) := by
  obtain ⟨x, hx, k, hk, hkx, X, hd, hm, hXl⟩ := hg
  exact ⟨x, hx, k, by omega, hkx, X, hd, hm, fun i y hy => by have := hXl i y hy; omega⟩

theorem fr_finite {d : ℕ} {T : Fin d → Set (List ℕ)} (hT : ∀ i, IsFSTree (T i)) (l : ℕ) :
    (Fr T l).Finite :=
  (Set.Finite.pi (t := fun i => {s | s ∈ T i ∧ s.length < l}) fun i => below_finite (hT i) l).subset
    fun _ hy i _ => hy i

theorem compactness {d r : ℕ} (T : Fin d → Set (List ℕ)) (hT : ∀ i, IsFSTree (T i))
    (hSD : ∀ c : (Fin d → List ℕ) → Fin r, ∃ x ∈ FullProd T, ∃ k : ℕ, (∀ i, (x i).length < k) ∧
      ∃ X : Fin d → Set (List ℕ), IsDense T x k X ∧ Mono c X) :
    ∃ l, ∀ c : (Fin d → List ℕ) → Fin r, Good T c l := by
  by_contra hcon
  push Not at hcon
  let B : ℕ → Set ((Fin d → List ℕ) → Fin r) := fun l => {c | ¬ Good T c l}
  have hclosed : ∀ l, IsClosed (B l) := by
    intro l
    have : Finite (Fr T l) := (fr_finite hT l).to_subtype
    let R : ((Fin d → List ℕ) → Fin r) → (Fr T l → Fin r) := fun c y => c y.1
    have hR : Continuous R := continuous_pi fun y => continuous_apply y.1
    have : B l = R ⁻¹' (R '' B l) := by
      apply Set.Subset.antisymm (Set.subset_preimage_image R _)
      intro c' ⟨c, hc, hcc'⟩ hg
      apply hc
      refine good_congr (c := c') (fun y hy => ?_) hg
      exact (congrFun hcc' ⟨y, hy⟩).symm
    rw [this]
    exact (isClosed_discrete _).preimage hR
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
    (fun l c hc hg => hc (good_mono hg)) (fun l => hcon l) (hclosed 0).isCompact hclosed
  have hcB : ∀ l, ¬ Good T c l := fun l => Set.mem_iInter.1 hc l
  obtain ⟨x, hx, k, hkx, X, hd, ⟨j, hj⟩⟩ := hSD c
  classical
  let F : Set (Fin d → List ℕ) := Set.pi Set.univ fun i => TLevel (T i) k
  have hF : F.Finite := Set.Finite.pi fun i => tLevel_finite (hT i) k
  have hy : ∀ t, ∃ y : Fin d → List ℕ, (t ∈ F ∧ Above t x) → ((∀ i, y i ∈ X i) ∧ Above y t) := by
    intro t
    by_cases h : t ∈ F ∧ Above t x
    · obtain ⟨y, hy1, hy2⟩ := hd.2 t (fun i => h.1 i trivial) h.2
      exact ⟨y, fun _ => ⟨hy1, hy2⟩⟩
    · exact ⟨fun _ => [], fun h' => absurd h' h⟩
  choose g hg using hy
  let L : ℕ := hF.toFinset.sup (fun t => Finset.univ.sup fun i => (g t i).length) + k + 1
  refine hcB L ⟨x, hx, k, by omega, hkx,
    fun i => {s | ∃ t ∈ F, Above t x ∧ s = g t i}, ⟨fun i s ⟨t, ht, hab, hs⟩ => ?_, ?_⟩,
    ⟨j, fun y hy => ?_⟩, ?_⟩
  · rw [hs]; exact hd.1 i ((hg t ⟨ht, hab⟩).1 i)
  · intro t ht hab
    exact ⟨g t, fun i => ⟨t, fun i' _ => ht i', hab, rfl⟩, (hg t ⟨fun i' _ => ht i', hab⟩).2⟩
  · apply hj
    intro i
    obtain ⟨t, ht, hab, hs⟩ := hy i
    rw [hs]; exact (hg t ⟨ht, hab⟩).1 i
  · intro i s ⟨t, ht, hab, hs⟩
    have h1 : (g t i).length ≤ Finset.univ.sup fun i => (g t i).length :=
      Finset.le_sup (f := fun i => (g t i).length) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (g t i).length) ≤
        hF.toFinset.sup (fun t => Finset.univ.sup fun i => (g t i).length) :=
      Finset.le_sup (f := fun t => Finset.univ.sup fun i => (g t i).length)
        (hF.mem_toFinset.2 ht)
    rw [hs]; omega

/-! ## Claim 2 -/

theorem sdLev_of_sd {d : ℕ} (h : SD d) : SDLev d := by
  intro r T hT cs
  obtain ⟨l, hl⟩ := compactness T hT (fun c => h r T hT c)
  classical
  have hext : ∀ i, ∀ s ∈ T i, s.length ≤ l → ∃ y ∈ TLevel (T i) l, s <+: y :=
    fun i s hs hsl => exists_level_ext (hT i) hs hsl
  let hh : ∀ _ : Fin d, List ℕ → List ℕ := fun i s =>
    if hs : s ∈ T i ∧ s.length ≤ l then Classical.choose (hext i s hs.1 hs.2) else s
  have hhs : ∀ i, ∀ s ∈ T i, s.length ≤ l → hh i s ∈ TLevel (T i) l ∧ s <+: hh i s := by
    intro i s hs hsl
    have hc : s ∈ T i ∧ s.length ≤ l := ⟨hs, hsl⟩
    have e : hh i s = Classical.choose (hext i s hs hsl) := by simp [hh, hc]
    rw [e]
    exact Classical.choose_spec (hext i s hs hsl)
  obtain ⟨x, hx, k, hkl, hkx, X, hd, ⟨j, hj⟩, hXl⟩ := hl (fun y => cs fun i => hh i (y i))
  refine ⟨x, hx, k, hkx, fun i => hh i '' X i, ⟨fun i s ⟨y, hy, hs⟩ => ?_, ?_⟩, ⟨j, ?_⟩,
    ⟨l, fun i s ⟨y, hy, hs⟩ => ?_⟩⟩
  · rw [← hs]; exact (hhs i y (hd.1 i hy) (hXl i y hy).le).1.1
  · intro t ht hab
    obtain ⟨y, hy, hty⟩ := hd.2 t ht hab
    refine ⟨fun i => hh i (y i), fun i => ⟨y i, hy i, rfl⟩, fun i => ?_⟩
    exact (hty i).trans (hhs i (y i) (hd.1 i (hy i)) (hXl i _ (hy i)).le).2
  · intro z hz
    choose w hw1 hw2 using hz
    have : z = fun i => hh i (w i) := funext fun i => (hw2 i).symm
    rw [this]; exact hj w hw1
  · rw [← hs]; exact (hhs i y (hd.1 i hy) (hXl i y hy).le).1

end TuriMath.HalpernLauchli.Lemmas
