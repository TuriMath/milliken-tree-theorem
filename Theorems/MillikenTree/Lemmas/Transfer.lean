import Theorems.MillikenTree.Lemmas.Bridge
import Theorems.MillikenTree.Equiv
import Theorems.HalpernLauchli.Equiv
import Theorems.HalpernLauchli.Lemmas.Basic

/-!
# Milliken's tree theorem, Lemma 1: transfer to the `List ℕ` model

`A_of_MT : (∀ n, 0 < n → MT n) → A.Statement`.

Route: statement A is equivalent to statement B (`TuriMath.MillikenTree.equiv`), and B is phrased
with `lvl`, `IsImmSucc`, `StrongEmb`, `HeightN`, `HeightOmega`, `Rooted`, all order-theoretic. So:

1. **Coding.** A finitely splitting rooted ω-tree `T` is order-embedded into `PL = List ℕ` (prefix
   order) by HL's `exists_code`; the image is an `IsFSTree` (`exists_code_B`).
2. **Images.** All the B-notions are invariant under an order embedding (`lvl_image`, …,
   `strongEmb_image`).
3. **Prefix model.** In `PL` the B-notions are the HL/`FinEmbedded` notions (`subN_of_B`,
   `B_of_subN`, `B_of_strongIdx`), so `Sub P n` ↔ `SubN P n` and strongly embedded ω-subtrees are
   the `StrongIdx` ones.
4. **Assembly** (`B_of_MT`): colour `SubN`s by pulling back, apply `MT n`, push `R` back.
-/

namespace TuriMath.MillikenTree.Lemmas

open TuriMath.HalpernLauchli.B TuriMath.HalpernLauchli.Lemmas

local notation "PL" => TuriMath.HalpernLauchli.Equiv.PL

theorem pl_lt_iff (p q : PL) : p < q ↔ StrictPrefix p q :=
  TuriMath.HalpernLauchli.Equiv.PL.lt_iff p q

theorem pl_le_iff (p q : PL) : p ≤ q ↔ (show List ℕ from p) <+: (show List ℕ from q) := Iff.rfl

/-! ## Order embeddings preserve the B-notions -/

section Image

variable {T : Type} [PartialOrder T] {e : T → PL} (he : ∀ x y, e x ≤ e y ↔ x ≤ y)
include he

theorem e_inj : Function.Injective e := fun x y h =>
  le_antisymm ((he x y).1 h.le) ((he y x).1 h.ge)

theorem e_lt {x y : T} : e x < e y ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, he, he]

theorem lvl_image (S : Set T) (t : T) : B.lvl (e '' S) (e t) = B.lvl S t := by
  unfold B.lvl
  have : {x | x ∈ e '' S ∧ x < e t} = e '' {x | x ∈ S ∧ x < t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hlt⟩; exact ⟨y, ⟨hy, (e_lt he).1 hlt⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, (e_lt he).2 hlt⟩
  rw [this, Set.ncard_image_of_injective _ (e_inj he)]

theorem immSucc_image (P : Set T) (s u : T) :
    B.IsImmSucc (e '' P) (e s) (e u) ↔ B.IsImmSucc P s u := by
  unfold B.IsImmSucc
  constructor
  · rintro ⟨⟨u', hu', hu'e⟩, hlt, hno⟩
    have : u' = u := e_inj he hu'e
    subst this
    exact ⟨hu', (e_lt he).1 hlt, fun x hx h1 h2 =>
      hno (e x) ⟨x, hx, rfl⟩ ((e_lt he).2 h1) ((e_lt he).2 h2)⟩
  · rintro ⟨hu, hlt, hno⟩
    refine ⟨⟨u, hu, rfl⟩, (e_lt he).2 hlt, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ h1 h2
    exact hno x hx ((e_lt he).1 h1) ((e_lt he).1 h2)

theorem rooted_image (S : Set T) : B.Rooted (e '' S) ↔ B.Rooted S := by
  unfold B.Rooted
  constructor
  · rintro ⟨s', ⟨⟨s, hs, rfl⟩, h0⟩, huniq⟩
    refine ⟨s, ⟨hs, by rwa [lvl_image he] at h0⟩, fun y ⟨hy, hy0⟩ => ?_⟩
    exact e_inj he (huniq (e y) ⟨⟨y, hy, rfl⟩, by rwa [lvl_image he]⟩)
  · rintro ⟨s, ⟨hs, h0⟩, huniq⟩
    refine ⟨e s, ⟨⟨s, hs, rfl⟩, by rwa [lvl_image he]⟩, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hy0⟩
    rw [lvl_image he] at hy0
    rw [huniq y ⟨hy, hy0⟩]

theorem heightN_image (S : Set T) (n : ℕ) : B.HeightN (e '' S) n ↔ B.HeightN S n := by
  unfold B.HeightN
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, fun s hs hl => ?_⟩
    · have := h1 (e s) ⟨s, hs, rfl⟩; rwa [lvl_image he] at this
    · obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := h2 (e s) ⟨s, hs, rfl⟩ (by rwa [lvl_image he])
      exact ⟨u, hu, (e_lt he).1 hlt⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; rw [lvl_image he]; exact h1 s hs
    · rintro _ ⟨s, hs, rfl⟩ hl
      rw [lvl_image he] at hl
      obtain ⟨u, hu, hlt⟩ := h2 s hs hl
      exact ⟨e u, ⟨u, hu, rfl⟩, (e_lt he).2 hlt⟩

theorem heightOmega_image (S : Set T) : B.HeightOmega (e '' S) ↔ B.HeightOmega S := by
  unfold B.HeightOmega
  constructor
  · rintro ⟨⟨_, ⟨s, hs, rfl⟩⟩, h2⟩
    refine ⟨⟨s, hs⟩, fun s hs => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := h2 (e s) ⟨s, hs, rfl⟩
    exact ⟨u, hu, (e_lt he).1 hlt⟩
  · rintro ⟨⟨s, hs⟩, h2⟩
    refine ⟨⟨e s, s, hs, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hlt⟩ := h2 s hs
    exact ⟨e u, ⟨u, hu, rfl⟩, (e_lt he).2 hlt⟩

theorem strongEmb_image (S P : Set T) :
    B.StrongEmb (e '' S) (e '' P) ↔ B.StrongEmb S P := by
  have hsub : e '' S ⊆ e '' P ↔ S ⊆ P := Set.image_subset_image_iff (e_inj he)
  unfold B.StrongEmb
  rw [hsub]
  refine and_congr_right fun hSP => and_congr ?_ ?_
  · constructor
    · intro h s hs ⟨u, hu, hlt⟩ t ht
      obtain ⟨u', ⟨hu'1, hu'2⟩, huniq⟩ := h (e s) ⟨s, hs, rfl⟩
        ⟨e u, ⟨u, hu, rfl⟩, (e_lt he).2 hlt⟩ (e t) ((immSucc_image he P s t).2 ht)
      obtain ⟨u0, hu0, rfl⟩ : u' ∈ e '' S := hu'1.1
      refine ⟨u0, ⟨(immSucc_image he S s u0).1 hu'1, (he t u0).1 hu'2⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
      exact e_inj he (huniq (e y) ⟨(immSucc_image he S s y).2 hy1, (he t y).2 hy2⟩)
    · intro h s' ⟨s, hs, hs'⟩ ⟨_, ⟨u, hu, rfl⟩, hlt⟩ t' ht'
      subst hs'
      obtain ⟨t, ht, rfl⟩ : t' ∈ e '' P := ht'.1
      obtain ⟨u1, ⟨hu1a, hu1b⟩, hq⟩ := h s hs ⟨u, hu, (e_lt he).1 hlt⟩ t
        ((immSucc_image he P s t).1 ht')
      refine ⟨e u1, ⟨(immSucc_image he S s u1).2 hu1a, (he t u1).2 hu1b⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
      obtain ⟨y0, hy0, rfl⟩ : y ∈ e '' S := hy1.1
      rw [hq y0 ⟨(immSucc_image he S s y0).1 hy1, (he t y0).1 hy2⟩]
  · constructor
    · rintro ⟨f, hf, h⟩
      refine ⟨f, hf, fun s hs => ?_⟩
      have := h (e s) ⟨s, hs, rfl⟩
      rwa [lvl_image he, lvl_image he] at this
    · rintro ⟨f, hf, h⟩
      refine ⟨f, hf, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      rw [lvl_image he, lvl_image he]; exact h s hs

end Image

/-! ## The prefix model -/

section Prefix

theorem lvl_pl (S : Set PL) (s : PL) : B.lvl S s = {p : PL | p ∈ S ∧ StrictPrefix p s}.ncard := by
  unfold B.lvl
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, pl_lt_iff]

theorem immSucc_pl (P : Set PL) (s u : PL) :
    B.IsImmSucc P s u ↔ IsImmSucc (P : Set (List ℕ)) s u := by
  unfold B.IsImmSucc IsImmSucc
  simp only [pl_lt_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h hex
    obtain ⟨r, hr, h1, h2⟩ := hex
    exact h r hr h1 h2
  · intro h x hx h1 h2
    exact h ⟨x, hx, h1, h2⟩

theorem mem_sLevel_pl {S : Set PL} {s : PL} {k : ℕ} :
    (s : List ℕ) ∈ SLevel (S : Set (List ℕ)) k ↔ s ∈ S ∧ B.lvl S s = k := by
  unfold SLevel
  rw [lvl_pl]
  rfl

/-- In a tree as in `IsFSTree`, `lvl` is the length. -/
theorem lvl_fs {T : Set PL} (hT : IsFSTree (T : Set (List ℕ))) {s : PL} (hs : s ∈ T) :
    B.lvl T s = (s : List ℕ).length := by
  have h : (s : List ℕ) ∈ SLevel (T : Set (List ℕ)) (B.lvl T s) := mem_sLevel_pl.2 ⟨hs, rfl⟩
  rw [sLevel_eq_tLevel hT] at h
  exact h.2.symm

theorem rooted_of_prefix {S : Set PL} (h : ∃ x ∈ S, ∀ s ∈ S, (x : List ℕ) <+: s) :
    B.Rooted S := by
  obtain ⟨x, hx, hall⟩ := h
  have hlvl : ∀ y ∈ S, B.lvl S y = 0 ↔ y = x := by
    intro y hy
    have hfin : {p : PL | p ∈ S ∧ StrictPrefix p y}.Finite := pred_finite S y
    rw [lvl_pl, Set.ncard_eq_zero hfin]
    constructor
    · intro h0
      by_contra hne
      have : x ∈ {p : PL | p ∈ S ∧ StrictPrefix p y} := ⟨hx, hall y hy, fun h => hne h.symm⟩
      rw [h0] at this
      exact this
    · rintro rfl
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, hpx⟩
      exact hpx.2 (hpx.1.eq_of_length (le_antisymm hpx.1.length_le (hall p hp).length_le))
  refine ⟨x, ⟨hx, (hlvl x hx).2 rfl⟩, fun y ⟨hy, h0⟩ => (hlvl y hy).1 h0⟩

theorem clause2_pl {S P : Set PL} (hSP : S ⊆ P) :
    (∀ s ∈ S, (∃ u ∈ S, s < u) → ∀ t, B.IsImmSucc P s t → ∃! u, B.IsImmSucc S s u ∧ t ≤ u) ↔
    (∀ s ∈ S, (∃ q ∈ S, StrictPrefix s q) → ∀ t, IsImmSucc (P : Set (List ℕ)) s t →
      ∃! q, q ∈ P ∧ t <+: q ∧ IsImmSucc (S : Set (List ℕ)) s q) := by
  constructor
  · intro h s hs ⟨q, hq, hsq⟩ t ht
    obtain ⟨u, ⟨hu1, hu2⟩, huniq⟩ :=
      h s hs ⟨q, hq, (pl_lt_iff _ _).2 hsq⟩ t ((immSucc_pl P s t).2 ht)
    exact ⟨u, ⟨hSP hu1.1, (pl_le_iff t u).1 hu2, (immSucc_pl S s u).1 hu1⟩,
      fun y ⟨_, hy2, hy3⟩ => huniq y ⟨(immSucc_pl S s y).2 hy3, (pl_le_iff t y).2 hy2⟩⟩
  · intro h s hs ⟨q, hq, hsq⟩ t ht
    obtain ⟨u, ⟨_, hu1, hu2⟩, huniq⟩ :=
      h s hs ⟨q, hq, (pl_lt_iff _ _).1 hsq⟩ t ((immSucc_pl P s t).1 ht)
    exact ⟨u, ⟨(immSucc_pl S s u).2 hu2, (pl_le_iff t u).2 hu1⟩,
      fun y ⟨hy1, hy2⟩ => huniq y ⟨hSP hy1.1, (pl_le_iff t y).1 hy2, (immSucc_pl S s y).1 hy1⟩⟩

theorem exists_strictMono_ext {a : ℕ → ℕ} {n : ℕ} (ha : StrictMonoOn a (Set.Iio n)) (hn : 0 < n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k < n, f k = a k := by
  refine ⟨fun k => if k < n then a k else a (n - 1) + (k - (n - 1)), ?_, fun k hk => by simp [hk]⟩
  have hm : ∀ k, k < n → a k ≤ a (n - 1) := fun k hk => by
    rcases eq_or_lt_of_le (show k ≤ n - 1 by omega) with h | h
    · rw [h]
    · exact (ha (Set.mem_Iio.2 hk) (Set.mem_Iio.2 (by omega)) h).le
  intro k k' hkk'
  by_cases h1 : k < n <;> by_cases h2 : k' < n
  · simp only [h1, h2, ite_true]; exact ha (Set.mem_Iio.2 h1) (Set.mem_Iio.2 h2) hkk'
  · simp only [h1, h2, ite_true, ite_false]; have := hm k h1; omega
  · omega
  · simp only [h1, h2, ite_false]; omega

/-- A height-`n` strongly embedded rooted `S` in `P` whose nodes have lengths `a (lvl S s)` is an
`n`-subtree in the `List ℕ` sense. -/
theorem subN_of_B {S P : Set PL} {n : ℕ} {a : ℕ → ℕ} (hSE : B.StrongEmb S P)
    (hH : B.HeightN S n) (hr : B.Rooted S) (ha : StrictMono a)
    (hlen : ∀ s ∈ S, (s : List ℕ).length = a (B.lvl S s)) :
    (S : Set (List ℕ)) ∈ SubN (P : Set (List ℕ)) n := by
  have hE : FinEmbedded (S : Set (List ℕ)) (P : Set (List ℕ)) n a := by
    refine ⟨hSE.1, (clause2_pl hSE.1).1 hSE.2.1, ?_, ?_, ?_⟩
    · intro k _ s hs
      obtain ⟨hsS, hl⟩ := mem_sLevel_pl.1 hs
      exact ⟨hSE.1 hsS, by rw [hlen s hsS, hl]⟩
    · intro s hs
      exact ⟨B.lvl S s, hH.1 s hs, mem_sLevel_pl.2 ⟨hs, rfl⟩⟩
    · intro k hk s hs
      obtain ⟨hsS, hl⟩ := mem_sLevel_pl.1 hs
      obtain ⟨u, hu, hlt⟩ := hH.2 s hsS (by omega)
      exact ⟨u, hu, (pl_lt_iff _ _).1 hlt⟩
  have hf : StrictMonoOn a (Set.Iio n) := ha.strictMonoOn _
  obtain ⟨r, ⟨hrS, hr0⟩, huniq⟩ := hr
  have hr0' : (r : List ℕ) ∈ SLevel (S : Set (List ℕ)) 0 := mem_sLevel_pl.2 ⟨hrS, hr0⟩
  have hS := hE.strongIdxN hf ⟨r, hr0'⟩
  refine ⟨a, hf, hS, r, hrS, fun s hs => ?_⟩
  obtain ⟨k, hk, hsk⟩ := hE.height_lt s hs
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : s = r := huniq s ⟨hs, (mem_sLevel_pl.1 hsk).2⟩
    rw [this]; exact List.prefix_refl _
  · obtain ⟨p, hp, hps⟩ := exists_pred_sLevel_lt hsk 0 hkpos
    obtain ⟨hpS, hp0⟩ := mem_sLevel_pl.1 hp
    have : p = r := huniq p ⟨hpS, hp0⟩
    exact this ▸ hps

/-- Conversely an `n`-subtree of an FS tree is strongly embedded, of height `n`, rooted, and its
nodes have lengths `a (lvl S s)`. -/
theorem B_of_subN {S T : Set PL} (hT : IsFSTree (T : Set (List ℕ))) {n : ℕ} (hn : 0 < n)
    (h : (S : Set (List ℕ)) ∈ SubN (T : Set (List ℕ)) n) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ s ∈ S, (s : List ℕ).length = a (B.lvl S s)) ∧
      B.StrongEmb S T ∧ B.HeightN S n ∧ B.Rooted S := by
  obtain ⟨a, ha, hS, x, hx, hall⟩ := h
  obtain ⟨hE, -⟩ := (strongIdxN_iff hT ha).1 ⟨hS, x, hx, hall⟩
  have hk : ∀ s ∈ S, B.lvl S s < n ∧ (s : List ℕ).length = a (B.lvl S s) := by
    intro s hs
    obtain ⟨k, hk, hsk⟩ := hE.height_lt s hs
    obtain ⟨-, hl⟩ := mem_sLevel_pl.1 hsk
    refine ⟨hl ▸ hk, ?_⟩
    rw [hl]; exact (hE.level k hk hsk).2
  obtain ⟨f, hf, hfa⟩ := exists_strictMono_ext ha hn
  refine ⟨f, hf, fun s hs => ?_, ⟨hE.subset, (clause2_pl hE.subset).2 hE.succ, f, hf, fun s hs => ?_⟩,
    ⟨fun s hs => (hk s hs).1, fun s hs hl => ?_⟩, rooted_of_prefix ⟨x, hx, hall⟩⟩
  · rw [hfa _ (hk s hs).1]; exact (hk s hs).2
  · rw [lvl_fs hT (hE.subset hs), hfa _ (hk s hs).1]; exact (hk s hs).2
  · obtain ⟨u, hu, hlt⟩ := hE.height_ext (B.lvl S s) hl s (mem_sLevel_pl.2 ⟨hs, rfl⟩)
    exact ⟨u, hu, (pl_lt_iff _ _).2 hlt⟩

/-- An ω-strong subtree of an FS tree is strongly embedded as in B. -/
theorem B_of_strongIdx {R T : Set PL} (hT : IsFSTree (T : Set (List ℕ))) {a : ℕ → ℕ}
    (ha : StrictMono a) (hS : StrongIdx (T : Set (List ℕ)) (R : Set (List ℕ)) a)
    (hr : ∃ x ∈ R, ∀ s ∈ R, (x : List ℕ) <+: s) :
    B.StrongEmb R T ∧ B.HeightOmega R ∧ B.Rooted R := by
  have hA : (Set.range a).Infinite := Set.infinite_range_of_injective ha.injective
  have hS' := (strongIdx_iff ha).2 hS
  obtain ⟨h1, h2, h3, h4⟩ := stronglyEmbedded hA hS'
  have hΩ := isOmegaTree hT hA hS'
  refine ⟨⟨h1, (clause2_pl h1).2 h2, ⟨Nat.nth (· ∈ Set.range a), h3, ?_⟩⟩,
    ⟨hΩ.1, fun s hs => ?_⟩, rooted_of_prefix hr⟩
  · intro s hs
    have := h4 (B.lvl R s) (mem_sLevel_pl.2 ⟨hs, rfl⟩)
    rw [lvl_fs hT (h1 hs)]; exact this.2
  · obtain ⟨q, hq, hlt⟩ := hΩ.2 s hs
    exact ⟨q, hq, (pl_lt_iff _ _).2 hlt⟩

theorem exists_len {T : Set (List ℕ)} (hT : IsFSTree T) : ∀ i, ∃ s ∈ T, s.length = i
  | 0 => ⟨[], hT.root, rfl⟩
  | i + 1 => by
    obtain ⟨s, hs, hl⟩ := exists_len hT i
    obtain ⟨a, ha⟩ := hT.no_max s hs
    exact ⟨s ++ [a], ha, by simp [hl]⟩

theorem subN_nonempty {T : Set (List ℕ)} (hT : IsFSTree T) {n : ℕ} (hn : 0 < n) :
    ∃ S, S ∈ SubN T n := by
  refine ⟨{x | x ∈ T ∧ x.length < n}, id, strictMono_id.strictMonoOn _,
    ⟨?_, ?_, ?_, ?_, ?_⟩, [], ⟨hT.root, hn⟩, fun s _ => List.nil_prefix⟩
  · exact fun s hs => hs.1
  · exact fun s hs => ⟨s.length, hs.2, rfl⟩
  · intro i hi
    obtain ⟨s, hs, hl⟩ := exists_len hT i
    exact ⟨s, ⟨hs, by omega⟩, hl⟩
  · intro i hi s hs hl t ht
    have htl := immSucc_length hT ht
    have hsl : s.length = i := hl
    refine ⟨t, ⟨⟨ht.1, by omega⟩, by simp only [id]; omega, List.prefix_refl _⟩, ?_⟩
    rintro q ⟨_, hql, htq⟩
    exact (htq.eq_of_length (by simp only [id] at hql; omega)).symm
  · intro s hs i hi hlt
    simp only [id] at hlt
    refine ⟨s.take i, ⟨hT.prefix_closed s hs.1 _ (List.take_prefix _ _), ?_⟩, ?_, List.take_prefix _ _⟩
    · simp only [List.length_take]; omega
    · simp only [List.length_take, id]; omega

end Prefix

/-! ## Assembly -/

section Assembly

/-- A finitely splitting rooted ω-tree is order-embedded in `List ℕ` with an FS tree as image
(HL's `exists_code`). -/
theorem exists_code_B {T : Type} [PartialOrder T] (hT : B.IsTreeOmega T) :
    ∃ e : T → PL, (∀ x y, e x ≤ e y ↔ x ≤ y) ∧
      IsFSTree (((e '' Set.univ : Set PL)) : Set (List ℕ)) := by
  obtain ⟨hfin, hch, ⟨t0, ht0, huniq⟩, hnm, hIS⟩ := hT
  have hpred : ∀ t : T, (TuriMath.HalpernLauchli.A.pred (Set.univ : Set T) t).Finite :=
    fun t => (hfin t).subset (fun x hx => hx.2)
  have hΩ : TuriMath.HalpernLauchli.A.IsOmegaTree (Set.univ : Set T) :=
    ⟨fun t _ => ⟨(hch t).mono (fun x hx => hx.2), (hpred t).wellFoundedOn⟩, ⟨t0, trivial⟩,
      fun t _ => hpred t, fun t _ => by obtain ⟨u, hu⟩ := hnm t; exact ⟨u, trivial, hu⟩⟩
  have hR : TuriMath.HalpernLauchli.A.IsRooted (Set.univ : Set T) := by
    refine ⟨t0, ?_⟩
    ext x
    constructor
    · rintro ⟨-, hx⟩
      have h0 : TuriMath.HalpernLauchli.A.pred (Set.univ : Set T) x = ∅ := by
        simpa using hx
      refine huniq x (fun y hy => ?_)
      have : y ∈ TuriMath.HalpernLauchli.A.pred (Set.univ : Set T) x := ⟨trivial, hy⟩
      rw [h0] at this
      exact this
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨trivial, ?_⟩
      have : TuriMath.HalpernLauchli.A.pred (Set.univ : Set T) x = ∅ := by
        ext y
        exact ⟨fun h => ht0 y h.2, fun h => h.elim⟩
      rw [this]; simp
  have hF : TuriMath.HalpernLauchli.A.FinitelySplitting (Set.univ : Set T) := fun p _ =>
    (hIS p).subset (fun q hq => ⟨hq.1, hq.2.1, fun x hx h1 h2 => hq.2.2 ⟨x, hx, h1, h2⟩⟩)
  obtain ⟨code, h1, h2⟩ := TuriMath.HalpernLauchli.Equiv.exists_code hΩ hR hF
  exact ⟨fun x => code x, fun x y => h1 x trivial y trivial, h2⟩

/-- **Statement B from the `List ℕ` model `MT n`.** -/
theorem B_of_MT (h : ∀ n, 0 < n → MT n) : B.Statement := by
  classical
  intro T _ hT n hn r C hcov
  obtain ⟨e, he, hFS⟩ := exists_code_B hT
  have hFS' : IsFSTree ((e '' (Set.univ : Set T) : Set PL) : Set (List ℕ)) := hFS
  -- pulling an `n`-subtree of the coded tree back to `T`
  have pull : ∀ S' : Set PL,
      (S' : Set (List ℕ)) ∈ SubN ((e '' (Set.univ : Set T) : Set PL) : Set (List ℕ)) n →
      ∃ S : Set T, S ∈ B.Sub (Set.univ : Set T) n ∧ e '' S = S' := by
    intro S' hS'
    obtain ⟨a0, -, hS0, -⟩ := id hS'
    obtain ⟨a, ha, hlen, hSE, hH, hr⟩ := B_of_subN hFS' hn hS'
    have hsub : S' ⊆ Set.range e := fun x hx => by
      obtain ⟨y, -, hy⟩ := hS0.subset hx
      exact ⟨y, hy⟩
    have himg : e '' (e ⁻¹' S') = S' := Set.image_preimage_eq_of_subset hsub
    refine ⟨e ⁻¹' S', ⟨?_, ?_, ?_⟩, himg⟩
    · rw [← strongEmb_image he, himg]; exact hSE
    · rw [← heightN_image he, himg]; exact hH
    · rw [← rooted_image he, himg]; exact hr
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exfalso
    obtain ⟨S0, hS0⟩ := subN_nonempty hFS' hn
    obtain ⟨S, hS, -⟩ := pull S0 hS0
    obtain ⟨i, -⟩ := hcov S hS
    exact i.elim0
  have hcol : ∀ S : Set T, ∃ i : Fin r, S ∈ B.Sub (Set.univ : Set T) n → S ∈ C i := by
    intro S
    by_cases hS : S ∈ B.Sub (Set.univ : Set T) n
    · obtain ⟨i, hi⟩ := hcov S hS
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hr⟩, fun h => absurd h hS⟩
  choose col hcol using hcol
  let c : Set PL → Fin r := fun S' =>
    if h : ∃ S : Set T, S ∈ B.Sub (Set.univ : Set T) n ∧ (e '' S : Set PL) = S'
    then col h.choose else ⟨0, hr⟩
  have hc : ∀ S ∈ B.Sub (Set.univ : Set T) n, c (e '' S) = col S := by
    intro S hS
    have hex : ∃ S0 : Set T, S0 ∈ B.Sub (Set.univ : Set T) n ∧
        (e '' S0 : Set PL) = (e '' S : Set PL) := ⟨S, hS, rfl⟩
    have hch : hex.choose = S := Set.image_injective.2 (e_inj he) hex.choose_spec.2
    simp only [c]
    simp only [hex, ↓reduceDIte, hch]
  obtain ⟨R', a, ha, hRS, hroot, j, hj⟩ := h n hn r (e '' (Set.univ : Set T)) hFS' c
  have hRsub : R' ⊆ Set.range e := fun x hx => by
    obtain ⟨y, -, hy⟩ := hRS.subset hx
    exact ⟨y, hy⟩
  have himgR : e '' (e ⁻¹' R') = R' := Set.image_preimage_eq_of_subset hRsub
  obtain ⟨hSEr, hHOr, hRtr⟩ := B_of_strongIdx (R := R') hFS' ha hRS hroot
  have hRse : B.StrongEmb (e ⁻¹' R') (Set.univ : Set T) :=
    (strongEmb_image he _ _).1 (by rw [himgR]; exact hSEr)
  refine ⟨e ⁻¹' R', hRse, (heightOmega_image he _).1 (by rw [himgR]; exact hHOr),
    (rooted_image he _).1 (by rw [himgR]; exact hRtr), j, ?_⟩
  intro S hS
  obtain ⟨hSE, hH, hr⟩ := hS
  have hSE' : B.StrongEmb (e '' S) R' := by
    have := (strongEmb_image he S (e ⁻¹' R')).2 hSE
    rwa [himgR] at this
  have hH' := (heightN_image he S n).2 hH
  have hr' := (rooted_image he S).2 hr
  obtain ⟨f, hf, hfS⟩ := hSE.2.2
  obtain ⟨g, hg, hgR⟩ := hRse.2.2
  have hlen : ∀ s' ∈ (e '' S : Set PL), (s' : List ℕ).length = (g ∘ f) (B.lvl (e '' S) s') := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 : (e s : List ℕ).length = B.lvl Set.univ s := by
      rw [← lvl_fs hFS' (show e s ∈ e '' (Set.univ : Set T) from ⟨s, trivial, rfl⟩),
        lvl_image he]
    rw [lvl_image he, Function.comp, ← hfS s hs, ← hgR s (hSE.1 hs)]
    exact h1
  have hSN : (e '' S : Set (List ℕ)) ∈ SubN (R' : Set (List ℕ)) n :=
    subN_of_B hSE' hH' hr' (hg.comp hf) hlen
  have hSN_T : (e '' S : Set (List ℕ)) ∈
      SubN ((e '' (Set.univ : Set T) : Set PL) : Set (List ℕ)) n := by
    obtain ⟨c0, hc0, hD, x, hx, hall⟩ := hSN
    exact ⟨c0, hc0, StrongIdxN.trans hFS' ha hc0 hRS hD, x, hx, hall⟩
  obtain ⟨S0, hS0, hS0e⟩ := pull _ hSN_T
  have hSS : S0 = S := Set.image_injective.2 (e_inj he) hS0e
  subst hSS
  have hjS : c (e '' S0 : Set PL) = j := hj _ hSN
  rw [hc S0 hS0] at hjS
  rw [← hjS]
  exact hcol S0 hS0

/-- **Lemma 1.** Statement A follows from the `List ℕ` model statements `MT n`, `n ≥ 1`. -/
theorem A_of_MT (h : ∀ n, 0 < n → MT n) : TuriMath.MillikenTree.A.Statement :=
  TuriMath.MillikenTree.equiv.2 (B_of_MT h)

end Assembly

end TuriMath.MillikenTree.Lemmas
