import Theorems.HalpernLauchli.A
import Theorems.HalpernLauchli.B

set_option linter.unusedSectionVars false

namespace TuriMath.HalpernLauchli.Equiv

section General

variable {α : Type} [PartialOrder α] {P : Set α}

theorem encard_eq_iff {s : Set α} (hs : s.Finite) (n : ℕ) :
    s.encard = (n : ℕ∞) ↔ s.ncard = n := by
  rw [← hs.cast_ncard_eq]; exact Nat.cast_inj

theorem pred_insert (hT : A.IsTree P) {p t : α} (hp : p ∈ P) (ht : t ∈ A.IS P p) :
    A.pred P t = insert p (A.pred P p) := by
  obtain ⟨htP, hpt, hno⟩ := ht
  ext s
  simp only [A.pred, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨hs, hst⟩
    by_cases hsp : s = p
    · exact Or.inl hsp
    · right
      refine ⟨hs, ?_⟩
      have hch := (hT t htP).1
      rcases hch ⟨hs, hst⟩ ⟨hp, hpt⟩ hsp with h | h
      · exact lt_of_le_of_ne h hsp
      · exact absurd ⟨s, hs, lt_of_le_of_ne h (Ne.symm hsp), hst⟩ hno
  · rintro (rfl | ⟨hs, hsp⟩)
    · exact ⟨hp, hpt⟩
    · exact ⟨hs, hsp.trans hpt⟩

theorem ncard_pred_IS (h : A.IsOmegaTree P) {p t : α} (hp : p ∈ P) (ht : t ∈ A.IS P p) :
    (A.pred P t).ncard = (A.pred P p).ncard + 1 := by
  rw [pred_insert h.1 hp ht, Set.ncard_insert_of_notMem _ (h.2.2.1 p hp)]
  simp [A.pred]

theorem lvl_lt (h : A.IsOmegaTree P) {s t : α} (hs : s ∈ P) (ht : t ∈ P) (hst : s < t) :
    (A.pred P s).ncard < (A.pred P t).ncard := by
  apply Set.ncard_lt_ncard _ (h.2.2.1 t ht)
  refine ⟨fun x hx => ⟨hx.1, hx.2.trans hst⟩, fun hsub => ?_⟩
  have := hsub ⟨hs, hst⟩
  exact lt_irrefl _ this.2

theorem exists_parent (h : A.IsOmegaTree P) {t : α} (ht : t ∈ P) {n : ℕ}
    (hn : (A.pred P t).ncard = n + 1) :
    ∃ p ∈ P, t ∈ A.IS P p ∧ (A.pred P p).ncard = n := by
  have hfin := h.2.2.1 t ht
  have hne : (A.pred P t).Nonempty := by
    rw [← Set.ncard_pos hfin]; omega
  obtain ⟨m, hm⟩ := hfin.exists_maximal hne
  have hmP : m ∈ P := hm.1.1
  have hmt : m < t := hm.1.2
  have hIS : t ∈ A.IS P m := by
    refine ⟨ht, hmt, ?_⟩
    rintro ⟨u, hu, hmu, hut⟩
    exact absurd (hm.2 (y := u) ⟨hu, hut⟩ hmu.le) (not_le_of_gt hmu)
  refine ⟨m, hmP, hIS, ?_⟩
  have := ncard_pred_IS h hmP hIS
  omega

theorem exists_IS (h : A.IsOmegaTree P) {p : α} (hp : p ∈ P) : ∃ q, q ∈ A.IS P p := by
  classical
  obtain ⟨u0, hu0, hpu0⟩ := h.2.2.2 p hp
  have ex : ∃ n, ∃ u ∈ P, p < u ∧ (A.pred P u).ncard = n := ⟨_, u0, hu0, hpu0, rfl⟩
  obtain ⟨u, hu, hpu, hun⟩ := Nat.find_spec ex
  refine ⟨u, hu, hpu, ?_⟩
  rintro ⟨w, hw, hpw, hwu⟩
  have h1 := lvl_lt h hw hu hwu
  have h2 := Nat.find_min' ex ⟨w, hw, hpw, rfl⟩
  omega

theorem level_zero_nonempty (h : A.IsOmegaTree P) : ∃ r ∈ P, (A.pred P r).ncard = 0 := by
  obtain ⟨s, hs⟩ := h.2.1
  suffices H : ∀ k, ∀ s ∈ P, (A.pred P s).ncard = k → ∃ r ∈ P, (A.pred P r).ncard = 0 from
    H _ s hs rfl
  intro k
  induction k with
  | zero => intro s hs h0; exact ⟨s, hs, h0⟩
  | succ k ih =>
    intro s hs hk
    obtain ⟨p, hp, _, hpk⟩ := exists_parent h hs hk
    exact ih p hp hpk

theorem level_ncard_nonempty (h : A.IsOmegaTree P) (n : ℕ) :
    ∃ r ∈ P, (A.pred P r).ncard = n := by
  induction n with
  | zero => exact level_zero_nonempty h
  | succ n ih =>
    obtain ⟨s, hs, hsn⟩ := ih
    obtain ⟨q, hq⟩ := exists_IS h hs
    exact ⟨q, hq.1, by rw [ncard_pred_IS h hs hq, hsn]⟩

theorem mem_level_iff (h : A.IsOmegaTree P) {t : α} {n : ℕ} :
    t ∈ A.level P n ↔ t ∈ P ∧ (A.pred P t).ncard = n := by
  constructor
  · rintro ⟨ht, hn⟩; exact ⟨ht, (encard_eq_iff (h.2.2.1 t ht) n).1 hn⟩
  · rintro ⟨ht, hn⟩; exact ⟨ht, (encard_eq_iff (h.2.2.1 t ht) n).2 hn⟩

theorem level_nonempty (h : A.IsOmegaTree P) (n : ℕ) : (A.level P n).Nonempty := by
  obtain ⟨r, hr, hn⟩ := level_ncard_nonempty h n
  exact ⟨r, (mem_level_iff h).2 ⟨hr, hn⟩⟩

theorem level_disjoint {Q : Set α} (hQ : A.IsOmegaTree Q) {t : α} {m n : ℕ}
    (hm : t ∈ A.level Q m) (hn : t ∈ A.level Q n) : m = n := by
  rw [mem_level_iff hQ] at hm hn
  omega

end General

section Transfer

variable {α β : Type} [PartialOrder α] [PartialOrder β] {e : α → β} {P S T : Set α}

theorem injOn_of (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) : Set.InjOn e P :=
  fun x hx y hy h => le_antisymm ((hP x hx y hy).1 h.le) ((hP y hy x hx).1 h.ge)

theorem lt_iff_of (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) {x y : α} (hx : x ∈ P)
    (hy : y ∈ P) : e x < e y ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hP x hx y hy, hP y hy x hx]

theorem pred_image (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) (hS : S ⊆ P) {t : α}
    (ht : t ∈ P) : A.pred (e '' S) (e t) = e '' A.pred S t := by
  ext s'
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hlt⟩
    exact ⟨s, ⟨hs, (lt_iff_of hP (hS hs) ht).1 hlt⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hlt⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, (lt_iff_of hP (hS hs) ht).2 hlt⟩

theorem level_image (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) (hS : S ⊆ P) (n : ℕ) :
    A.level (e '' S) n = e '' A.level S n := by
  ext t'
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    rw [pred_image hP hS (hS ht)] at hn
    rwa [((injOn_of hP).mono (fun x (hx : x ∈ A.pred S t) => hS hx.1)).encard_image] at hn
  · rintro ⟨t, ⟨ht, hn⟩, rfl⟩
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rw [pred_image hP hS (hS ht), ((injOn_of hP).mono (fun x (hx : x ∈ A.pred S t) => hS hx.1)).encard_image]
    exact hn

theorem IS_image (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) (hS : S ⊆ P) {s : α}
    (hs : s ∈ P) : A.IS (e '' S) (e s) = e '' A.IS S s := by
  ext q'
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hlt, hno⟩
    refine ⟨q, ⟨hq, (lt_iff_of hP hs (hS hq)).1 hlt, ?_⟩, rfl⟩
    rintro ⟨u, hu, h1, h2⟩
    exact hno ⟨e u, ⟨u, hu, rfl⟩, (lt_iff_of hP hs (hS hu)).2 h1,
      (lt_iff_of hP (hS hu) (hS hq)).2 h2⟩
  · rintro ⟨q, ⟨hq, hlt, hno⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, (lt_iff_of hP hs (hS hq)).2 hlt, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, h1, h2⟩
    exact hno ⟨u, hu, (lt_iff_of hP hs (hS hu)).1 h1, (lt_iff_of hP (hS hu) (hS hq)).1 h2⟩

theorem Succ_image (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) (hS : S ⊆ P) {t : α}
    (ht : t ∈ P) : A.Succ (e '' S) (e t) = e '' A.Succ S t := by
  ext q'
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hle⟩
    exact ⟨q, ⟨hq, (hP t ht q (hS hq)).1 hle⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hle⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (hP t ht q (hS hq)).2 hle⟩

theorem isOmegaTree_of_image (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) (hS : S ⊆ P)
    (h : A.IsOmegaTree (e '' S)) : A.IsOmegaTree S := by
  have hinj := injOn_of hP
  have hfin : ∀ t ∈ S, (A.pred S t).Finite := by
    intro t ht
    have := h.2.2.1 (e t) ⟨t, ht, rfl⟩
    rw [pred_image hP hS (hS ht)] at this
    exact this.of_finite_image (hinj.mono (fun x (hx : x ∈ A.pred S t) => hS hx.1))
  refine ⟨fun t ht => ⟨?_, (hfin t ht).wellFoundedOn⟩, ?_, hfin, ?_⟩
  · intro x hx y hy hne
    have hch := (h.1 (e t) ⟨t, ht, rfl⟩).1
    have hx' : e x ∈ A.pred (e '' S) (e t) := by
      rw [pred_image hP hS (hS ht)]; exact ⟨x, hx, rfl⟩
    have hy' : e y ∈ A.pred (e '' S) (e t) := by
      rw [pred_image hP hS (hS ht)]; exact ⟨y, hy, rfl⟩
    have hne' : e x ≠ e y := fun hh => hne (hinj (hS hx.1) (hS hy.1) hh)
    rcases hch hx' hy' hne' with h1 | h1
    · exact Or.inl ((hP x (hS hx.1) y (hS hy.1)).1 h1)
    · exact Or.inr ((hP y (hS hy.1) x (hS hx.1)).1 h1)
  · obtain ⟨_, ⟨s, hs, rfl⟩⟩ := h.2.1
    exact ⟨s, hs⟩
  · intro t ht
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := h.2.2.2 (e t) ⟨t, ht, rfl⟩
    exact ⟨u, hu, (lt_iff_of hP (hS ht) (hS hu)).1 hlt⟩

theorem stronglyEmbedded_of_image (hP : ∀ x ∈ P, ∀ y ∈ P, e x ≤ e y ↔ x ≤ y) (hS : S ⊆ P)
    (hT : T ⊆ P) (hST : S ⊆ T) (h : A.StronglyEmbedded (e '' S) (e '' T)) :
    A.StronglyEmbedded S T := by
  have hinj := injOn_of hP
  obtain ⟨-, h2, f, hf, h3⟩ := h
  refine ⟨hST, ?_, f, hf, ?_⟩
  · intro s hs ⟨s2, hs2, hlt⟩ t ht
    have hsP := hS hs
    have h2' := h2 (e s) ⟨s, hs, rfl⟩ ⟨e s2, ⟨s2, hs2, rfl⟩, (lt_iff_of hP hsP (hS hs2)).2 hlt⟩
      (e t) (by rw [IS_image hP hT hsP]; exact ⟨t, ht, rfl⟩)
    rw [Succ_image hP hT (hT ht.1), IS_image hP hS hsP, ← Set.image_inter_on (f := e)] at h2'
    · rwa [(hinj.mono (fun x (hx : x ∈ A.Succ T t ∩ A.IS S s) => hT hx.1.1)).encard_image] at h2'
    · intro x hx y hy hxy
      exact hinj (hS hx.1) (hT hy.1) hxy
  · intro n t ht
    have : e t ∈ A.level (e '' S) n := by
      rw [level_image hP hS]; exact ⟨t, ht, rfl⟩
    have := h3 n this
    rw [level_image hP hT] at this
    obtain ⟨u, hu, hut⟩ := this
    have : t = u := hinj (hS ht.1) (hT hu.1) hut.symm
    exact this ▸ hu

end Transfer

section PLsec

/-- `List ℕ` with the initial-segment order. -/
def PL := List ℕ

instance : PartialOrder PL where
  le p q := List.IsPrefix (show List ℕ from p) (show List ℕ from q)
  le_refl p := List.prefix_refl (show List ℕ from p)
  le_trans _ _ _ h1 h2 := List.IsPrefix.trans h1 h2
  le_antisymm _ _ h1 h2 :=
    List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le)

theorem PL.le_iff (p q : PL) : p ≤ q ↔ List.IsPrefix (show List ℕ from p) (show List ℕ from q) :=
  Iff.rfl

theorem PL.lt_iff (p q : PL) : p < q ↔ B.StrictPrefix p q := by
  rw [lt_iff_le_not_ge, PL.le_iff, PL.le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (h ▸ List.prefix_refl _)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h.length_le))⟩

theorem prefixes_finite (t : List ℕ) : {p : List ℕ | p <+: t}.Finite := by
  have : {p : List ℕ | p <+: t} = ↑t.inits.toFinset := by
    ext p; simp [List.mem_inits]
  rw [this]; exact Finset.finite_toSet _

theorem pred_PL (P : Set (PL)) (t : PL) :
    A.pred (P : Set PL) t = {s | s ∈ P ∧ B.StrictPrefix s t} := by
  ext s
  simp only [A.pred, Set.mem_ofPred_eq]
  rw [PL.lt_iff]

theorem pred_finite_PL (P : Set (PL)) (t : PL) : (A.pred (P : Set PL) t).Finite := by
  rw [pred_PL]
  exact (prefixes_finite t).subset (fun s hs => hs.2.1)

theorem isTree_PL (P : Set (PL)) : A.IsTree (P : Set PL) := by
  intro t ht
  refine ⟨?_, (pred_finite_PL P t).wellFoundedOn⟩
  intro x hx y hy _
  have hx' : (x : PL) <+: t := ((PL.lt_iff x t).1 hx.2).1
  have hy' : (y : PL) <+: t := ((PL.lt_iff y t).1 hy.2).1
  exact List.prefix_or_prefix_of_prefix hx' hy'

theorem level_PL_iff (P : Set (PL)) (t : PL) (n : ℕ) :
    t ∈ A.level (P : Set PL) n ↔ t ∈ B.SLevel P n := by
  have hfin : {p | p ∈ P ∧ B.StrictPrefix p t}.Finite := by
    rw [← pred_PL]; exact pred_finite_PL P t
  unfold A.level B.SLevel
  simp only [Set.mem_ofPred_eq]
  rw [pred_PL]
  exact and_congr_right fun _ => encard_eq_iff hfin n

theorem isOmegaTree_PL_iff (P : Set (PL)) :
    A.IsOmegaTree (P : Set PL) ↔ B.IsOmegaTree P := by
  unfold A.IsOmegaTree B.IsOmegaTree
  constructor
  · rintro ⟨-, hne, -, hmax⟩
    exact ⟨hne, fun s hs => by
      obtain ⟨u, hu, hlt⟩ := hmax s hs
      exact ⟨u, hu, (PL.lt_iff s u).1 hlt⟩⟩
  · rintro ⟨hne, hmax⟩
    exact ⟨isTree_PL P, hne, fun t _ => pred_finite_PL P t, fun s hs => by
      obtain ⟨u, hu, hlt⟩ := hmax s hs
      exact ⟨u, hu, (PL.lt_iff s u).2 hlt⟩⟩

theorem IS_PL (P : Set (PL)) (p q : PL) :
    q ∈ A.IS (P : Set PL) p ↔ B.IsImmSucc P p q := by
  unfold A.IS B.IsImmSucc
  simp only [Set.mem_ofPred_eq, PL.lt_iff]
  exact Iff.rfl

theorem level_T_PL {T : Set (PL)} (hT : B.IsFSTree T) (t : PL) (n : ℕ) :
    t ∈ A.level (T : Set PL) n ↔ t ∈ B.TLevel T n := by
  rw [level_PL_iff, B.sLevel_eq_tLevel hT]

theorem immSucc_form {T : Set (List ℕ)} (hT : B.IsFSTree T) {p q : List ℕ}
    (h : B.IsImmSucc T p q) : ∃ a : ℕ, q = p ++ [a] := by
  obtain ⟨hqT, ⟨hpre, hne⟩, hno⟩ := h
  obtain ⟨r, hr⟩ := hpre
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact absurd (by rw [List.append_nil] at hr; exact hr) hne
  · exact ⟨a, hr.symm⟩
  · exfalso
    apply hno
    have hpre2 : p ++ [a] <+: q := ⟨b :: r, by rw [← hr]; simp [List.append_assoc]⟩
    refine ⟨p ++ [a], hT.prefix_closed _ hqT _ hpre2, ⟨List.prefix_append _ _, ?_⟩,
      ⟨hpre2, ?_⟩⟩
    · intro h; have := congrArg List.length h; simp at this
    · intro h; have := congrArg List.length (h.trans hr.symm); simp at this

theorem isFSTree_A {T : Set (PL)} (hT : B.IsFSTree T) :
    A.IsOmegaTree (T : Set PL) ∧ A.IsRooted (T : Set PL) ∧ A.FinitelySplitting (T : Set PL) := by
  refine ⟨(isOmegaTree_PL_iff T).2 (B.self_stronglyEmbedded hT).1, ⟨[], ?_⟩, ?_⟩
  · ext t
    have := level_T_PL hT t 0
    rw [this]
    simp only [B.TLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hT.root, h⟩⟩
  · intro p hp
    have hfin := hT.fin_split p hp
    refine (hfin.image (fun a => (show List ℕ from p) ++ [a])).subset ?_
    intro q hq
    have hq2 := (IS_PL T p q).1 hq
    obtain ⟨a, ha⟩ := immSucc_form hT hq2
    refine ⟨a, ?_, ha.symm⟩
    have := hq2.1
    rw [ha] at this
    exact this

theorem cond2_PL {S T : Set (PL)} :
    (∀ s ∈ (S : Set PL), (∃ s' ∈ (S : Set PL), s < s') → ∀ t ∈ A.IS (T : Set PL) s,
      (A.Succ (T : Set PL) t ∩ A.IS (S : Set PL) s).encard = 1) ↔
    (∀ s ∈ S, (∃ q ∈ S, B.StrictPrefix s q) →
      ∀ t, B.IsImmSucc T s t → ∃! q, q ∈ T ∧ t <+: q ∧ B.IsImmSucc S s q) := by
  have key : ∀ s t : PL, (A.Succ (T : Set PL) t ∩ A.IS (S : Set PL) s).encard = 1 ↔
      ∃! q, q ∈ T ∧ t <+: q ∧ B.IsImmSucc S s q := by
    intro s t
    have hmem : ∀ q : PL, q ∈ A.Succ (T : Set PL) t ∩ A.IS (S : Set PL) s ↔
        (q ∈ T ∧ t <+: q ∧ B.IsImmSucc S s q) := by
      intro q
      rw [Set.mem_inter_iff, IS_PL]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
    rw [Set.encard_eq_one]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, (hmem x).1 (hx ▸ rfl), fun q hq => ?_⟩
      have := (hmem q).2 hq
      rw [hx] at this
      exact this
    · rintro ⟨x, hx, huniq⟩
      refine ⟨x, ?_⟩
      ext q
      rw [hmem, Set.mem_singleton_iff]
      exact ⟨fun h => huniq q h, fun h => h ▸ hx⟩
  constructor
  · intro h s hs ⟨q, hq, hlt⟩ t ht
    exact (key s t).1 (h s hs ⟨q, hq, (PL.lt_iff s q).2 hlt⟩ t ((IS_PL T s t).2 ht))
  · intro h s hs ⟨q, hq, hlt⟩ t ht
    exact (key s t).2 (h s hs ⟨q, hq, (PL.lt_iff s q).1 hlt⟩ t ((IS_PL T s t).1 ht))

/-- From B's strong embedding (with a level function) to A's. -/
theorem stronglyEmbedded_A {S T : Set (PL)} (hT : B.IsFSTree T) {f : ℕ → ℕ}
    (h : B.StronglyEmbedded S T f) : A.StronglyEmbedded (S : Set PL) (T : Set PL) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, cond2_PL.2 h2, f, h3, fun n (t : PL) ht => ?_⟩
  exact (level_T_PL hT t _).2 (h4 n ((level_PL_iff S t n).1 ht))

/-- From A's strong embedding plus a common level function to B's. -/
theorem stronglyEmbedded_B {S T : Set (PL)} (hT : B.IsFSTree T) {f : ℕ → ℕ}
    (hf : StrictMono f) (h : A.StronglyEmbedded (S : Set PL) (T : Set PL))
    (hlev : ∀ n, A.level (S : Set PL) n ⊆ A.level (T : Set PL) (f n)) :
    B.StronglyEmbedded S T f := by
  obtain ⟨h1, h2, -, -, -⟩ := h
  refine ⟨h1, cond2_PL.1 h2, hf, fun n (t : PL) ht => ?_⟩
  exact (level_T_PL hT t _).1 (hlev n ((level_PL_iff S t n).2 ht))

end PLsec

section Forward

theorem A_to_B (hA : A.Statement) : B.Statement := by
  intro d r T hT c
  let T' : Fin d → Set PL := T
  have hTA : ∀ i, A.IsOmegaTree (T' i) ∧ A.IsRooted (T' i) ∧
      A.FinitelySplitting (T' i) := fun i => isFSTree_A (T := T' i) (hT i)
  let C : Fin r → Set ((i : Fin d) → PL) :=
    fun k => {x | x ∈ A.levelProduct (β := fun _ : Fin d => PL) (T') ∧
      c x = k}
  have hC : A.levelProduct (β := fun _ : Fin d => PL) (T') = ⋃ j, C j := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun hx => ⟨c x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  obtain ⟨S, hS, k, hk⟩ := hA d r (fun _ => PL) (T') hTA C hC
  have hex : ∀ i, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ n, A.level (S i) n ⊆ A.level (T' i) (f n) := fun i => (hS i).2.2.2
  choose f hf hlev using hex
  have hSomega : ∀ i, A.IsOmegaTree (S i) := fun i => (hS i).1
  -- the level functions agree
  have hall : ∀ i j n, f i n = f j n := by
    intro i j n
    choose x hx using fun i => level_nonempty (hSomega i) n
    have hxS : x ∈ A.levelProduct (β := fun _ : Fin d => PL) S :=
      Set.mem_iUnion.2 ⟨n, fun i _ => hx i⟩
    have hxC := hk hxS
    have hxT := hxC.1
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hxT
    have h1 : f i n = m := level_disjoint (hTA i).1 (hlev i n (hx i)) (hm i trivial)
    have h2 : f j n = m := level_disjoint (hTA j).1 (hlev j n (hx j)) (hm j trivial)
    rw [h1, h2]
  let F : ℕ → ℕ := fun n => if h : 0 < d then f ⟨0, h⟩ n else n
  have hF : ∀ i n, F n = f i n := by
    intro i n
    simp only [F, dif_pos (Fin.pos i)]
    exact hall _ _ _
  have hFmono : StrictMono F := by
    by_cases hd : 0 < d
    · have : F = f ⟨0, hd⟩ := by funext n; simp only [F, dif_pos hd]
      rw [this]; exact hf _
    · have : F = id := by funext n; simp only [F, dif_neg hd, id]
      rw [this]; exact strictMono_id
  refine ⟨S, F, fun i => ⟨(isOmegaTree_PL_iff _).1 (hSomega i), ?_⟩, k, ?_⟩
  · refine stronglyEmbedded_B (hT i) hFmono (hS i).2 ?_
    intro n
    rw [hF i n]; exact hlev i n
  · intro n x hx
    have hxS : x ∈ A.levelProduct (β := fun _ : Fin d => PL) S :=
      Set.mem_iUnion.2 ⟨n, fun i _ => (level_PL_iff _ _ _).2 (hx i)⟩
    exact (hk hxS).2

end Forward

section Code

variable {α : Type} [PartialOrder α] {T : Set α}

theorem IS_unique (hT : A.IsTree T) {p p' t : α} (hp : p ∈ T) (hp' : p' ∈ T)
    (h : t ∈ A.IS T p) (h' : t ∈ A.IS T p') : p = p' := by
  by_contra hne
  have e1 : p ∈ A.pred T t := ⟨hp, h.2.1⟩
  have e2 : p' ∈ A.pred T t := ⟨hp', h'.2.1⟩
  rcases (hT t h.1).1 e1 e2 hne with h1 | h1
  · exact h.2.2 ⟨p', hp', lt_of_le_of_ne h1 hne, h'.2.1⟩
  · exact h'.2.2 ⟨p, hp, lt_of_le_of_ne h1 (Ne.symm hne), h.2.1⟩

/-- Code of a node: the list of labels along the path from the root, by recursion on the level. -/
def codeF (par : α → α) (g : α → α → ℕ) : ℕ → α → List ℕ
  | 0, _ => []
  | n + 1, t => codeF par g n (par t) ++ [g (par t) t]

theorem code_props (hΩ : A.IsOmegaTree T) (hR : A.IsRooted T) (hF : A.FinitelySplitting T)
    (g : α → α → ℕ) (hg : ∀ p ∈ T, Set.InjOn (g p) (A.IS T p)) (code : α → List ℕ)
    (c0 : ∀ t ∈ T, (A.pred T t).ncard = 0 → code t = [])
    (cs : ∀ t ∈ T, ∀ n, (A.pred T t).ncard = n + 1 →
      ∃ p ∈ T, t ∈ A.IS T p ∧ (A.pred T p).ncard = n ∧ code t = code p ++ [g p t]) :
    (∀ x ∈ T, ∀ y ∈ T, code x <+: code y ↔ x ≤ y) ∧ B.IsFSTree (code '' T) := by
  have hlen : ∀ n, ∀ t ∈ T, (A.pred T t).ncard = n → (code t).length = n := by
    intro n
    induction n with
    | zero => intro t ht h0; simp [c0 t ht h0]
    | succ n ih =>
      intro t ht hn
      obtain ⟨p, hp, _, hpn, hc⟩ := cs t ht n hn
      rw [hc, List.length_append, ih p hp hpn]; rfl
  have hr0 : hR.choose ∈ A.level T 0 := by
    exact (Set.ext_iff.1 hR.choose_spec _).2 rfl
  have hroot : ∀ t ∈ T, (A.pred T t).ncard = 0 → t = hR.choose := by
    intro t ht h0
    have : t ∈ A.level T 0 := (mem_level_iff hΩ).2 ⟨ht, h0⟩
    exact (Set.ext_iff.1 hR.choose_spec _).1 this
  have hinj : ∀ n, ∀ x ∈ T, ∀ y ∈ T, (A.pred T x).ncard = n → (A.pred T y).ncard = n →
      code x = code y → x = y := by
    intro n
    induction n with
    | zero => intro x hx y hy hx0 hy0 _; rw [hroot x hx hx0, hroot y hy hy0]
    | succ n ih =>
      intro x hx y hy hxn hyn hxy
      obtain ⟨px, hpx, hISx, hpxn, hcx⟩ := cs x hx n hxn
      obtain ⟨py, hpy, hISy, hpyn, hcy⟩ := cs y hy n hyn
      rw [hcx, hcy] at hxy
      obtain ⟨h1, h2⟩ := List.append_inj' hxy rfl
      have hpp : px = py := ih px hpx py hpy hpxn hpyn h1
      subst hpp
      exact hg px hpx hISx hISy (by simpa using h2)
  have hle : ∀ n, ∀ y ∈ T, (A.pred T y).ncard = n → ∀ x ∈ T, x ≤ y → code x <+: code y := by
    intro n
    induction n with
    | zero =>
      intro y hy hn x hx hxy
      rcases hxy.lt_or_eq with h | h
      · have := lvl_lt hΩ hx hy h; omega
      · rw [h]
    | succ n ih =>
      intro y hy hn x hx hxy
      obtain ⟨p, hp, hIS, hpn, hc⟩ := cs y hy n hn
      rcases hxy.lt_or_eq with h | h
      · have hx' : x ∈ A.pred T y := ⟨hx, h⟩
        rw [pred_insert hΩ.1 hp hIS] at hx'
        have hxp : x ≤ p := by
          rcases hx' with rfl | hx'
          · exact le_rfl
          · exact hx'.2.le
        rw [hc]
        exact (ih p hp hpn x hx hxp).trans (List.prefix_append _ _)
      · rw [h]
  have hpre : ∀ n, ∀ y ∈ T, (A.pred T y).ncard = n → ∀ x ∈ T, code x <+: code y → x ≤ y := by
    intro n
    induction n with
    | zero =>
      intro y hy hn x hx hxy
      have hcy := c0 y hy hn
      rw [hcy, List.prefix_nil] at hxy
      have hx0 : (A.pred T x).ncard = 0 := by
        have := hlen _ x hx rfl
        rw [hxy] at this; simpa using this.symm
      exact (hinj 0 x hx y hy hx0 hn (by rw [hxy, hcy])).le
    | succ n ih =>
      intro y hy hn x hx hxy
      obtain ⟨p, hp, hIS, hpn, hc⟩ := cs y hy n hn
      rw [hc, List.prefix_concat_iff] at hxy
      rcases hxy with h | h
      · have hxl : (A.pred T x).ncard = n + 1 := by
          have h1 := hlen _ x hx rfl
          rw [h, ← hc, hlen _ y hy hn] at h1
          omega
        exact (hinj _ x hx y hy hxl hn (by rw [h, hc])).le
      · exact (ih p hp hpn x hx h).trans hIS.2.1.le
  refine ⟨fun x hx y hy => ⟨fun h => hpre _ y hy rfl x hx h, fun h => hle _ y hy rfl x hx h⟩, ?_⟩
  -- the image is a rooted finitely splitting tree
  have hpc : ∀ n, ∀ t ∈ T, (A.pred T t).ncard = n → ∀ y, y <+: code t → ∃ z ∈ T, code z = y := by
    intro n
    induction n with
    | zero =>
      intro t ht hn y hy
      refine ⟨t, ht, ?_⟩
      rw [c0 t ht hn, List.prefix_nil] at hy
      rw [c0 t ht hn, hy]
    | succ n ih =>
      intro t ht hn y hy
      obtain ⟨p, hp, _, hpn, hc⟩ := cs t ht n hn
      rw [hc, List.prefix_concat_iff] at hy
      rcases hy with h | h
      · exact ⟨t, ht, by rw [hc, h]⟩
      · exact ih p hp hpn y h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hR.choose, hr0.1, c0 _ hr0.1 ((mem_level_iff hΩ).1 hr0).2⟩
  · rintro x ⟨t, ht, rfl⟩ y hy
    obtain ⟨z, hz, rfl⟩ := hpc _ t ht rfl y hy
    exact ⟨z, hz, rfl⟩
  · rintro x ⟨t, ht, rfl⟩
    obtain ⟨u, hu⟩ := exists_IS hΩ ht
    have hun : (A.pred T u).ncard = (A.pred T t).ncard + 1 := ncard_pred_IS hΩ ht hu
    obtain ⟨p, hp, hISp, hpn, hc⟩ := cs u hu.1 _ hun
    have : p = t := IS_unique hΩ.1 hp ht hISp hu
    subst this
    exact ⟨g p u, u, hu.1, hc⟩
  · rintro x ⟨t, ht, rfl⟩
    refine ((hF t ht).image (g t)).subset ?_
    rintro a ⟨z, hz, hza⟩
    have hl1 := hlen _ z hz rfl
    have hl2 := hlen _ t ht rfl
    rw [hza, List.length_append] at hl1
    have hzn : (A.pred T z).ncard = (A.pred T t).ncard + 1 := by
      have := hlen _ z hz rfl
      rw [hza] at this; simp at this; omega
    obtain ⟨p, hp, hISp, hpn, hc⟩ := cs z hz _ hzn
    rw [hc] at hza
    obtain ⟨h1, h2⟩ := List.append_inj' hza rfl
    have hpt : p = t := hinj _ p hp t ht hpn rfl h1
    subst hpt
    exact ⟨z, hISp, by simpa using h2⟩

theorem exists_code (hΩ : A.IsOmegaTree T) (hR : A.IsRooted T) (hF : A.FinitelySplitting T) :
    ∃ code : α → List ℕ, (∀ x ∈ T, ∀ y ∈ T, code x <+: code y ↔ x ≤ y) ∧
      B.IsFSTree (code '' T) := by
  classical
  have hg : ∀ p : α, ∃ g : α → ℕ, p ∈ T → Set.InjOn g (A.IS T p) := by
    intro p
    by_cases hp : p ∈ T
    · obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 (hF p hp).countable
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose g hg using hg
  let par : α → α := fun t => if h : ∃ p ∈ T, t ∈ A.IS T p then h.choose else t
  let code : α → List ℕ := fun t => codeF par (fun p t => g p t) (A.pred T t).ncard t
  refine ⟨code, code_props hΩ hR hF (fun p t => g p t) (fun p hp => hg p hp) code ?_ ?_⟩
  · intro t _ h0
    show codeF par (fun p t => g p t) (A.pred T t).ncard t = []
    rw [h0]; rfl
  · intro t ht n hn
    obtain ⟨p, hp, hIS, hpn⟩ := exists_parent hΩ ht hn
    refine ⟨p, hp, hIS, hpn, ?_⟩
    have hpar : par t = p := by
      have hex : ∃ p ∈ T, t ∈ A.IS T p := ⟨p, hp, hIS⟩
      simp only [par, dif_pos hex]
      exact IS_unique hΩ.1 hex.choose_spec.1 hp hex.choose_spec.2 hIS
    show codeF par (fun p t => g p t) (A.pred T t).ncard t =
      codeF par (fun p t => g p t) (A.pred T p).ncard p ++ [g p t]
    rw [hn, hpn]
    simp only [codeF, hpar]

end Code

section Backward

theorem B_to_A (hB : B.Statement) : A.Statement := by
  classical
  intro d r α _ T hT C hC
  choose code hcode1 hcode2 using fun i => exists_code (hT i).1 (hT i).2.1 (hT i).2.2
  -- the root tuple lies in the level product, so the colour set is nonempty
  have hx0 : (fun i => (hT i).2.1.choose) ∈ A.levelProduct T :=
    Set.mem_iUnion.2 ⟨0, fun i _ => (Set.ext_iff.1 (hT i).2.1.choose_spec _).2 rfl⟩
  obtain ⟨j0, -⟩ := Set.mem_iUnion.1 (hC ▸ hx0)
  have hcol : ∀ x : (i : Fin d) → α i, ∃ k : Fin r, x ∈ A.levelProduct T → x ∈ C k := by
    intro x
    by_cases hx : x ∈ A.levelProduct T
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hC ▸ hx)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨j0, fun h => absurd h hx⟩
  choose col hcol using hcol
  let c : (Fin d → List ℕ) → Fin r := fun x' =>
    if h : ∃ x ∈ A.levelProduct T, (fun i => code i (x i)) = x' then col h.choose else j0
  obtain ⟨S', f, hS', k, hk⟩ := hB d r (fun i => code i '' T i) hcode2 c
  let S : (i : Fin d) → Set (α i) := fun i => {t | t ∈ T i ∧ code i t ∈ S' i}
  have hSsub : ∀ i, S i ⊆ T i := fun i t ht => ht.1
  have himg : ∀ i, code i '' S i = S' i := by
    intro i
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht.2
    · intro hs
      obtain ⟨t, ht, rfl⟩ := (hS' i).2.1 hs
      exact ⟨t, ⟨ht, hs⟩, rfl⟩
  let e : (i : Fin d) → α i → PL := fun i t => code i t
  let S'' : Fin d → Set PL := S'
  let T'' : Fin d → Set PL := fun i => code i '' T i
  have hP : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, e i x ≤ e i y ↔ x ≤ y := fun i => hcode1 i
  have himg' : ∀ i, e i '' S i = S'' i := himg
  have himgT : ∀ i, e i '' T i = T'' i := fun i => rfl
  have hSE : ∀ i, A.StronglyEmbedded (S i) (T i) := by
    intro i
    refine stronglyEmbedded_of_image (e := e i) (hP i) (hSsub i) subset_rfl (hSsub i) ?_
    rw [himg', himgT]
    exact stronglyEmbedded_A (S := S' i) (T := code i '' T i) (hcode2 i) (hS' i).2
  have hSΩ : ∀ i, A.IsOmegaTree (S i) := by
    intro i
    refine isOmegaTree_of_image (e := e i) (hP i) (hSsub i) ?_
    rw [himg']
    exact (isOmegaTree_PL_iff (S' i)).2 (hS' i).1
  have hlev : ∀ i n, A.level (S i) n ⊆ A.level (T i) (f n) := by
    intro i n t ht
    have h1 : e i t ∈ A.level (S'' i) n := by
      rw [← himg' i, level_image (hP i) (hSsub i)]; exact ⟨t, ht, rfl⟩
    have h2 : e i t ∈ A.level (T'' i) (f n) :=
      (level_T_PL (hcode2 i) _ _).2 ((hS' i).2.2.2.2 n ((level_PL_iff _ _ _).1 h1))
    rw [← himgT i, level_image (hP i) subset_rfl] at h2
    obtain ⟨u, hu, hut⟩ := h2
    have : u = t := injOn_of (hP i) hu.1 (hSsub i ht.1) hut
    exact this ▸ hu
  refine ⟨S, fun i => ⟨hSΩ i, hSE i⟩, k, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  have hxT : x ∈ A.levelProduct T :=
    Set.mem_iUnion.2 ⟨f n, fun i _ => hlev i n (hn i trivial)⟩
  have hc : c (fun i => code i (x i)) = k := by
    refine hk n _ (fun i => ?_)
    have h1 : e i (x i) ∈ A.level (S'' i) n := by
      rw [← himg' i, level_image (hP i) (hSsub i)]; exact ⟨x i, hn i trivial, rfl⟩
    exact (level_PL_iff _ _ _).1 h1
  have hex : ∃ y ∈ A.levelProduct T, (fun i => code i (y i)) = (fun i => code i (x i)) :=
    ⟨x, hxT, rfl⟩
  have hc' : c (fun i => code i (x i)) = col hex.choose := dif_pos hex
  obtain ⟨hyT, hyx⟩ := hex.choose_spec
  have hmem : ∀ z ∈ A.levelProduct T, ∀ i, z i ∈ T i := by
    intro z hz i
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
    exact (hm i trivial).1
  have hyx' : hex.choose = x := by
    funext i
    have h := congrFun hyx i
    have hy1 := hmem _ hyT i
    have hx1 := hmem _ hxT i
    exact le_antisymm ((hcode1 i _ hy1 _ hx1).1 (h ▸ List.prefix_refl _))
      ((hcode1 i _ hx1 _ hy1).1 (h ▸ List.prefix_refl _))
  have hcolk : col hex.choose = k := hc'.symm.trans hc
  have h3 := hcol hex.choose hyT
  rw [hcolk, hyx'] at h3
  exact h3

end Backward

end TuriMath.HalpernLauchli.Equiv

namespace TuriMath.HalpernLauchli

/-- **A ↔ B**: the two statements of the Halpern–Läuchli theorem are equivalent. Each direction
takes the other statement as its hypothesis and applies it to a translated instance
(`Equiv.A_to_B`: B's trees are viewed as subsets of `List ℕ` with the initial-segment order;
`Equiv.B_to_A`: every rooted finitely splitting ω-tree is order-isomorphic to a set of finite
sequences, via `Equiv.exists_code`). -/
theorem equiv : A.Statement ↔ B.Statement :=
  Iff.intro (fun h => Equiv.A_to_B h) (fun h => Equiv.B_to_A h)

end TuriMath.HalpernLauchli
