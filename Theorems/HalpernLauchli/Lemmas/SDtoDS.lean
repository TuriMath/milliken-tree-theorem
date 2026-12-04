import Theorems.HalpernLauchli.Lemmas.Level

/-!
# Halpern–Läuchli, Lemma 3: `SD_d ⇒ DS_d` (Unger Claim 3)

Level-matrix form: `dsLev_of_sdLev : SDLev d → DSLev d`, hence `ds_of_sd : SD d → DS d`.

Proof (Unger): suppose `DS_d` fails for `(T, c)`. Each `x̄ ∈ ∏ Tᵢ` has a height `κ x̄` at which no
monochromatic dense level matrix exists (and then none at any larger height). Choose levels
`ℓ 0 = 0 < ℓ 1 < ⋯` with `κ x̄ ≤ ℓ (n+1)` whenever all `xᵢ` have height `≤ ℓ n` (finite max).
Restrict the trees to the levels `ℓ n`, re-coded as `List ℕ` trees (`Res`): a node `s` of height
`ℓ n` becomes the list `phi n s` of length `n` whose `m`-th entry codes `s↾ℓ(m+1)`. Apply `SDLev`
to the restricted trees and pull the matrix back along `psi` (decode the last entry).
-/

namespace TuriMath.HalpernLauchli.Lemmas

open TuriMath.HalpernLauchli.B

section Restrict

variable (ℓ : ℕ → ℕ)

/-- Re-coding of a node of height `ℓ n`: the list of codes of its restrictions to `ℓ 1, …, ℓ n`. -/
def phi (n : ℕ) (s : List ℕ) : List ℕ :=
  (List.range n).map fun m => Encodable.encode (s.take (ℓ (m + 1)))

/-- Inverse of `phi` on its image: decode the last entry. -/
def psi (u : List ℕ) : List ℕ :=
  if h : u = [] then [] else (Encodable.decode (α := List ℕ) (u.getLast h)).getD []

/-- The restriction of `T` to the levels `ℓ n`, re-coded as a tree of `List ℕ`. -/
def Res (T : Set (List ℕ)) : Set (List ℕ) :=
  {u | ∃ n s, s ∈ T ∧ s.length = ℓ n ∧ u = phi ℓ n s}

theorem phi_length (n : ℕ) (s : List ℕ) : (phi ℓ n s).length = n := by simp [phi]

theorem phi_succ (n : ℕ) (s : List ℕ) :
    phi ℓ (n + 1) s = phi ℓ n s ++ [Encodable.encode (s.take (ℓ (n + 1)))] := by
  simp [phi, List.range_succ]

theorem phi_take {m n : ℕ} (h : m ≤ n) (s : List ℕ) : (phi ℓ n s).take m = phi ℓ m s := by
  simp [phi, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem phi_take_eq (hℓ : Monotone ℓ) (n : ℕ) (s : List ℕ) :
    phi ℓ n s = phi ℓ n (s.take (ℓ n)) := by
  unfold phi
  refine List.map_congr_left fun m hm => ?_
  simp only [List.mem_range] at hm
  rw [List.take_take, min_eq_left (hℓ (by omega : m + 1 ≤ n))]

theorem psi_phi (h0 : ℓ 0 = 0) {n : ℕ} {s : List ℕ} (hs : s.length = ℓ n) :
    psi (phi ℓ n s) = s := by
  cases n with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.1 (by rw [hs, h0])
    simp [psi, phi, this]
  | succ k =>
    rw [phi_succ]
    unfold psi
    split
    · rename_i h; simp at h
    · simp only [List.getLast_append_singleton, Encodable.encodek, Option.getD_some]
      exact List.take_of_length_le (le_of_eq hs)

theorem phi_inj (h0 : ℓ 0 = 0) {n : ℕ} {s s' : List ℕ} (hs : s.length = ℓ n)
    (hs' : s'.length = ℓ n) (h : phi ℓ n s = phi ℓ n s') : s = s' := by
  rw [← psi_phi ℓ h0 hs, h, psi_phi ℓ h0 hs']

theorem phi_prefix_iff (hℓ : Monotone ℓ) (h0 : ℓ 0 = 0) {m n : ℕ} (hmn : m ≤ n) {s s' : List ℕ}
    (hs : s.length = ℓ n) (hs' : s'.length = ℓ m) :
    phi ℓ m s' <+: phi ℓ n s ↔ s' <+: s := by
  have hlen : (s.take (ℓ m)).length = ℓ m := by
    rw [List.length_take, hs]; exact min_eq_left (hℓ hmn)
  constructor
  · intro h
    have e := List.prefix_iff_eq_take.1 h
    rw [phi_length, phi_take ℓ hmn, phi_take_eq ℓ hℓ m s] at e
    have := phi_inj ℓ h0 hs' hlen e
    rw [this]; exact List.take_prefix _ _
  · intro h
    have e := List.prefix_iff_eq_take.1 h
    rw [hs'] at e
    rw [e, ← phi_take_eq ℓ hℓ m s, ← phi_take ℓ hmn s]
    exact List.take_prefix _ _

variable {ℓ}

theorem isFSTree_res {T : Set (List ℕ)} (hℓ : StrictMono ℓ) (h0 : ℓ 0 = 0) (hT : IsFSTree T) :
    IsFSTree (Res ℓ T) where
  root := ⟨0, [], hT.root, by simp [h0], by simp [phi]⟩
  prefix_closed := by
    rintro u ⟨n, s, hs, hl, rfl⟩ v hv
    have hvl : v.length ≤ n := by simpa [phi_length] using hv.length_le
    have e := List.prefix_iff_eq_take.1 hv
    rw [phi_take ℓ hvl, phi_take_eq ℓ hℓ.monotone v.length s] at e
    refine ⟨v.length, s.take (ℓ v.length), hT.prefix_closed s hs _ (List.take_prefix _ _), ?_, e⟩
    rw [List.length_take, hl]; exact min_eq_left (hℓ.monotone hvl)
  no_max := by
    rintro u ⟨n, s, hs, hl, rfl⟩
    obtain ⟨s', hs', hss'⟩ := exists_level_ext hT hs (l := ℓ (n + 1))
      (by rw [hl]; exact (hℓ (Nat.lt_succ_self n)).le)
    refine ⟨Encodable.encode s', n + 1, s', hs'.1, hs'.2, ?_⟩
    rw [phi_succ, List.take_of_length_le (le_of_eq hs'.2), phi_take_eq ℓ hℓ.monotone n s']
    congr 2
    have := List.prefix_iff_eq_take.1 hss'
    rw [hl] at this
    exact this
  fin_split := by
    rintro u ⟨n, s, hs, hl, rfl⟩
    refine ((tLevel_finite hT (ℓ (n + 1))).image Encodable.encode).subset ?_
    rintro a ⟨m, s', hs', hl', heq⟩
    have hm : n + 1 = m := by simpa [phi_length] using congrArg List.length heq
    subst hm
    rw [phi_succ] at heq
    have := (List.append_inj heq (by simp [phi_length])).2
    have ha : a = Encodable.encode (s'.take (ℓ (n + 1))) := by simpa using this
    rw [List.take_of_length_le (le_of_eq hl')] at ha
    exact ⟨s', ⟨hs', hl'⟩, ha.symm⟩

theorem res_psi (h0 : ℓ 0 = 0) {T : Set (List ℕ)} {u : List ℕ} (hu : u ∈ Res ℓ T) :
    psi u ∈ T ∧ (psi u).length = ℓ u.length ∧ u = phi ℓ u.length (psi u) := by
  obtain ⟨n, s, hs, hl, rfl⟩ := hu
  rw [phi_length, psi_phi ℓ h0 hl]
  exact ⟨hs, hl, rfl⟩

end Restrict

/-! ## The main argument -/

/-- Density at a larger height gives density at a smaller one. -/
theorem isDense_anti {d : ℕ} {T : Fin d → Set (List ℕ)} (hT : ∀ i, IsFSTree (T i))
    {x : Fin d → List ℕ} {k k' : ℕ} (hkk : k ≤ k') {X : Fin d → Set (List ℕ)}
    (h : IsDense T x k' X) : IsDense T x k X := by
  refine ⟨h.1, fun t ht hab => ?_⟩
  have : ∀ i, ∃ t' ∈ TLevel (T i) k', t i <+: t' := fun i =>
    exists_level_ext (hT i) (ht i).1 (by rw [(ht i).2]; exact hkk)
  choose t' ht'1 ht'2 using this
  obtain ⟨y, hy1, hy2⟩ := h.2 t' ht'1 (fun i => (hab i).trans (ht'2 i))
  exact ⟨y, hy1, fun i => (ht'2 i).trans (hy2 i)⟩

/-- A monochromatic dense level matrix exists at height `k` above `x`. -/
def LevDn {d r : ℕ} (T : Fin d → Set (List ℕ)) (c : (Fin d → List ℕ) → Fin r)
    (x : Fin d → List ℕ) (k : ℕ) : Prop :=
  ∃ X : Fin d → Set (List ℕ), IsDense T x k X ∧ Mono c X ∧ IsLevelMatrix T X

theorem levDn_anti {d r : ℕ} {T : Fin d → Set (List ℕ)} (hT : ∀ i, IsFSTree (T i))
    {c : (Fin d → List ℕ) → Fin r} {x : Fin d → List ℕ} {k k' : ℕ} (hkk : k ≤ k')
    (h : LevDn T c x k') : LevDn T c x k := by
  obtain ⟨X, hd, hm, hl⟩ := h
  exact ⟨X, isDense_anti hT hkk hd, hm, hl⟩

/-- Levels `ℓ n` such that `κ x ≤ ℓ (n+1)` whenever all `xᵢ` have height `≤ ℓ n`. -/
theorem exists_levels {d : ℕ} {T : Fin d → Set (List ℕ)} (hT : ∀ i, IsFSTree (T i))
    (κ : (Fin d → List ℕ) → ℕ) :
    ∃ ℓ : ℕ → ℕ, ℓ 0 = 0 ∧ StrictMono ℓ ∧
      ∀ n, ∀ x ∈ FullProd T, (∀ i, (x i).length ≤ ℓ n) → κ x ≤ ℓ (n + 1) := by
  have : ∀ m, ∃ M, ∀ x ∈ FullProd T, (∀ i, (x i).length ≤ m) → κ x ≤ M := by
    intro m
    have hf : (Fr T (m + 1)).Finite := fr_finite hT (m + 1)
    exact ⟨hf.toFinset.sup κ, fun x hx hl => Finset.le_sup (f := κ)
      (hf.mem_toFinset.2 fun i => ⟨hx i, by have := hl i; omega⟩)⟩
  choose M hM using this
  let ℓ : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => max (a + 1) (M a)) n
  refine ⟨ℓ, rfl, strictMono_nat_of_lt_succ fun n => ?_, fun n x hx hl => ?_⟩
  · show _ < max _ _
    exact lt_max_of_lt_left (Nat.lt_succ_self _)
  · exact (hM _ x hx hl).trans (le_max_right _ _)

/-- **Unger Claim 3 (level-matrix form).** -/
theorem dsLev_of_sdLev {d : ℕ} (h : SDLev d) : DSLev d := by
  intro r T hT c
  by_contra hcon
  have hF : ∀ x, ∃ k, x ∈ FullProd T → ¬ LevDn T c x k := by
    intro x
    by_cases hx : x ∈ FullProd T
    · by_contra hh
      push Not at hh
      exact hcon ⟨x, hx, fun k => (hh k).2⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose κ hκ using hF
  obtain ⟨ℓ, h0, hℓ, hlev⟩ := exists_levels hT κ
  have hT' : ∀ i, IsFSTree (Res ℓ (T i)) := fun i => isFSTree_res hℓ h0 (hT i)
  obtain ⟨x', hx', k', hk', X', hd, ⟨j, hj⟩, ⟨m, hXm⟩⟩ :=
    h r (fun i => Res ℓ (T i)) hT' (fun y => c fun i => psi (y i))
  have hx'' : ∀ i, psi (x' i) ∈ T i ∧ (psi (x' i)).length = ℓ (x' i).length ∧
      x' i = phi ℓ (x' i).length (psi (x' i)) := fun i => res_psi h0 (hx' i)
  have hxT : (fun i => psi (x' i)) ∈ FullProd T := fun i => (hx'' i).1
  have hmem : ∀ i, ∀ u ∈ X' i, u ∈ Res ℓ (T i) ∧ u.length = m := fun i u hu => hXm i hu
  have hdn : LevDn T c (fun i => psi (x' i)) (ℓ k') := by
    refine ⟨fun i => psi '' X' i, ⟨fun i s ⟨u, hu, hs⟩ => ?_, ?_⟩, ⟨j, ?_⟩, ⟨ℓ m, ?_⟩⟩
    · rw [← hs]; exact (res_psi h0 (hd.1 i hu)).1
    · intro t ht hab
      have ht' : ∀ i, phi ℓ k' (t i) ∈ TLevel (Res ℓ (T i)) k' := fun i =>
        ⟨⟨k', t i, (ht i).1, (ht i).2, rfl⟩, phi_length _ _ _⟩
      have hab' : Above (fun i => phi ℓ k' (t i)) x' := by
        intro i
        have := (phi_prefix_iff ℓ hℓ.monotone h0 (m := (x' i).length) (n := k')
          (by have := hk' i; omega) (s := t i) (s' := psi (x' i)) (ht i).2 (hx'' i).2.1).2 (hab i)
        rw [← (hx'' i).2.2] at this
        exact this
      obtain ⟨y', hy'1, hy'2⟩ := hd.2 _ ht' hab'
      refine ⟨fun i => psi (y' i), fun i => ⟨y' i, hy'1 i, rfl⟩, fun i => ?_⟩
      obtain ⟨-, -, hye⟩ := res_psi h0 (hd.1 i (hy'1 i))
      have hlm := (hmem i _ (hy'1 i)).2
      have hkm : k' ≤ m := by
        have := (hy'2 i).length_le; rw [phi_length, hlm] at this; exact this
      have hh : phi ℓ k' (t i) <+: phi ℓ (y' i).length (psi (y' i)) := by
        rw [← hye]; exact hy'2 i
      rw [hlm] at hh
      exact (phi_prefix_iff ℓ hℓ.monotone h0 hkm (s := psi (y' i)) (s' := t i)
        (by rw [← hlm]; exact (res_psi h0 (hd.1 i (hy'1 i))).2.1) (ht i).2).1 hh
    · intro y hy
      choose y' hy'1 hy'2 using hy
      have : y = fun i => psi (y' i) := funext fun i => (hy'2 i).symm
      rw [this]; exact hj y' hy'1
    · rintro i s ⟨u, hu, rfl⟩
      obtain ⟨h1, h2, -⟩ := res_psi h0 (hmem i u hu).1
      exact ⟨h1, by rw [h2, (hmem i u hu).2]⟩
  by_cases hk0 : k' = 0
  · -- then `d = 0`
    have hd0 : ∀ i : Fin d, False := fun i => by have := hk' i; omega
    refine hκ _ hxT ⟨fun _ => ∅, ⟨fun i => (hd0 i).elim, fun t _ _ => ⟨t, fun i => (hd0 i).elim,
      fun i => (hd0 i).elim⟩⟩, ⟨c fun i => psi (x' i), fun y _ => ?_⟩, ⟨0, fun i => (hd0 i).elim⟩⟩
    congr 1; exact funext fun i => (hd0 i).elim
  · have hle : κ (fun i => psi (x' i)) ≤ ℓ k' := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      refine hlev k _ hxT fun i => ?_
      rw [(hx'' i).2.1]
      exact hℓ.monotone (by have := hk' i; omega)
    exact hκ _ hxT (levDn_anti hT hle hdn)

theorem ds_of_sd {d : ℕ} (h : SD d) : DS d := by
  intro r T hT c
  obtain ⟨x, hx, hk⟩ := dsLev_of_sdLev (sdLev_of_sd h) r T hT c
  exact ⟨x, hx, fun k => by
    obtain ⟨X, hd, hm, -⟩ := hk k
    exact ⟨X, hd, hm⟩⟩

end TuriMath.HalpernLauchli.Lemmas
