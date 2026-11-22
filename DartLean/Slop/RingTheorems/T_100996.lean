module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Injectivity.FIInjectiveSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100996` — Kasch (R) ∧ P-injective (R) ∧ f.g. socle (R) ⟹ semilocal

No citation: this project's own proof. A search of Nicholson–Yousif,
*Quasi-Frobenius Rings* (2003), Ch. 5 (Thm 5.51 needs the socle on the *other* side) and of their
papers on P-injective and mininjective rings found no such statement.

**Proof** (`KaschPInjSocle.P_24_of_P_81_left_of_P_95_left_of_P_99_left`, left-handed core: left
Kasch ∧ left P-injective ∧ f.g. left socle `S` ⟹ semilocal).  Write `l`, `r` for element
annihilators and `ann(k) = l(Rk)`; "minimal" means `Rk` is a minimal left ideal.
1. *Finitely many types.*  `S` is compact, so `S ≤ Rg₁ + ⋯ + Rgₙ` for minimal `gᵢ`.  For any
   minimal `k = ∑ aᵢgᵢ`, the elementwise "simple factor of a finite subdirect product" lemma
   (`exists_mul_of_forall`) gives `i` and `u` with `l(aᵢgᵢ) = l(uk)`, so
   `ann(k) = ann(gᵢ)` (`annL_mul_left`, `annL_mul_right`).
2. *Right annihilators of the components.*  `RgR ⊆ S` is a f.g. left ideal (`S` is Noetherian),
   so `P(g) := r(gR) = r(gc₁) ∩ ⋯ ∩ r(gcₚ)`, each `gcⱼ R` simple or zero (N-Y Thm 2.21,
   `MinInjKasch.isAtom_op`).
3. *`P(g)` is maximal two-sided* in the form: `P(g) ⊆ ann(k)` forces `ann(k) = P(g)`
   (`annR_eq_of_le`: build `q ∈ ann(k)` with `gcⱼ (1 - q) = 0` for all `j`).
4. *Distinctness*: `P(g) = P(g')` forces `ann(g) = ann(g')` (`annL_eq_of_annR`).  Step 1 on the
   right gives `w = gcⱼ`, `v = g'u ≠ 0` with `r(w) ⊆ r(v)`.  If `Rw ∩ Rv ≠ 0`, done.  Otherwise
   `l(w + v) ⊆ l(v)`, so P-injectivity gives `v = (w + v)c`; then `wc = v(1 - c) ≠ 0` and
   `ann(w) = ann(wc) = ann(v)`.  (Only right multiples by single elements are used: never
   `r(∑ xᵢR) = ⋂ r(xᵢ)`.)
5. *Pigeonhole.*  Each `P(gᵢ)` lies in a maximal left ideal `l(k)` (Kasch), so `P(gᵢ) = ann(gⱼ)`
   for some `j` (1, 3).  By 4, `i ↦ ann(gᵢ)` factors through `i ↦ P(gᵢ)`, so the finite sets
   `{P(gᵢ)} ⊆ {ann(gᵢ)}` have the same size and coincide.  Every maximal left ideal is `l(k)` with
   `ann(k)` some `ann(gᵢ) = P(gⱼ)`, so `⋂ P(gᵢ) ⊆ J`.  By 2, `⋂ P(gᵢ)` is a finite intersection
   of maximal right ideals, so `R ⧸ J` is right Artinian, and semilocality is left–right
   symmetric.
-/

namespace KaschPInjSocle

open MulOpposite

variable {R : Type u} [Ring R]

/-- `ann(k) = l(Rk)`, the annihilator of the left module `Rk`. -/
def annL (k x : R) : Prop := ∀ y : R, x * y * k = 0

theorem minL0_mul {k : R} (hk : DartLean.FISocle.IsMinElem k) (y : R) : DartLean.FISocle.IsMinElem (y * k) := fun a ha => by
  obtain ⟨b, hb⟩ := hk (a * y) (by rwa [mul_assoc])
  exact ⟨y * b, by rw [show y * b * (a * (y * k)) = y * (b * (a * y * k)) by
    simp only [mul_assoc], hb]⟩

theorem minL0_of_isAtom {k : R} (hk : IsAtom (Ideal.span ({k} : Set R))) : DartLean.FISocle.IsMinElem k :=
  fun a ha => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1
      (MinInjKasch.mem_span_of_isAtom hk (Ideal.mem_span_singleton'.2 ⟨a, rfl⟩) ha)
    exact ⟨b, hb⟩

theorem isAtom_of_minL0 {k : R} (hk0 : k ≠ 0) (hk : DartLean.FISocle.IsMinElem k) :
    IsAtom (Ideal.span ({k} : Set R)) :=
  MinInjKasch.isAtom_span_of_forall hk0 hk

theorem annL_mul_one {k x : R} (h : annL k x) : x * k = 0 := by simpa using h 1

/-- `ann` is unchanged by a nonzero right multiple: `Rkc ≅ Rk`. -/
theorem annL_mul_right {k : R} (hk : DartLean.FISocle.IsMinElem k) {c : R} (hc : k * c ≠ 0) (x : R) :
    annL (k * c) x ↔ annL k x := by
  refine ⟨fun h y => ?_, fun h y => by rw [← mul_assoc, h y, zero_mul]⟩
  by_contra hxy
  obtain ⟨b, hb⟩ := hk (x * y) hxy
  apply hc
  calc k * c = b * (x * y * k) * c := by rw [hb]
    _ = b * (x * y * (k * c)) := by simp only [mul_assoc]
    _ = 0 := by rw [h y, mul_zero]

/-- `ann` is unchanged by a nonzero left multiple: `Ruk = Rk`. -/
theorem annL_mul_left {k : R} (hk : DartLean.FISocle.IsMinElem k) {u : R} (hu : u * k ≠ 0) (x : R) :
    annL (u * k) x ↔ annL k x := by
  obtain ⟨b, hb⟩ := hk u hu
  refine ⟨fun h y => ?_, fun h y => by rw [← mul_assoc, mul_assoc x, h (y * u)]⟩
  rw [← hb, ← mul_assoc, mul_assoc x y b, h (y * b)]

/-- **A simple factor of a finite subdirect product, elementwise.**  If every `Rwᵢ` is simple or
zero and `⋂ l(wᵢ) ⊆ l(t)` with `t ≠ 0`, then some `l(wᵢ)` is contained in `l(ut)` with
`ut ≠ 0`. -/
theorem exists_mul_of_forall {ι : Type*} (w : ι → R) (s : Finset ι)
    (hw : ∀ i ∈ s, DartLean.FISocle.IsMinElem (w i)) :
    ∀ t : R, t ≠ 0 → (∀ x : R, (∀ i ∈ s, x * w i = 0) → x * t = 0) →
      ∃ i ∈ s, ∃ u : R, u * t ≠ 0 ∧ ∀ x : R, x * w i = 0 → x * (u * t) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun t ht h => absurd (by simpa using h 1 (by simp)) ht
  | @insert p s hp IH =>
    intro t ht h
    by_cases hA : ∀ x : R, (∀ i ∈ s, x * w i = 0) → x * t = 0
    · obtain ⟨i, hi, u, hu⟩ := IH (fun i hi => hw i (Finset.mem_insert_of_mem hi)) t ht hA
      exact ⟨i, Finset.mem_insert_of_mem hi, u, hu⟩
    push Not at hA
    obtain ⟨a, haA, hat⟩ := hA
    by_cases hB : ∀ x : R, (∀ i ∈ s, x * w i = 0) → x * w p = 0
    · exact absurd (h a fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hB a haA
        · exact haA i hi) hat
    push Not at hB
    obtain ⟨a', ha'A, ha'p⟩ := hB
    obtain ⟨b, hb⟩ := hw p (Finset.mem_insert_self p s) a' ha'p
    set e := b * a' with he
    have heA : ∀ i ∈ s, e * w i = 0 := fun i hi => by rw [he, mul_assoc, ha'A i hi, mul_zero]
    have hep : e * w p = w p := by rw [he, mul_assoc, hb]
    refine ⟨p, Finset.mem_insert_self p s, e, ?_, fun x hx => ?_⟩
    · intro het
      apply hat
      have hf : a * (1 - e) * t = 0 := h _ fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [mul_assoc, sub_mul, one_mul, hep, sub_self, mul_zero]
        · rw [mul_assoc, sub_mul, one_mul, heA i hi, sub_zero, haA i hi]
      calc a * t = a * (1 - e) * t + a * (e * t) := by noncomm_ring
        _ = 0 := by rw [hf, het, mul_zero, add_zero]
    · rw [← mul_assoc]
      exact h _ fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [mul_assoc, hep, hx]
        · rw [mul_assoc, heA i hi, mul_zero]

/-- The mirror of `exists_mul_of_forall`, for right annihilators. -/
theorem exists_mul_of_forall_right {ι : Type*} (w : ι → R) (s : Finset ι)
    (hw : ∀ i ∈ s, ∀ a : R, w i * a ≠ 0 → ∃ b : R, w i * a * b = w i) :
    ∀ t : R, t ≠ 0 → (∀ x : R, (∀ i ∈ s, w i * x = 0) → t * x = 0) →
      ∃ i ∈ s, ∃ u : R, t * u ≠ 0 ∧ ∀ x : R, w i * x = 0 → t * u * x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun t ht h => absurd (by simpa using h 1 (by simp)) ht
  | @insert p s hp IH =>
    intro t ht h
    by_cases hA : ∀ x : R, (∀ i ∈ s, w i * x = 0) → t * x = 0
    · obtain ⟨i, hi, u, hu⟩ := IH (fun i hi => hw i (Finset.mem_insert_of_mem hi)) t ht hA
      exact ⟨i, Finset.mem_insert_of_mem hi, u, hu⟩
    push Not at hA
    obtain ⟨a, haA, hat⟩ := hA
    by_cases hB : ∀ x : R, (∀ i ∈ s, w i * x = 0) → w p * x = 0
    · exact absurd (h a fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hB a haA
        · exact haA i hi) hat
    push Not at hB
    obtain ⟨a', ha'A, ha'p⟩ := hB
    obtain ⟨b, hb⟩ := hw p (Finset.mem_insert_self p s) a' ha'p
    set e := a' * b with he
    have heA : ∀ i ∈ s, w i * e = 0 := fun i hi => by rw [he, ← mul_assoc, ha'A i hi, zero_mul]
    have hep : w p * e = w p := by rw [he, ← mul_assoc, hb]
    refine ⟨p, Finset.mem_insert_self p s, e, ?_, fun x hx => ?_⟩
    · intro het
      apply hat
      have hf : t * ((1 - e) * a) = 0 := h _ fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [← mul_assoc, mul_sub, mul_one, hep, sub_self, zero_mul]
        · rw [← mul_assoc, mul_sub, mul_one, heA i hi, sub_zero, haA i hi]
      calc t * a = t * ((1 - e) * a) + t * e * a := by noncomm_ring
        _ = 0 := by rw [hf, het, zero_mul, add_zero]
    · rw [mul_assoc]
      exact h _ fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [← mul_assoc, hep, hx]
        · rw [← mul_assoc, heA i hi, zero_mul]

/-- **`r(sR)` is maximal among two-sided ideals, in the form needed here.**  If `sR` is a minimal
right ideal, `r(sR)` is a finite intersection `⋂ r(zⱼ)` with `zⱼ ∈ sR`, and `r(sR) ⊆ ann(k)` for
some `k ≠ 0`, then `ann(k) = r(sR)`. -/
theorem annR_eq_of_le {s k : R} (hs : ∀ a : R, s * a ≠ 0 → ∃ b : R, s = s * a * b) (hk : k ≠ 0)
    (C : Finset R) (hC : ∀ z ∈ C, ∃ c : R, z = s * c)
    (hP : ∀ x : R, (∀ z ∈ C, z * x = 0) → ∀ y : R, s * y * x = 0)
    (hle : ∀ x : R, (∀ y : R, s * y * x = 0) → annL k x) :
    ∀ x : R, annL k x → ∀ y : R, s * y * x = 0 := by
  classical
  have hadd : ∀ x x' : R, annL k x → annL k x' → annL k (x + x') := fun x x' h h' y => by
    rw [add_mul, add_mul, h y, h' y, add_zero]
  have hlm : ∀ (c x : R), annL k x → annL k (c * x) := fun c x h y => by
    have := h y
    simp only [mul_assoc] at this ⊢
    rw [this, mul_zero]
  have hrm : ∀ (x c : R), annL k x → annL k (x * c) := fun x c h y => by
    have := h (c * y)
    simp only [mul_assoc] at this ⊢
    exact this
  intro q0 hq0
  by_contra hne
  push Not at hne
  obtain ⟨r0, hr0⟩ := hne
  have key : ∀ z : R, s * z ≠ 0 → ∃ q : R, annL k q ∧ s * z * q = s * z := by
    intro z hz
    obtain ⟨b, hb⟩ := hs z hz
    have h1 : s * (z * (b * r0 * q0)) ≠ 0 := by
      have : s * (z * (b * r0 * q0)) = s * r0 * q0 := by
        calc s * (z * (b * r0 * q0)) = s * z * b * r0 * q0 := by noncomm_ring
          _ = s * r0 * q0 := by rw [← hb]
      rwa [this]
    obtain ⟨b', hb'⟩ := hs _ h1
    refine ⟨b * r0 * q0 * b' * z, hrm _ _ (hrm _ _ (hlm _ _ hq0)), ?_⟩
    calc s * z * (b * r0 * q0 * b' * z) = s * (z * (b * r0 * q0)) * b' * z := by noncomm_ring
      _ = s * z := by rw [← hb']
  have hind : ∀ D : Finset R, (∀ z ∈ D, ∃ c : R, z = s * c) →
      ∃ q : R, annL k q ∧ ∀ z ∈ D, z * (1 - q) = 0 := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fun y => by simp, by simp⟩
    | @insert z D hz IH =>
      intro hD
      obtain ⟨q, hq, hqD⟩ := IH fun z' hz' => hD z' (Finset.mem_insert_of_mem hz')
      obtain ⟨c, rfl⟩ := hD _ (Finset.mem_insert_self _ _)
      by_cases hv : s * c * (1 - q) = 0
      · exact ⟨q, hq, fun z' hz' => by
          rcases Finset.mem_insert.1 hz' with rfl | hz'
          · exact hv
          · exact hqD z' hz'⟩
      obtain ⟨q', hq', hvq⟩ := key (c * (1 - q)) (by rwa [← mul_assoc])
      refine ⟨q + q' - q * q', ?_, fun z' hz' => ?_⟩
      · rw [sub_eq_add_neg, ← neg_mul]
        exact hadd _ _ (hadd _ _ hq hq') (hlm _ _ hq')
      · have h1 : (1 : R) - (q + q' - q * q') = (1 - q) * (1 - q') := by noncomm_ring
        rw [h1, ← mul_assoc]
        rcases Finset.mem_insert.1 hz' with rfl | hz'
        · rw [mul_assoc s c, mul_sub, mul_one, hvq, sub_self]
        · rw [hqD z' hz', zero_mul]
  obtain ⟨q, hq, hqC⟩ := hind C hC
  have h1 : annL k (1 - q) := hle _ (hP _ hqC)
  have := annL_mul_one (hadd _ _ h1 hq)
  rw [sub_add_cancel, one_mul] at this
  exact hk this

/-- **Distinctness**: in a left P-injective ring, if `Rs`, `Rs'` are minimal left ideals, `sR`
is a minimal right ideal, `r(sR) = ⋂ r(zⱼ)` (`zⱼ ∈ sR`) and `r(sR) ⊆ r(s')`, then
`ann(s) = ann(s')`. -/
theorem annL_eq_of_annR (h95 : P_95.left R) {s s' : R} (hs : DartLean.FISocle.IsMinElem s) (hs' : DartLean.FISocle.IsMinElem s')
    (hs'0 : s' ≠ 0) (hsr : ∀ a : R, s * a ≠ 0 → ∃ b : R, s = s * a * b)
    (C : Finset R) (hC : ∀ z ∈ C, ∃ c : R, z = s * c)
    (hP : ∀ x : R, (∀ z ∈ C, z * x = 0) → s' * x = 0) (x : R) :
    annL s x ↔ annL s' x := by
  classical
  obtain ⟨w, hwC, u, hvu, hwv⟩ := exists_mul_of_forall_right (fun z => z) C
    (fun z hz a ha => by
      obtain ⟨c, rfl⟩ := hC z hz
      obtain ⟨b, hb⟩ := hsr (c * a) (by rwa [← mul_assoc])
      exact ⟨b * c, by
        calc s * c * a * (b * c) = s * (c * a) * b * c := by noncomm_ring
          _ = s * c := by rw [← hb]⟩) s' hs'0 hP
  obtain ⟨c, rfl⟩ := hC w hwC
  set v := s' * u with hv
  have hw0 : s * c ≠ 0 := fun h => hvu (by simpa using hwv 1 (by simp [h]))
  have hwmin : DartLean.FISocle.IsMinElem (s * c) := DartLean.FISocle.IsMinElem.mul hs c
  have hvmin : DartLean.FISocle.IsMinElem v := DartLean.FISocle.IsMinElem.mul hs' u
  rw [← annL_mul_right hs hw0, ← annL_mul_right hs' hvu]
  by_cases hA : ∃ y y' : R, y * (s * c) = y' * v ∧ y * (s * c) ≠ 0
  · obtain ⟨y, y', hyy, hy0⟩ := hA
    rw [← annL_mul_left hwmin hy0, ← annL_mul_left hvmin (hyy ▸ hy0), hyy]
  push Not at hA
  obtain ⟨d, hd⟩ := (P_95_iff R).1 h95 (s * c + v) v fun x hx => by
    have h1 : x * (s * c) = -x * v := by
      rw [neg_mul, eq_neg_iff_add_eq_zero, ← mul_add, hx]
    have h2 := hA x (-x) h1
    rw [h2, eq_comm, neg_mul, neg_eq_zero] at h1
    exact h1
  have hwd : s * c * d = v * (1 - d) := by
    rw [mul_sub, mul_one, eq_sub_iff_add_eq, ← add_mul, ← hd]
  have hwd0 : s * c * d ≠ 0 := by
    intro h0
    apply hvu
    rw [hd, add_mul, h0, zero_add]
    exact hwv d h0
  rw [← annL_mul_right hwmin hwd0, ← annL_mul_right hvmin (hwd ▸ hwd0), hwd]

/-- A ring whose radical contains a finite intersection of maximal left ideals is semilocal
(`MinInjKasch.P_24_of_finite_maximal` for an arbitrary finite index type). -/
theorem P_24_of_finite_maximal' {ι : Type*} [Finite ι] (T : ι → Ideal R)
    (hT : ∀ i, (T i).IsMaximal) (hle : ∀ x : R, (∀ i, x ∈ T i) → x ∈ Ring.jacobson R) :
    P_24 R := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  exact MinInjKasch.P_24_of_finite_maximal (fun i => T (e.symm i)) (fun i => hT _)
    fun x hx => hle x fun i => by simpa using hx (e i)

/-- A two-sided ideal in the socle: `sR` generates, as a left ideal, finitely many `scⱼ`. -/
theorem exists_finset_rightGen (h99 : P_99.left R) {s : R} (hs : s ∈ Ring.socle R) :
    ∃ C : Finset R, (∀ z ∈ C, ∃ c : R, z = s * c) ∧
      ∀ x : R, (∀ z ∈ C, z * x = 0) → ∀ y : R, s * y * x = 0 := by
  classical
  change (Ring.socle R).FG at h99
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr h99
  have : IsNoetherian R (Ring.socle R) := inferInstance
  let N : Submodule R R := Submodule.span R (Set.range (s * ·))
  have hN : N ≤ Ring.socle R := Submodule.span_le.2 fun _ ⟨c, hc⟩ =>
    hc ▸ Ideal.mul_mem_right c _ hs
  have hfg : N.FG := isNoetherian_submodule.1 inferInstance N hN
  obtain ⟨C, hCs, hCN⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  refine ⟨C, fun z hz => ?_, fun x hx y => ?_⟩
  · obtain ⟨c, hc⟩ := hCs hz
    exact ⟨c, hc.symm⟩
  · have hy : s * y ∈ Submodule.span R (C : Set R) := hCN ▸ Submodule.subset_span ⟨y, rfl⟩
    generalize s * y = w at hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hx z hz
    | zero => exact zero_mul x
    | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc, hb, mul_zero]

/-- **Left-handed core of T_100996**: a left Kasch, left P-injective ring with finitely generated left
socle is semilocal. -/
theorem P_24_of_P_81_left_of_P_95_left_of_P_99_left (h81 : P_81.left R) (h95 : P_95.left R)
    (h99 : P_99.left R) : P_24 R := by
  classical
  have hmi := MinInjKasch.minInjective_of_P_95 h95
  -- step 1: finitely many generators of minimal left ideals covering the socle
  have hcomp : IsCompactElement (Ring.socle R) :=
    (Submodule.fg_iff_compact _).1 (show (Ring.socle R).FG from h99)
  let A := {k : R // IsAtom (Ideal.span ({k} : Set R))}
  have hcov : Ring.socle R ≤ ⨆ k : A, Ideal.span ({k.val} : Set R) := by
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun p hp => ?_
    have hp0 : p ≠ ⊥ := hp.1
    obtain ⟨k, hkp, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    have hkle : Ideal.span ({k} : Set R) ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hkp
    have hkeq : Ideal.span ({k} : Set R) = p := (hp.le_iff.1 hkle).resolve_left
      (by simpa using hk0)
    have hka : IsAtom (Ideal.span ({k} : Set R)) := hkeq ▸ hp
    exact hkeq ▸ le_iSup (fun k : A => Ideal.span ({k.val} : Set R)) ⟨k, hka⟩
  obtain ⟨F, hF⟩ := hcomp.exists_finset_of_le_iSup _ hcov
  have hFmin : ∀ g : A, DartLean.FISocle.IsMinElem g.val := fun g => minL0_of_isAtom g.property
  have hF0 : ∀ g : A, g.val ≠ 0 := fun g h => g.property.1 (by simp [h])
  have hb' : ∀ k : R, IsAtom (Ideal.span ({k} : Set R)) →
      ∃ g ∈ F, ∀ x, annL k x ↔ annL g.val x := by
    intro k hk
    have hk0 : k ≠ 0 := fun h => hk.1 (by simp [h])
    have hkS : k ∈ Ring.socle R :=
      TauCeti.le_socle (isSimpleModule_iff_isAtom.2 hk) (Ideal.mem_span_singleton_self k)
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ k).1 (hF hkS)
    have hμ' : ∀ g : A, ∃ a : R, (μ g : R) = a * g.val := fun g => by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (μ g).property
      exact ⟨a, ha.symm⟩
    choose a ha using hμ'
    obtain ⟨g, hgF, u, huk, hlu⟩ := exists_mul_of_forall (fun g : A => a g * g.val) F
      (fun g _ => minL0_mul (hFmin g) _) k hk0 fun x hx => by
        rw [← hμ, Finset.mul_sum]
        exact Finset.sum_eq_zero fun g hg => by rw [ha, hx g hg]
    refine ⟨g, hgF, fun x => ?_⟩
    have hwg : a g * g.val ≠ 0 := fun h => huk (by simpa using hlu 1 (by simp [h]))
    rw [← annL_mul_left (minL0_of_isAtom hk) huk, ← annL_mul_left (hFmin g) hwg]
    -- `l(a g * g) = l(u * k)`
    have hll : ∀ z : R, z * (u * k) = 0 ↔ z * (a g * g.val) = 0 := by
      intro z
      refine ⟨fun hz => ?_, hlu z⟩
      by_contra hz'
      obtain ⟨b, hb⟩ := minL0_mul (hFmin g) (a g) z hz'
      apply huk
      have h1 : (1 - b * z) * (a g * g.val) = 0 := by
        rw [sub_mul, one_mul, mul_assoc, hb, sub_self]
      have h2 := hlu _ h1
      rw [sub_mul, one_mul, mul_assoc, hz, mul_zero, sub_zero] at h2
      exact h2
    exact ⟨fun h y => (hll _).1 (h y), fun h y => (hll _).2 (h y)⟩
  -- the index set and the two families
  let ι := {g : A // g ∈ F}
  let fL : ι → Set R := fun i => {x | annL i.val.val x}
  let G : ι → Set R := fun i => {x | ∀ y, i.val.val * y * x = 0}
  have hS : ∀ i : ι, i.val.val ∈ Ring.socle R := fun i =>
    TauCeti.le_socle (isSimpleModule_iff_isAtom.2 i.val.property) (Ideal.mem_span_singleton_self _)
  choose C hCs hCP using fun i : ι => exists_finset_rightGen h99 (hS i)
  have hsr : ∀ i : ι, ∀ a : R, i.val.val * a ≠ 0 → ∃ b : R, i.val.val = i.val.val * a * b :=
    fun i a ha => MinInjKasch.eq_mul_mul_of_isAtom hmi i.val.property ha
  -- a Kasch element for every maximal left ideal
  have hkasch : ∀ m : Ideal R, m.IsMaximal →
      ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ x : R, x * k = 0 ↔ x ∈ m :=
    fun m hm => MinInjKasch.exists_kasch_elem h81 hm
  -- (a) every `G i` is some `fL i'`
  have hσ : ∀ i : ι, ∃ i' : ι, G i = fL i' := by
    intro i
    let Gi : Ideal R :=
      { carrier := G i
        add_mem' := fun {x x'} hx hx' y => by
          change ∀ y, _ at hx hx'
          rw [mul_add, hx y, hx' y, add_zero]
        zero_mem' := fun y => mul_zero _
        smul_mem' := fun c x hx y => by
          change ∀ y, _ at hx
          change _ * _ * (c * x) = 0
          rw [← mul_assoc, mul_assoc _ y c, hx] }
    have hne : Gi ≠ ⊤ := fun h => hF0 i.val (by
      have : (1 : R) ∈ Gi := h ▸ Submodule.mem_top
      simpa using this 1)
    obtain ⟨m, hm, hGm⟩ := Ideal.exists_le_maximal Gi hne
    obtain ⟨k, hk, hkm⟩ := hkasch m hm
    obtain ⟨g, hgF, hkg⟩ := hb' k hk
    have hk0 : k ≠ 0 := fun h => hk.1 (by simp [h])
    have hle : ∀ x : R, (∀ y, i.val.val * y * x = 0) → annL k x := fun x hx y =>
      (hkm _).2 (hGm (show ∀ y', i.val.val * y' * (x * y) = 0 from fun y' => by
        rw [← mul_assoc, hx, zero_mul]))
    have hge := annR_eq_of_le (hsr i) hk0 (C i) (hCs i) (hCP i) hle
    refine ⟨⟨g, hgF⟩, Set.ext fun x => ?_⟩
    change (∀ y, _) ↔ annL g.val x
    rw [← hkg]
    exact ⟨hle x, hge x⟩
  -- (C') `G i = G i'` forces `fL i = fL i'`
  have hC' : ∀ i i' : ι, G i = G i' → fL i = fL i' := by
    intro i i' hii
    ext x
    exact annL_eq_of_annR h95 (hFmin i.val) (hFmin i'.val) (hF0 i'.val) (hsr i) (C i) (hCs i)
      (fun x hx => by
        have : x ∈ G i := hCP i x hx
        rw [hii] at this
        simpa using this 1) x
  -- pigeonhole
  have hsub : Finset.univ.image G ⊆ Finset.univ.image fL := by
    intro X hX
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨i', hi'⟩ := hσ i
    exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi'.symm⟩
  let Φ : Set R → Set R := fun X => if h : ∃ i, G i = X then fL h.choose else ∅
  have hΦ : ∀ i, Φ (G i) = fL i := fun i => by
    have h : ∃ i', G i' = G i := ⟨i, rfl⟩
    simp only [Φ]
    split_ifs
    exact hC' _ _ h.choose_spec
  have hcard : (Finset.univ.image fL).card ≤ (Finset.univ.image G).card := by
    have : Finset.univ.image fL = (Finset.univ.image G).image Φ := by
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ => (hΦ i).symm
    rw [this]
    exact Finset.card_image_le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hτ : ∀ i : ι, ∃ i' : ι, fL i = G i' := fun i => by
    have : fL i ∈ Finset.univ.image G := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 this
    exact ⟨i', hi'.symm⟩
  -- `⋂ G i ⊆ J`
  have hJ : ∀ x : R, (∀ i : ι, ∀ z ∈ C i, z * x = 0) → x ∈ Ring.jacobson R := by
    intro x hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m hm
    obtain ⟨k, hk, hkm⟩ := hkasch m hm
    obtain ⟨g, hgF, hkg⟩ := hb' k hk
    obtain ⟨i', hi'⟩ := hτ ⟨g, hgF⟩
    have hxG : x ∈ G i' := hCP i' x (hx i')
    rw [← hi'] at hxG
    exact (hkm x).1 (annL_mul_one ((hkg x).2 hxG))
  -- right annihilators of the nonzero `z`'s are maximal right ideals
  let Z : Finset R := (Finset.univ.biUnion C).filter (· ≠ 0)
  have hZ : ∀ z ∈ Z, IsAtom (Ideal.span ({op z} : Set Rᵐᵒᵖ)) := by
    intro z hz
    obtain ⟨hzC, hz0⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, -, hzi⟩ := Finset.mem_biUnion.1 hzC
    obtain ⟨c, rfl⟩ := hCs i z hzi
    exact MinInjKasch.isAtom_op hmi (isAtom_of_minL0 hz0 (DartLean.FISocle.IsMinElem.mul (hFmin i.val) c))
  have hop : P_24 Rᵐᵒᵖ := P_24_of_finite_maximal' (ι := Z)
    (fun z => leftAnnihilator ({op z.val} : Set Rᵐᵒᵖ))
    (fun z => MinInjKasch.isMaximal_leftAnnihilator_of_isAtom (hZ z.val z.property))
    fun x hx => by
      rw [← op_unop x, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
      refine hJ _ fun i z hz => ?_
      by_cases hz0 : z = 0
      · rw [hz0, zero_mul]
      have hzZ : z ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩, hz0⟩
      have := hx ⟨z, hzZ⟩
      simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq] at this
      exact op_injective (by simpa using this)
  exact (SymmetricRingProperty.symmetric_iff R P_24).2 hop

end KaschPInjSocle

variable {R : Type u} [Ring R]

/-- **T_100996, mirror** (side codes `2 ∧ 2 ∧ 2 ⟹ 0`): *left Kasch ∧ left P-injective ∧ finitely
generated left socle ⟹ semilocal*. -/
theorem T_100996_left : P_81.left R ∧ P_95.left R ∧ P_99.left R → P_24 R :=
  fun ⟨h81, h95, h99⟩ => KaschPInjSocle.P_24_of_P_81_left_of_P_95_left_of_P_99_left h81 h95 h99

/-- **T_100996** (`3:81 ∧ 3:95 ∧ 3:99 ⟹ 0:24`): *right Kasch ∧ right P-injective ∧ finitely
generated right socle ⟹ semilocal*. -/
@[dart_ring_theorem]
theorem T_100996 : P_81.right R ∧ P_95.right R ∧ P_99.right R → P_24 R :=
  fun ⟨h81, h95, h99⟩ => (SymmetricRingProperty.symmetric_iff R P_24).2
    (KaschPInjSocle.P_24_of_P_81_left_of_P_95_left_of_P_99_left (R := Rᵐᵒᵖ) h81 h95 h99)

end DartLean
