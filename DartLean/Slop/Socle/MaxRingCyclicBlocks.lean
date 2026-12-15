module

public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import DartLean.Slop.Injectivity.SelfInjectiveOrthogonal
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Independent cyclic copies from matrix blocks

If every nonzero left module has a maximal submodule, independent copies of a
nonzero cyclic module bound the size of their index set: its power set embeds in
the ring. Extend maps on the copies to an injective module and use a simple
quotient of the sum of all cyclic images to distinguish the extensions.

Orthogonal block interpolation constructs the endomorphisms of a cyclic
quotient. Exact extraction on every finite set of labels shows their images are
independent. A `BlockFrame` encodes the partitions and matrix units needed to
turn rows over a division ring into these block endomorphisms.
-/

@[expose] public section

namespace DartLean.MaxRingIND

universe u v

/-- If a nonzero cyclic module contains independent copies of itself, then over a left Max ring
the power set of the index type embeds in the ring. -/
theorem exists_injective_set_of_cyclic_copies {R P : Type u} [Ring R]
    [AddCommGroup P] [Module R P] {ι : Type v} [DecidableEq ι] (h : P_148.left R)
    (p : P) (hp : p ≠ 0) (hgen : Function.Surjective fun r : R => r • p)
    (f : ι → P →ₗ[R] P) (hf : Function.Injective (DFinsupp.lsum ℕ f)) :
    ∃ F : Set ι → R, Function.Injective F := by
  classical
  obtain ⟨W, _, _, j, hj, hW⟩ := exists_injective_embedding (R := R) P
  let Q : Submodule R W := ⨆ g : P →ₗ[R] W, g.range
  have hmem (g : P →ₗ[R] W) (x : P) : g x ∈ Q :=
    Submodule.mem_iSup_of_mem g ⟨x, rfl⟩
  let intoQ (g : P →ₗ[R] W) : P →ₗ[R] Q := g.codRestrict Q (hmem g)
  have hnt : Nontrivial Q := ⟨⟨intoQ j p, 0, fun he => hp (hj (by
    simpa [intoQ] using congrArg Subtype.val he))⟩⟩
  obtain ⟨N, hN⟩ := h Q hnt
  let π := N.mkQ
  have hsurvive : ∃ a : P →ₗ[R] W, π (intoQ a p) ≠ 0 := by
    by_contra! hz
    apply hN.ne_top
    apply top_unique
    have hle : Q ≤ N.map Q.subtype := iSup_le fun g w hw => by
      obtain ⟨x, rfl⟩ := hw
      obtain ⟨r, rfl⟩ := hgen x
      refine ⟨intoQ g (r • p), ?_, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change π (intoQ g (r • p)) = 0
      rw [map_smul, map_smul, hz, smul_zero]
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.property
    exact (Subtype.ext he : y = x) ▸ hy
  obtain ⟨a, ha⟩ := hsurvive
  let L : (Π₀ _ : ι, P) →ₗ[R] P := DFinsupp.lsum ℕ f
  let E := LinearEquiv.ofInjective L hf
  let g (A : Set ι) : L.range →ₗ[R] W :=
    (DFinsupp.lsum ℕ fun i => if i ∈ A then a else 0).comp E.symm.toLinearMap
  have hext (A : Set ι) : ∃ G : P →ₗ[R] W, ∀ x : L.range, G x = g A x := by
    obtain ⟨G, hG⟩ := hW.out L.range.subtype Subtype.val_injective (g A)
    exact ⟨G, hG⟩
  choose G hG using hext
  have hbit (A : Set ι) (i : ι) :
      π (intoQ (G A) (f i p)) = if i ∈ A then π (intoQ a p) else 0 := by
    have hsingle : (E (DFinsupp.single i p) : P) = f i p := by simp [E, L]
    have hv := hG A (E (DFinsupp.single i p))
    change G A (E (DFinsupp.single i p) : P) = g A (E (DFinsupp.single i p)) at hv
    rw [hsingle] at hv
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, DFinsupp.lsum_single] at hv
    split_ifs at hv ⊢
    · exact congrArg π (Subtype.ext hv)
    · rw [show intoQ (G A) (f i p) = 0 from Subtype.ext hv, map_zero]
  let F (A : Set ι) := π (intoQ (G A) p)
  have hF : Function.Injective F := by
    intro A B he
    have hpoint (x : P) : π (intoQ (G A) x) = π (intoQ (G B) x) := by
      obtain ⟨r, rfl⟩ := hgen x
      simp only [map_smul]
      exact congrArg (r • ·) he
    ext i
    have hb := hpoint (f i p)
    rw [hbit, hbit] at hb
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all
  have : IsSimpleModule R (Q ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  let s : Q ⧸ N := π (intoQ a p)
  have htop : Submodule.span R {s} = ⊤ :=
    (eq_bot_or_eq_top (Submodule.span R {s})).resolve_left (by simpa using ha)
  have hsurj : Function.Surjective fun r : R => r • s := fun z => by
    have hz : z ∈ Submodule.span R {s} := htop ▸ Submodule.mem_top
    exact Submodule.mem_span_singleton.mp hz
  exact ⟨Function.surjInv hsurj ∘ F, (Function.injective_surjInv hsurj).comp hF⟩

end DartLean.MaxRingIND

namespace DartLean.MaxRingIND

universe u v

variable {R : Type u} [Ring R]
noncomputable local instance {ι : Type v} {T : Ideal R} :
    AddCommGroup (Π₀ _ : ι, R ⧸ T) := DFinsupp.addCommGroup

/-- Row interpolation also fixes a column when its product with each prescribed row is known. -/
theorem exists_mul_blocks (hinj : Module.Injective R R) {p q : ℕ → R}
    (hp : OrthogonalIdempotents p)
    (hrow : ∀ z : R, (∀ n, p n * z = 0) → z = 0)
    (B : ℕ → R) (hB : ∀ n, p n * B n = B n) (j : ℕ → ℕ)
    (hdiag : ∀ n, B (j n) * q n = B (j n))
    (hoff : ∀ k n, k ≠ j n → B k * q n = 0) :
    ∃ z : R, (∀ n, p n * z = B n) ∧ (∀ n, z * q n = B (j n)) := by
  obtain ⟨z, hz⟩ := SelfInjOrth.exists_interpolate hinj hp B
  simp only [hB] at hz
  refine ⟨z, hz, fun n => sub_eq_zero.mp (hrow _ fun k => ?_)⟩
  rw [mul_sub, ← mul_assoc, hz]
  by_cases hk : k = j n
  · subst k
    rw [hdiag, hB, sub_self]
  · have hzero : p k * B (j n) = 0 := by
      conv_lhs => rw [← hB (j n), ← mul_assoc, hp.ortho hk, zero_mul]
    rw [hoff k n hk, hzero, sub_self]

/-- Right multiplication descends through a left ideal if it preserves that ideal. -/
noncomputable def quotientMulRight (T : Ideal R) (z : R) (hz : ∀ r ∈ T, r * z ∈ T) :
    (R ⧸ T) →ₗ[R] (R ⧸ T) :=
  T.liftQ (T.mkQ.comp (LinearMap.mulRight R z))
    (fun r hr => (Submodule.Quotient.mk_eq_zero T).mpr (hz r hr))

@[simp]
theorem quotientMulRight_mkQ (T : Ideal R) (z : R) (hz : ∀ r ∈ T, r * z ∈ T) (r : R) :
    quotientMulRight T z hz (T.mkQ r) = T.mkQ (r * z) := rfl

/-- It suffices to check preservation of the finite-support ideal on its generators. -/
theorem orthSpan_mul_mem {e : ℕ → R} {z : R}
    (hz : ∀ n, e n * z ∈ SelfInjOrth.orthSpan e) :
    ∀ r ∈ SelfInjOrth.orthSpan e, r * z ∈ SelfInjOrth.orthSpan e := by
  intro r hr
  induction hr using Submodule.span_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hz n
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

open Cardinal in
/-- If every finite family of multipliers has exact extractors modulo a proper left ideal, the
cyclic quotient contains sufficiently many independent copies to rule out left Max. -/
theorem not_P_148_left_of_exact_extraction_of_lt_power {ι : Type v} [DecidableEq ι]
    (hcard : Cardinal.lift.{v} #R < 2 ^ Cardinal.lift.{u} #ι) (T : Ideal R) (hT : (1 : R) ∉ T)
    (V : ι → R) (hV : ∀ x r, r ∈ T → r * V x ∈ T)
    (hY : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ y : R,
      (∀ r ∈ T, r * y ∈ T) ∧ ∀ x ∈ s, V x * y - (if x = l then 1 else 0) ∈ T) :
    ¬ P_148.left R := by
  classical
  intro h
  let f (x : ι) := quotientMulRight T (V x) (hV x)
  have hext (s : Finset ι) (l : ι) (hl : l ∈ s) :
      ∃ g : (R ⧸ T) →ₗ[R] (R ⧸ T), ∀ x ∈ s, ∀ b : R ⧸ T,
        g (f x b) = if x = l then b else 0 := by
    obtain ⟨y, hy, hxy⟩ := hY s l hl
    refine ⟨quotientMulRight T y hy, fun x hx b => ?_⟩
    obtain ⟨r, rfl⟩ := T.mkQ_surjective b
    change T.mkQ (r * V x * y) = _
    have hm := T.mul_mem_left r (hxy x hx)
    rw [mul_sub, ← mul_assoc] at hm
    have hz := (Submodule.Quotient.mk_eq_zero T).mpr hm
    change T.mkQ (r * V x * y - r * (if x = l then 1 else 0)) = 0 at hz
    rw [map_sub, sub_eq_zero] at hz
    simpa only [mul_ite, mul_one, mul_zero, apply_ite T.mkQ, map_zero] using hz
  have hf : Function.Injective (DFinsupp.lsum ℕ f) := by
    refine (LinearMap.ker_eq_bot (f := DFinsupp.lsum ℕ f)).mp ?_
    rw [Submodule.eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker] at hm
    ext l
    by_cases hl : l ∈ m.support
    · obtain ⟨g, hg⟩ := hext m.support l hl
      have hh := congrArg g hm
      rw [map_zero, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, map_sum] at hh
      change ∑ x ∈ m.support, g (f x (m x)) = 0 at hh
      rw [Finset.sum_eq_single l (fun x hx hne => by rw [hg x hx, ite_eq_right hne])
        (fun hn => (hn hl).elim), hg l hl, ite_eq_left rfl] at hh
      exact hh
    · exact DFinsupp.notMem_support_iff.mp hl
  obtain ⟨F, hF⟩ := exists_injective_set_of_cyclic_copies h (T.mkQ 1)
    (fun h0 => hT ((Submodule.Quotient.mk_eq_zero T).mp h0)) (fun b => by
      obtain ⟨r, rfl⟩ := T.mkQ_surjective b
      exact ⟨r, by change r • T.mkQ 1 = T.mkQ r; rw [← map_smul, smul_eq_mul, mul_one]⟩) f hf
  have h₂ := Cardinal.lift_mk_le_lift_mk_of_injective hF
  rw [Cardinal.mk_set] at h₂
  rw [Cardinal.lift_power, Cardinal.lift_ofNat] at h₂
  exact hcard.not_ge h₂

open Cardinal in
/-- It suffices to have at least as many labels as elements of the ring. -/
theorem not_P_148_left_of_exact_extraction {ι : Type v} [DecidableEq ι]
    (hcard : Cardinal.lift.{v} #R ≤ Cardinal.lift.{u} #ι) (T : Ideal R) (hT : (1 : R) ∉ T)
    (V : ι → R) (hV : ∀ x r, r ∈ T → r * V x ∈ T)
    (hY : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ y : R,
      (∀ r ∈ T, r * y ∈ T) ∧ ∀ x ∈ s, V x * y - (if x = l then 1 else 0) ∈ T) :
    ¬ P_148.left R :=
  not_P_148_left_of_exact_extraction_of_lt_power (hcard.trans_lt (Cardinal.cantor _)) T hT V hV hY

end DartLean.MaxRingIND

namespace DartLean.MaxRingIND

universe u v

variable {R : Type u} [Ring R] {D : Type*} [DivisionRing D]

/-- Two countable partitions with matrix units connecting their blocks. The zero block of the
second partition is reserved for its finite initial segment. -/
structure BlockFrame (R : Type u) [Ring R] (D : Type*) [DivisionRing D] where
  e : ℕ → R
  H : ℕ → R
  w : ℕ → ℕ
  p : ℕ → R
  σ : D →+* R
  a : (n : ℕ) → Fin (w n) → R
  d : (n : ℕ) → Fin (w n) → R
  eOrth : OrthogonalIdempotents e
  HOrth : OrthogonalIdempotents H
  eNonzero : ∀ n, e n ≠ 0
  eUnique : ∀ z : R, (∀ n, e n * z = 0) → z = 0
  HUnique : ∀ z : R, (∀ n, H n * z = 0) → z = 0
  eCovered : ∀ n, ∃ j, e n * H j = e n
  Hmem : ∀ n, H n ∈ SelfInjOrth.orthSpan e
  tailMem : ∀ n, 1 - p n ∈ SelfInjOrth.orthSpan e
  H₀tail : ∀ n, H 0 * p n = 0
  Htail : ∀ n N, H (n + 1) * p N = if N ≤ n then H (n + 1) else 0
  aLeft : ∀ n i, e n * a n i = a n i
  aRight : ∀ n i, a n i * H (n + 1) = a n i
  dLeft : ∀ n i, H (n + 1) * d n i = d n i
  dRight : ∀ n i, d n i * e n = d n i
  da : ∀ n i j, d n i * a n j = if i = j then H (n + 1) else 0
  aComm : ∀ n i c, Commute (σ c) (a n i)
  dComm : ∀ n i c, Commute (σ c) (d n i)
  HComm : ∀ n c, Commute (σ c) (H n)

private noncomputable def BlockFrame.row (B : BlockFrame R D) (n : ℕ)
    (c : Fin (B.w n) → D) : R := ∑ i, B.σ (c i) * B.d n i

private noncomputable def BlockFrame.col (B : BlockFrame R D) (n : ℕ)
    (coeff : Fin (B.w n) → D) : R := ∑ i, B.a n i * B.σ (coeff i)

private theorem BlockFrame.row_mul_col (B : BlockFrame R D) (n : ℕ)
    (c coeff : Fin (B.w n) → D) :
    B.row n c * B.col n coeff = B.σ (∑ i, c i * coeff i) * B.H (n + 1) := by
  classical
  rw [row, col, Finset.sum_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, mul_assoc (B.σ (c i)), B.da, ite_eq_left rfl,
      mul_assoc, ← (B.HComm (n + 1) (coeff i)).eq, ← mul_assoc, ← map_mul]
  · intro j _ hji
    rw [← mul_assoc, mul_assoc (B.σ (c i)), B.da, ite_eq_right (Ne.symm hji), mul_zero, zero_mul]
  · simp

/-- Eventual extraction of every finite collection of coefficient rows rules out left Max. -/
theorem BlockFrame.not_P_148_left_of_lt_power (B : BlockFrame R D) (hinj : Module.Injective R R)
    {ι : Type v} [DecidableEq ι] (hcard : Cardinal.lift.{v} (Cardinal.mk R) <
      2 ^ Cardinal.lift.{u} (Cardinal.mk ι)) (c : ι → (n : ℕ) → Fin (B.w n) → D)
    (hc : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (B.w n) → D,
        ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0) :
    ¬ P_148.left R := by
  classical
  let T := SelfInjOrth.orthSpan B.e
  have hT : (1 : R) ∉ T := by
    intro h
    have hh := SelfInjOrth.finite_support_mul B.eOrth h
    exact Set.infinite_univ (by simpa [B.eNonzero] using hh)
  let rows (x : ι) : ℕ → R := fun j => j.casesOn 0 (fun n => B.row n (c x n))
  have rowsLeft (x : ι) (j : ℕ) : B.H j * rows x j = rows x j := by
    cases j with
    | zero => simp [rows]
    | succ n =>
      change B.H (n + 1) * B.row n (c x n) = B.row n (c x n)
      simp only [row, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← (B.HComm (n + 1) (c x n i)).eq, mul_assoc, B.dLeft]
  have rowsRight (x : ι) (n : ℕ) : rows x (n + 1) * B.e n = rows x (n + 1) := by
    simp [rows, row, Finset.sum_mul, mul_assoc, B.dRight]
  have hV (x : ι) : ∃ v : R, (∀ j, B.H j * v = rows x j) ∧
      ∀ n, v * B.e n = rows x (n + 1) := by
    refine exists_mul_blocks hinj B.HOrth B.HUnique (rows x) (rowsLeft x)
      (fun n => n + 1) (rowsRight x) (fun j n hj => ?_)
    cases j with
    | zero => simp [rows]
    | succ k =>
      have hkn : k ≠ n := fun h => hj (congrArg Nat.succ h)
      conv_lhs => rw [← rowsRight x k, mul_assoc, B.eOrth.ortho hkn, mul_zero]
  choose V hVr hVc using hV
  refine not_P_148_left_of_exact_extraction_of_lt_power hcard T hT V
    (fun x => orthSpan_mul_mem fun j => ?_) (fun s l hl => ?_)
  · obtain ⟨j', hj'⟩ := B.eCovered j
    rw [show B.e j * V x = B.e j * rows x j' by rw [← hVr, ← mul_assoc, hj']]
    cases j' with
    | zero => simp [rows]
    | succ k =>
      change B.e j * rows x (k + 1) ∈ T
      rw [← hVc x k, ← mul_assoc]
      exact Ideal.mul_mem_left T _ (SelfInjOrth.self_mem_orthSpan k)
  · obtain ⟨N, hN⟩ := hc s l hl
    let coeff (n : ℕ) : Fin (B.w n) → D :=
      if hn : N ≤ n then (hN n hn).choose else 0
    let cols (n : ℕ) := B.col n (coeff n)
    have hcols (n : ℕ) : B.e n * cols n = cols n := by
      simp only [cols, col, Finset.mul_sum, ← mul_assoc, B.aLeft]
    obtain ⟨y, hy⟩ := SelfInjOrth.exists_interpolate hinj B.eOrth cols
    simp only [hcols] at hy
    refine ⟨y, orthSpan_mul_mem (fun n => ?_), fun x hx => ?_⟩
    · have hh : cols n * B.H (n + 1) = cols n := by
        simp only [cols, col, Finset.sum_mul, mul_assoc]
        apply Finset.sum_congr rfl
        intro i _
        rw [(B.HComm (n + 1) (coeff n i)).eq, ← mul_assoc, B.aRight]
      rw [hy, ← hh]
      exact Ideal.mul_mem_left T _ (B.Hmem _)
    · have hprod : V x * y = if x = l then B.p N else 0 := by
        apply sub_eq_zero.mp
        apply B.HUnique
        intro j
        rw [mul_sub, ← mul_assoc, hVr]
        cases j with
        | zero => simp [rows, mul_ite, B.H₀tail]
        | succ n =>
          rw [← rowsRight x n, mul_assoc, hy]
          change B.row n (c x n) * B.col n (coeff n) - _ = 0
          rw [B.row_mul_col]
          by_cases hn : N ≤ n
          · have hcoeff := (hN n hn).choose_spec x hx
            rw [show (∑ i, c x n i * coeff n i) = _ from by simpa [coeff, hn] using hcoeff]
            simp [mul_ite, B.Htail, hn, apply_ite B.σ]
          · simp [coeff, hn, B.Htail, mul_ite]
      rw [hprod]
      by_cases hxl : x = l
      · simpa [hxl, neg_sub] using T.neg_mem (B.tailMem N)
      · simp [hxl]

/-- Eventual extraction with at least as many labels as elements rules out left Max. -/
theorem BlockFrame.not_P_148_left (B : BlockFrame R D) (hinj : Module.Injective R R)
    {ι : Type v} [DecidableEq ι] (hcard : Cardinal.lift.{v} (Cardinal.mk R) ≤
      Cardinal.lift.{u} (Cardinal.mk ι)) (c : ι → (n : ℕ) → Fin (B.w n) → D)
    (hc : ∀ (s : Finset ι) (l : ι), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (B.w n) → D,
        ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0) :
    ¬ P_148.left R :=
  B.not_P_148_left_of_lt_power hinj (hcard.trans_lt (Cardinal.cantor _)) c hc

end DartLean.MaxRingIND
