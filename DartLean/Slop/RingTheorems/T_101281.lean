module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.Injectivity.SimpleInjectiveRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_101281` — f.g. socle (L) ∧ simple-injective (R) ∧ nonsingular (R) ⟹ f.g. socle (R)

**Citation.**  No published source is known for the rule.  The mininjectivity step is W. K. Nicholson and M. F. Yousif,
*Mininjective rings*, J. Algebra **187** (1997), 548–578, Theorem 1.14 (here
`MinInjHelpers.op_mem_socle`).

**Proof** (left-handed core `FGSocleSimpleInjective.socle_fg`, for a ring `A` that is left
simple-injective and left nonsingular with finitely generated *right* socle `S'`; the rule is the
core at `A = Rᵐᵒᵖ`, and the core itself at `A = R` is `T_101281_mirror`).
1. *Idempotents* (`exists_idempotent`).  Let `A k` be a minimal left ideal.  Left nonsingularity
   makes `l(k)` non-essential, so `l(k) ∩ C = 0` for a left ideal `C ≠ 0`; for `0 ≠ c ∈ C`,
   `c k ≠ 0` generates `A k`, so `k = d c k`.  Then `e = d c ∈ C` has `e k = k`, and every
   `x e` with `x k = 0` and `e² - e` lie in `l(k) ∩ C = 0`: `e` is idempotent,
   `l(k) ⊆ l(e)`, and `A e` is a minimal left ideal (`isAtom_span_idempotent`).
2. *Separators* (`exists_separator`).  If `A k` is minimal and disjoint from a left ideal `K`,
   the map `x k + b ↦ x e` (`b ∈ K`) on `A k ⊕ K` is well defined with simple image `A e`, so
   simple-injectivity gives `c` with `k c = e` and `K c = 0`.
3. *Counting.*  If the left socle were not finitely generated it would contain an independent
   sequence of minimal left ideals `A k₀, A k₁, …`.  Step 2 with `K = ⨁_{j ≠ n} A k_j` gives
   `c_n` with `k_m c_n = δ_{mn} e_n`.  Mininjectivity puts `e_n` in the right socle `S'`, hence
   `y_n = c_n e_n ∈ S'`, and `k_m y_n = δ_{mn} e_n`.  So `y_n ∉ Σ_{i<n} y_i A` (left
   multiplication by `k_n` kills the sum but not `y_n`), and the right ideals `Σ_{i<n} y_i A`
   form a strictly increasing chain inside `S'`, which is Noetherian (finitely generated and
   semisimple): contradiction.

Nonsingularity is used only to replace each `k_n` by an idempotent `e_n` with
`l(k_n) ⊆ l(e_n)`. -/

open MulOpposite

namespace FGSocleSimpleInjective

variable {A : Type u} [Ring A]

/-- **Left nonsingular: a minimal left ideal `A k` dominates an idempotent.**  There is an
idempotent `e` with `e k = k` and `l(k) ⊆ l(e)`. -/
theorem exists_idempotent (hns : IsLeftNonsingular A) {k : A}
    (hk : IsAtom (Ideal.span ({k} : Set A))) :
    ∃ e : A, IsIdempotentElem e ∧ e * k = k ∧ ∀ x : A, x * k = 0 → x * e = 0 := by
  have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
  have hness : ¬ IsEssential (leftAnnihilator ({k} : Set A)) := fun h => hk0 (hns k h)
  simp only [IsEssential, not_forall, not_not] at hness
  obtain ⟨C, hC, hdisj⟩ := hness
  have hzero : ∀ y : A, y ∈ C → y * k = 0 → y = 0 := fun y hyC hyk => by
    have : y ∈ leftAnnihilator ({k} : Set A) ⊓ C :=
      ⟨mem_leftAnnihilator_singleton.mpr hyk, hyC⟩
    rw [hdisj] at this
    exact (Submodule.mem_bot A).mp this
  obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hck : c * k ≠ 0 := fun h => hc0 (hzero c hcC h)
  have hspan : Ideal.span ({c * k} : Set A) = Ideal.span {k} :=
    (hk.le_iff_eq (span_singleton_ne_bot hck)).mp
      (span_singleton_le_iff.mpr (Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self k)))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hspan.ge (Ideal.mem_span_singleton_self k))
  have heC : ∀ x : A, x * (d * c) ∈ C := fun x => by
    rw [← mul_assoc]; exact C.smul_mem (x * d) hcC
  have hek : d * c * k = k := by rw [mul_assoc, hd]
  refine ⟨d * c, ?_, hek, fun x hx => hzero _ (heC x) (by rw [mul_assoc, hek, hx])⟩
  have h2 : d * c * (d * c) - d * c = 0 :=
    hzero _ (C.sub_mem (heC _) (by simpa using heC 1))
      (by rw [sub_mul, mul_assoc, hek, hek, sub_self])
  exact sub_eq_zero.mp h2

/-- The idempotent of `exists_idempotent` generates a minimal left ideal. -/
theorem isAtom_span_idempotent {k e : A} (hk : IsAtom (Ideal.span ({k} : Set A)))
    (hek : e * k = k) (hann : ∀ x : A, x * k = 0 → x * e = 0) :
    IsAtom (Ideal.span ({e} : Set A)) := by
  have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
  have he0 : e ≠ 0 := fun h => hk0 (by rw [← hek, h, zero_mul])
  refine ⟨span_singleton_ne_bot he0, fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hyJ)
  have hzk : z * k ≠ 0 := fun h => hy0 (hann z h)
  have hspan : Ideal.span ({z * k} : Set A) = Ideal.span {k} :=
    (hk.le_iff_eq (span_singleton_ne_bot hzk)).mp
      (span_singleton_le_iff.mpr (Ideal.mul_mem_left _ z (Ideal.mem_span_singleton_self k)))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hspan.ge (Ideal.mem_span_singleton_self k))
  have h1 : (1 - w * z) * e = 0 := hann _ (by rw [sub_mul, one_mul, mul_assoc, hw, sub_self])
  have heq : e = w * (z * e) := by
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    rw [← mul_assoc]; exact h1
  have heJ : e ∈ J := heq ▸ J.smul_mem w hyJ
  exact hJ.ne (le_antisymm hJ.le (span_singleton_le_iff.mpr heJ))

/-- **Separators from simple-injectivity.**  If `A k` is a minimal left ideal disjoint from `K`
and `e` is as in `exists_idempotent`, then some `c` has `k c = e` and `K c = 0`. -/
theorem exists_separator (hsi : P_107.left A) {k e : A} (hk : IsAtom (Ideal.span ({k} : Set A)))
    (hek : e * k = k) (hann : ∀ x : A, x * k = 0 → x * e = 0) (K : Ideal A)
    (hdisj : Disjoint (Ideal.span ({k} : Set A)) K) :
    ∃ c : A, k * c = e ∧ ∀ b ∈ K, b * c = 0 := by
  let φ : A × K →ₗ[A] A := (LinearMap.toSpanSingleton A A k).coprod K.subtype
  let ψ : A × K →ₗ[A] A := (LinearMap.toSpanSingleton A A e).comp (LinearMap.fst A A K)
  have hφ : ∀ v, φ v = v.1 * k + v.2 := fun v => rfl
  have hψ : ∀ v, ψ v = v.1 * e := fun v => rfl
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro v hv
    rw [LinearMap.mem_ker, hφ] at hv
    rw [LinearMap.mem_ker, hψ]
    apply hann
    have h1 : v.1 * k ∈ Ideal.span ({k} : Set A) ⊓ K :=
      ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self k), by
        rw [eq_neg_of_add_eq_zero_left hv]; exact K.neg_mem v.2.property⟩
    rwa [hdisj.eq_bot, Submodule.mem_bot] at h1
  let f : LinearMap.range φ →ₗ[A] A :=
    ((LinearMap.ker φ).liftQ ψ hker).comp φ.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ v, f ⟨φ v, LinearMap.mem_range_self φ v⟩ = v.1 * e := by
    intro v
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply, hψ]
  have hrange : LinearMap.range f = Ideal.span {e} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
      rw [hf]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
    · refine span_singleton_le_iff.mpr ⟨⟨φ (1, 0), LinearMap.mem_range_self φ _⟩, ?_⟩
      rw [hf, one_mul]
  have hsimple : IsSimpleModule A (LinearMap.range f) := by
    rw [hrange]
    exact isSimpleModule_iff_isAtom.mpr (isAtom_span_idempotent hk hek hann)
  obtain ⟨c, hc⟩ := (P_107_left_iff A).mp hsi (LinearMap.range φ) f hsimple
  refine ⟨c, ?_, fun b hb => ?_⟩
  · have h := hc (φ (1, 0)) (LinearMap.mem_range_self φ _)
    rw [hf] at h
    simpa [hφ] using h.symm
  · have h := hc (φ (0, ⟨b, hb⟩)) (LinearMap.mem_range_self φ _)
    rw [hf] at h
    simpa [hφ] using h.symm

/-- **Core of T_101281** (left-handed): a left simple-injective, left nonsingular ring with
finitely generated right socle has finitely generated left socle. -/
theorem socle_fg (hsi : P_107.left A) (hns : IsLeftNonsingular A)
    (hfg : (Ring.socle Aᵐᵒᵖ).FG) : (Ring.socle A).FG := by
  obtain ⟨t, hind, hsup, hatoms⟩ := exists_sSupIndep_of_sSup_atoms (Ring.socle A) (by
    rw [socle_eq_sSup_atoms]
    congr 1
    ext p
    exact ⟨fun h => h.2, fun h => ⟨le_sSup h, h⟩⟩)
  have hcyc : ∀ p ∈ t, ∃ k : A, p = Ideal.span {k} := fun p hp => by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hatoms hp).1
    exact ⟨x, SimpleInjectiveRules.eq_span_of_isAtom (hatoms hp) hx hx0⟩
  by_cases hfin : t.Finite
  · rw [← hsup, sSup_eq_iSup']
    have := hfin.to_subtype
    refine Submodule.fg_iSup _ fun p => ?_
    obtain ⟨k, hk⟩ := hcyc p p.property
    rw [hk]
    exact Submodule.fg_span_singleton k
  exfalso
  let g := Set.Infinite.natEmbedding t hfin
  let p : ℕ → Ideal A := fun n => (g n : Ideal A)
  have hpind : iSupIndep p := (sSupIndep_iff t |>.mp hind).comp g.injective
  choose k hk using fun n => hcyc (p n) (g n).property
  have hkat : ∀ n, IsAtom (Ideal.span ({k n} : Set A)) := fun n => hk n ▸ hatoms (g n).property
  choose e he1 hek hann using fun n => exists_idempotent hns (hkat n)
  choose c hc1 hc2 using fun n =>
    exists_separator hsi (hkat n) (hek n) (hann n) (⨆ (j) (_ : j ≠ n), p j)
      (by rw [← hk n]; exact hpind n)
  have hkc : ∀ m n, m ≠ n → k m * c n = 0 := fun m n hmn => hc2 n _ (by
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hmn ?_)
    rw [hk m]
    exact Ideal.mem_span_singleton_self _)
  have hmi := MinInjKasch.minInjective_of_P_107 hsi
  have hy : ∀ n, op (c n * e n) ∈ Ring.socle Aᵐᵒᵖ := fun n => by
    have heS : e n ∈ Ring.socle A :=
      TauCeti.le_socle (isSimpleModule_iff_isAtom.2
        (isAtom_span_idempotent (hkat n) (hek n) (hann n))) (Ideal.mem_span_singleton_self _)
    rw [op_mul]
    exact Ideal.mul_mem_right _ _ (MinInjHelpers.op_mem_socle hmi heS)
  let V : ℕ → Ideal Aᵐᵒᵖ := fun n =>
    Submodule.span Aᵐᵒᵖ ((fun i => op (c i * e i)) '' Set.Iio n)
  let U : ℕ →o Submodule Aᵐᵒᵖ (Ring.socle Aᵐᵒᵖ) :=
    ⟨fun n => Submodule.comap (Ring.socle Aᵐᵒᵖ).subtype (V n), fun a b hab =>
      Submodule.comap_mono (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hab)))⟩
  have : Module.Finite Aᵐᵒᵖ (Ring.socle Aᵐᵒᵖ) := Module.Finite.iff_fg.mpr hfg
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance U
  have hmem : (⟨op (c N * e N), hy N⟩ : Ring.socle Aᵐᵒᵖ) ∈ U (N + 1) :=
    Submodule.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩
  rw [← hN (N + 1) (Nat.le_succ N)] at hmem
  have hle : V N ≤ LinearMap.ker (LinearMap.mulRight Aᵐᵒᵖ (op (k N))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hiN : N ≠ i := (Nat.ne_of_lt (Set.mem_Iio.mp hi)).symm
    simp [LinearMap.mem_ker, ← op_mul, ← mul_assoc, hkc N i hiN]
  have h0 : op (c N * e N) * op (k N) = 0 := LinearMap.mem_ker.mp (hle hmem)
  rw [ ← op_mul, ← mul_assoc, hc1 N, (he1 N).eq] at h0
  have he0 : e N ≠ 0 := fun h => (hkat N).1 (by
    rw [← hek N, h, zero_mul]; simp)
  exact he0 (op_injective (h0.trans op_zero.symm))

end FGSocleSimpleInjective

variable {R : Type u} [Ring R]

/-- **T_101281**: finitely generated left socle ∧ right simple-injective ∧ right nonsingular ⟹
finitely generated right socle. -/
@[dart_ring_theorem]
theorem T_101281 : P_99.left R ∧ P_107.right R ∧ P_73.right R → P_99.right R :=
  fun ⟨h99, h107, h73⟩ => FGSocleSimpleInjective.socle_fg (A := Rᵐᵒᵖ) h107 h73
    (P_99.well_defined (RingEquiv.opOp R) h99)

/-- **T_101281, mirror**: finitely generated right socle ∧ left simple-injective ∧ left
nonsingular ⟹ finitely generated left socle. -/
theorem T_101281_mirror : P_99.right R ∧ P_107.left R ∧ P_73.left R → P_99.left R :=
  fun ⟨h99, h107, h73⟩ => FGSocleSimpleInjective.socle_fg h107 h73 h99

end DartLean
