module

public import DartLean.Slop.Rings.R_127.Interface
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127`: `S` inside `K⟦x⟧⟦y⟧`; `x` is prime in `S`

* `T = K[y] + xT` (`R_127.N.exists_eq_aeval_add_mul`), using Nagata's relation
  `z_{i+1} = x·(z_{i+2} + 2a_{i+2}(y + ∑_{j≤i+1} aⱼxʲ) + a_{i+2}²x^{i+2})` (`R_127.N.zs_succ_eq`);
* `xA` is a prime of `K⟦x⟧⟦y⟧` (kernel of `K⟦x⟧⟦y⟧ → K⟦y⟧`);
* `S ↪ K⟦x⟧⟦y⟧` (`toA_injective`), `xK⟦x⟧⟦y⟧ ∩ S = xS`, so `xS` is prime (`xS_prime`);
* every nonzero `s ∈ S` is `xᵐ p` with `x ∤ p` (`exists_eq_pow_mul_not_dvd`);
* `𝔪_S = (x, y)`, and the primes of `S` containing `x` are `xS` and `𝔪_S`, hence f.g.
  (`fg_of_isPrime_of_xS_mem`). -/

namespace R_127.N

open Polynomial

section Generic

variable {k : Type u} [Field k]

theorem xA_mem (w : PowerSeries k) : R_127.Core.xA k ∈ R_127.Core.sub w :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem yA_mem (w : PowerSeries k) : R_127.Core.yA k ∈ R_127.Core.sub w :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem zs_mem (w : PowerSeries k) (i : ℕ) : R_127.Core.zs w i ∈ R_127.Core.sub w :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

theorem trunc_mem (w : PowerSeries k) (n : ℕ) : R_127.Core.trunc w n ∈ R_127.Core.sub w := by
  rw [R_127.Core.trunc_eq_sum]
  exact Subalgebra.sum_mem _ fun j _ =>
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ (xA_mem w) _)

theorem aeval_yA_mem (w : PowerSeries k) (p : k[X]) : aeval (R_127.Core.yA k) p ∈ R_127.Core.sub w := by
  have := (aeval (⟨R_127.Core.yA k, yA_mem w⟩ : R_127.Core.sub w) p).property
  rwa [Polynomial.aeval_subalgebra_coe] at this

theorem two_mem (w : PowerSeries k) : (2 : R_127.Core.A k) ∈ R_127.Core.sub w := by
  exact_mod_cast Subalgebra.natCast_mem (R_127.Core.sub w) 2

theorem trunc_succ (w : PowerSeries k) (n : ℕ) :
    R_127.Core.trunc w (n + 1) = R_127.Core.trunc w n
      + algebraMap k (R_127.Core.A k) (PowerSeries.coeff n w) * R_127.Core.xA k ^ n := by
  rw [R_127.Core.trunc_eq_sum, R_127.Core.trunc_eq_sum, Finset.sum_range_succ]

theorem trunc_eq_eval₂ (w : PowerSeries k) (n : ℕ) :
    R_127.Core.trunc w n = (PowerSeries.trunc n w).eval₂ (algebraMap k (R_127.Core.A k)) (R_127.Core.xA k) := by
  rw [R_127.Core.trunc_eq_sum, PowerSeries.eval₂_trunc_eq_sum_range]

/-- **Nagata's relation** `z_{i+1} = x·(z_{i+2} + 2a(y + ∑_{j≤i+1} aⱼxʲ) + a²x^{i+2})`,
`a = a_{i+2}` (indexing: `zs w i = z_{i+1}`). -/
theorem zs_succ_eq (w : PowerSeries k) (i : ℕ) :
    R_127.Core.zs w (i + 1) = R_127.Core.xA k * (R_127.Core.zs w (i + 2)
      + 2 * algebraMap k (R_127.Core.A k) (PowerSeries.coeff (i + 2) w)
          * (R_127.Core.yA k + R_127.Core.trunc w (i + 2))
      + algebraMap k (R_127.Core.A k) (PowerSeries.coeff (i + 2) w) ^ 2 * R_127.Core.xA k ^ (i + 2)) := by
  have h1 := R_127.Core.xA_pow_mul_zs w i
  have h2 := R_127.Core.xA_pow_mul_zs w (i + 1)
  rw [trunc_succ w (i + 2)] at h2
  apply mul_left_cancel₀ (pow_ne_zero (i + 1) (R_127.Core.xA_ne_zero (k := k)))
  linear_combination h1 - h2

/-- **`T = K[y] + xT`.** -/
theorem exists_eq_aeval_add_mul (w : PowerSeries k) :
    ∀ a ∈ R_127.Core.sub w, ∃ p : k[X], ∃ b ∈ R_127.Core.sub w,
      a = aeval (R_127.Core.yA k) p + R_127.Core.xA k * b := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, 1, Subalgebra.one_mem _, by simp⟩
    · exact ⟨X, 0, Subalgebra.zero_mem _, by simp⟩
    · cases i with
      | zero =>
        have h := R_127.Core.xA_pow_mul_zs w 0
        have ht : R_127.Core.trunc w 2 = algebraMap k (R_127.Core.A k) (PowerSeries.coeff 0 w)
            + algebraMap k (R_127.Core.A k) (PowerSeries.coeff 1 w) * R_127.Core.xA k := by
          rw [R_127.Core.trunc_eq_sum]; simp [Finset.sum_range_succ]
        set c0 := algebraMap k (R_127.Core.A k) (PowerSeries.coeff 0 w)
        set c1 := algebraMap k (R_127.Core.A k) (PowerSeries.coeff 1 w)
        refine ⟨(X + C (PowerSeries.coeff 0 w)) ^ 2,
          R_127.Core.zs w 1 + 2 * c1 * (R_127.Core.yA k + c0) + c1 ^ 2 * R_127.Core.xA k, ?_, ?_⟩
        · exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (zs_mem w 1)
            (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (two_mem w) (Subalgebra.algebraMap_mem _ _))
              (Subalgebra.add_mem _ (yA_mem w) (Subalgebra.algebraMap_mem _ _))))
            (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _) (xA_mem w))
        · rw [ht] at h
          simp only [map_pow, map_add, aeval_X, aeval_C]
          rw [show R_127.Core.zs w 0 = R_127.Core.zA w from rfl]
          linear_combination (-1 : R_127.Core.A k) * h
      | succ i =>
        refine ⟨0, _, ?_, by rw [map_zero, zero_add]; exact zs_succ_eq w i⟩
        exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (zs_mem w (i + 2))
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (two_mem w) (Subalgebra.algebraMap_mem _ _))
            (Subalgebra.add_mem _ (yA_mem w) (trunc_mem w _))))
          (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _)
            (Subalgebra.pow_mem _ (xA_mem w) _))
  | algebraMap c => exact ⟨C c, 0, Subalgebra.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨p, a', ha', rfl⟩ := iha
    obtain ⟨q, b', hb', rfl⟩ := ihb
    exact ⟨p + q, a' + b', Subalgebra.add_mem _ ha' hb', by rw [map_add]; ring⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨p, a', ha', rfl⟩ := iha
    obtain ⟨q, b', hb', rfl⟩ := ihb
    refine ⟨p * q, a' * aeval (R_127.Core.yA k) q + aeval (R_127.Core.yA k) p * b' + R_127.Core.xA k * a' * b',
      ?_, by rw [map_mul]; ring⟩
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ ?_ ?_) ?_
    · exact Subalgebra.mul_mem _ ha' (aeval_yA_mem w q)
    · exact Subalgebra.mul_mem _ (aeval_yA_mem w p) hb'
    · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (xA_mem w) ha') hb'

/-- The reduction `K⟦x⟧⟦y⟧ → K⟦y⟧` modulo `x`. -/
noncomputable abbrev modX (k : Type u) [Field k] : R_127.Core.A k →+* PowerSeries k :=
  PowerSeries.map (PowerSeries.constantCoeff (R := k))

theorem modX_xA : modX k (R_127.Core.xA k) = 0 := by simp [R_127.Core.xA]

theorem modX_comp_aeval_yA :
    (modX k).comp (aeval (R_127.Core.yA k) : k[X] →ₐ[k] R_127.Core.A k).toRingHom
      = (Polynomial.coeToPowerSeries.ringHom : k[X] →+* PowerSeries k) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [R_127.Core.algebraMap_A]
  · simp [R_127.Core.yA]

/-- **`xA ∣ a ↔ a ≡ 0 mod x`.** -/
theorem xA_dvd_iff (a : R_127.Core.A k) : R_127.Core.xA k ∣ a ↔ modX k a = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [map_mul, modX_xA, zero_mul]
  · intro h
    have hc : ∀ n, PowerSeries.X ∣ PowerSeries.coeff n a := fun n => by
      rw [PowerSeries.X_dvd_iff]
      have := congrArg (PowerSeries.coeff n) h
      simpa using this
    refine ⟨PowerSeries.mk fun n => Classical.choose (hc n), ?_⟩
    ext1 n
    rw [R_127.Core.xA, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact Classical.choose_spec (hc n)

theorem xA_prime : Prime (R_127.Core.xA k) := by
  refine ⟨R_127.Core.xA_ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have := (hu.map (modX k))
    rw [modX_xA] at this
    exact not_isUnit_zero this
  · rw [xA_dvd_iff, map_mul] at hab
    rw [xA_dvd_iff, xA_dvd_iff]
    exact mul_eq_zero.mp hab

theorem exists_not_xA_pow_dvd {a : R_127.Core.A k} (ha : a ≠ 0) : ∃ N, ¬ R_127.Core.xA k ^ N ∣ a := by
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (PowerSeries.ext fun n => by simpa using h n)
  obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m (PowerSeries.coeff n a) ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (PowerSeries.ext fun m => by simpa using h m)
  refine ⟨m + 1, fun ⟨b, hb⟩ => hm ?_⟩
  have : PowerSeries.coeff n a = PowerSeries.X ^ (m + 1) * PowerSeries.coeff n b := by
    rw [hb, R_127.Core.xA, ← map_pow, PowerSeries.coeff_C_mul]
  rw [this]
  exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) m (Nat.lt_succ_self m)

end Generic

/-! ### `S` -/

variable (prm : R_127.Param.{u})

theorem exists_mul_eq_algebraMap (s : S_127 prm) :
    ∃ t : R_127T prm, ∃ u : S_127 prm, IsUnit u ∧ s * u = algebraMap (R_127T prm) (S_127 prm) t := by
  obtain ⟨⟨t, m⟩, rfl⟩ := IsLocalization.mk'_surjective (I_127 prm).primeCompl s
  exact ⟨t, _, IsLocalization.map_units (S_127 prm) m, IsLocalization.mk'_spec _ _ _⟩

theorem toA_injective : Function.Injective (toA prm) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨t, u, hu, hsu⟩ := exists_mul_eq_algebraMap prm s
  have ht : ((t : R_127.Core.A (R_127k prm))) = 0 := by
    rw [← toA_algebraMap, ← hsu, map_mul, hs, zero_mul]
  have ht0 : t = 0 := Subtype.ext ht
  rw [ht0, map_zero] at hsu
  exact (hu.mul_left_eq_zero).mp hsu

theorem toA_xS : toA prm (xS prm) = R_127.Core.xA (R_127k prm) := toA_algebraMap prm _

theorem toA_yS : toA prm (yS prm) = R_127.Core.yA (R_127k prm) := toA_algebraMap prm _

theorem toA_zS : toA prm (zS_127 prm) = R_127.Core.zA prm.w := toA_algebraMap prm _

theorem toA_kS (c : R_127k prm) :
    toA prm (kS prm c) = algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)) c := by
  rw [kS, RingHom.comp_apply, toA_algebraMap]
  rfl

theorem algebraMap_mem_maximalIdeal {t : R_127T prm} (ht : t ∈ I_127 prm) :
    algebraMap (R_127T prm) (S_127 prm) t ∈ IsLocalRing.maximalIdeal (S_127 prm) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (I_127 prm) (S_127 prm)]
  exact Ideal.mem_map_of_mem _ ht

theorem xS_mem_maximalIdeal : xS prm ∈ IsLocalRing.maximalIdeal (S_127 prm) :=
  algebraMap_mem_maximalIdeal prm (R_127.Core.xElt_mem_I prm.w)

theorem yS_mem_maximalIdeal : yS prm ∈ IsLocalRing.maximalIdeal (S_127 prm) :=
  algebraMap_mem_maximalIdeal prm (R_127.Core.yElt_mem_I prm.w)

theorem xS_ne_zero : xS prm ≠ 0 := by
  intro h
  have := congrArg (toA prm) h
  rw [toA_xS, map_zero] at this
  exact R_127.Core.xA_ne_zero this

/-- **`xK⟦x⟧⟦y⟧ ∩ S = xS`.** -/
theorem xS_dvd_of_xA_dvd {s : S_127 prm} (h : R_127.Core.xA _ ∣ toA prm s) : xS prm ∣ s := by
  obtain ⟨t, u, hu, hsu⟩ := exists_mul_eq_algebraMap prm s
  obtain ⟨p, b, hb, htb⟩ := exists_eq_aeval_add_mul prm.w t.val t.property
  have ht : R_127.Core.xA _ ∣ (t : R_127.Core.A (R_127k prm)) := by
    rw [← toA_algebraMap, ← hsu, map_mul]
    exact dvd_mul_of_dvd_left h _
  have hp : p = 0 := by
    rw [htb, (xA_dvd_iff _), map_add, map_mul, modX_xA, zero_mul, add_zero] at ht
    have := congrArg (fun f => f p) modX_comp_aeval_yA
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at this
    rw [ht] at this
    exact Polynomial.coe_eq_zero_iff.mp (by simpa using this.symm)
  rw [hp, map_zero, zero_add] at htb
  have htx : t = R_127.Core.xElt prm.w * ⟨b, hb⟩ := Subtype.ext htb
  refine ⟨algebraMap (R_127T prm) (S_127 prm) ⟨b, hb⟩ * hu.unit⁻¹, ?_⟩
  rw [← mul_assoc, xS, ← map_mul, ← htx, ← hsu, mul_assoc, IsUnit.mul_val_inv, mul_one]

/-- **`x` is a prime element of `S`** (Nagata: `xS` is prime). -/
theorem xS_prime : Prime (xS prm) := by
  refine ⟨xS_ne_zero prm, fun hu => ?_, fun a b hab => ?_⟩
  · exact (IsLocalRing.mem_maximalIdeal _).mp (xS_mem_maximalIdeal prm) hu
  · have h : R_127.Core.xA _ ∣ toA prm a * toA prm b := by
      rw [← map_mul, ← toA_xS]; exact map_dvd _ hab
    rcases xA_prime.2.2 _ _ h with h | h
    · exact Or.inl (xS_dvd_of_xA_dvd prm h)
    · exact Or.inr (xS_dvd_of_xA_dvd prm h)

/-- **`⋂ xⁿS = 0`**, in the form: a nonzero `s` is `xᵐ p` with `x ∤ p`. -/
theorem exists_eq_pow_mul_not_dvd {s : S_127 prm} (hs : s ≠ 0) :
    ∃ m : ℕ, ∃ p : S_127 prm, s = xS prm ^ m * p ∧ ¬ xS prm ∣ p := by
  classical
  have hA : toA prm s ≠ 0 := fun h => hs (toA_injective prm (by rw [h, map_zero]))
  obtain ⟨N, hN⟩ := exists_not_xA_pow_dvd hA
  have hex : ∃ m, ¬ xS prm ^ (m + 1) ∣ s := by
    refine ⟨N, fun h => hN ?_⟩
    have := map_dvd (toA prm) h
    rw [map_pow, toA_xS] at this
    exact (pow_dvd_pow _ (Nat.le_succ N)).trans this
  obtain ⟨m, hm, hm1⟩ : ∃ m, xS prm ^ m ∣ s ∧ ¬ xS prm ^ (m + 1) ∣ s := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [not_not, Nat.sub_add_cancel hpos] at this
      exact this
  obtain ⟨p, hp⟩ := hm
  refine ⟨m, p, hp, fun ⟨q, hq⟩ => hm1 ⟨q, ?_⟩⟩
  rw [hp, hq, pow_succ]; ring

theorem aug_aeval_yA (p : Polynomial (R_127k prm)) :
    R_127.Core.aug (R_127k prm) (aeval (R_127.Core.yA (R_127k prm)) p) = p.coeff 0 := by
  have : (R_127.Core.aug (R_127k prm)).comp
      (aeval (R_127.Core.yA (R_127k prm)) : Polynomial (R_127k prm) →ₐ[R_127k prm] _).toRingHom
      = (Polynomial.constantCoeff : Polynomial (R_127k prm) →+* R_127k prm) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [R_127.Core.aug_algebraMap]
    · simp [R_127.Core.aug_yA]
  exact congrArg (fun f => f p) this

theorem mem_I_iff (t : R_127T prm) : t ∈ I_127 prm ↔ R_127.Core.aug _ (t : R_127.Core.A (R_127k prm)) = 0 := by
  change t ∈ R_127.Core.I prm.w ↔ _
  rw [← R_127.Core.ker_augT prm.w prm.constantCoeff_eq, RingHom.mem_ker]
  rfl

/-- **`𝔪_S = (x, y)`** (`⊆`). -/
theorem maximalIdeal_le_span :
    IsLocalRing.maximalIdeal (S_127 prm) ≤ Ideal.span {xS prm, yS prm} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (I_127 prm) (S_127 prm), Ideal.map_le_iff_le_comap]
  intro t ht
  rw [mem_I_iff] at ht
  obtain ⟨p, b, hb, htb⟩ := exists_eq_aeval_add_mul prm.w t.val t.property
  have hp0 : p.coeff 0 = 0 := by
    rw [← aug_aeval_yA prm, ← ht, htb, map_add, map_mul, R_127.Core.aug_xA, zero_mul, add_zero]
  obtain ⟨p', rfl⟩ := Polynomial.X_dvd_iff.mpr hp0
  have ht' : t = R_127.Core.yElt prm.w * ⟨aeval (R_127.Core.yA _) p', aeval_yA_mem prm.w p'⟩
      + R_127.Core.xElt prm.w * ⟨b, hb⟩ := by
    apply Subtype.ext
    rw [htb, map_mul, aeval_X]
    rfl
  rw [Ideal.mem_comap, ht', map_add, map_mul, map_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
  · exact Set.mem_insert_of_mem _ rfl
  · exact Set.mem_insert _ _

theorem maximalIdeal_eq_span :
    IsLocalRing.maximalIdeal (S_127 prm) = Ideal.span {xS prm, yS prm} := by
  refine le_antisymm (maximalIdeal_le_span prm) ?_
  rw [Ideal.span_le]
  rintro s (rfl | rfl)
  · exact xS_mem_maximalIdeal prm
  · exact yS_mem_maximalIdeal prm

/-- **Primes of `S` containing `x` are finitely generated**: they are `xS` and `𝔪_S = (x, y)`. -/
theorem fg_of_isPrime_of_xS_mem (P : Ideal (S_127 prm)) [hP : P.IsPrime] (hx : xS prm ∈ P) :
    P.FG := by
  classical
  by_cases hy : yS prm ∈ P
  · have hPm : P = IsLocalRing.maximalIdeal (S_127 prm) := by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) ?_
      rw [maximalIdeal_eq_span, Ideal.span_le]
      rintro s (rfl | rfl)
      · exact hx
      · exact hy
    rw [hPm, maximalIdeal_eq_span]
    exact ⟨{xS prm, yS prm}, by simp⟩
  · suffices hPx : P = Ideal.span {xS prm} by
      rw [hPx]; exact ⟨{xS prm}, by simp⟩
    refine le_antisymm (fun s hs => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    obtain ⟨t, u, hu, hsu⟩ := exists_mul_eq_algebraMap prm s
    obtain ⟨p, b, hb, htb⟩ := exists_eq_aeval_add_mul prm.w t.val t.property
    have ht : t = ⟨aeval (R_127.Core.yA _) p, aeval_yA_mem prm.w p⟩ + R_127.Core.xElt prm.w * ⟨b, hb⟩ :=
      Subtype.ext htb
    have htP : algebraMap (R_127T prm) (S_127 prm) t ∈ P := by
      rw [← hsu]; exact Ideal.mul_mem_right _ _ hs
    have hpP : algebraMap (R_127T prm) (S_127 prm) ⟨aeval (R_127.Core.yA _) p, aeval_yA_mem prm.w p⟩
        ∈ P := by
      rw [ht, map_add, map_mul] at htP
      have := P.sub_mem htP (Ideal.mul_mem_right
        (algebraMap (R_127T prm) (S_127 prm) ⟨b, hb⟩) _ hx)
      simpa [xS] using this
    have hp : p = 0 := by
      by_contra hp0
      obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
      rw [map_zero, sub_zero] at hpq hq
      have hq0 : q.coeff 0 ≠ 0 := fun h => hq (X_dvd_iff.mpr h)
      set m := p.rootMultiplicity 0
      have hqI : (⟨aeval (R_127.Core.yA _) q, aeval_yA_mem prm.w q⟩ : R_127T prm) ∉ I_127 prm := by
        rw [mem_I_iff]; change R_127.Core.aug _ (aeval _ q) ≠ 0
        rw [aug_aeval_yA]; exact hq0
      have hunit := IsLocalization.map_units (S_127 prm)
        (⟨_, hqI⟩ : (I_127 prm).primeCompl)
      have hsplit : algebraMap (R_127T prm) (S_127 prm) ⟨aeval (R_127.Core.yA _) p, aeval_yA_mem prm.w p⟩
          = yS prm ^ m * algebraMap (R_127T prm) (S_127 prm)
              ⟨aeval (R_127.Core.yA _) q, aeval_yA_mem prm.w q⟩ := by
        rw [yS, ← map_pow, ← map_mul]
        congr 1
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
        rw [hpq, map_mul, map_pow, aeval_X]
        rfl
      rw [hsplit] at hpP
      rcases hP.mem_or_mem hpP with h | h
      · exact hy (hP.mem_of_pow_mem m h)
      · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)
    rw [hp, map_zero, zero_add] at htb
    have htx : t = R_127.Core.xElt prm.w * ⟨b, hb⟩ := Subtype.ext htb
    rw [Ideal.mem_span_singleton]
    refine ⟨algebraMap (R_127T prm) (S_127 prm) ⟨b, hb⟩ * hu.unit⁻¹, ?_⟩
    rw [← mul_assoc, xS, ← map_mul, ← htx, ← hsu, mul_assoc, IsUnit.mul_val_inv, mul_one]

end R_127.N

end DartLean
