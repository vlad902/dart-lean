module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section

universe u

namespace DartLean

/-! # `ZMod n` is a self-injective ring

`ℤ/nℤ` is quasi-Frobenius; Mathlib has neither the notion nor this instance, so it is proved here
from Baer's criterion.

Two ingredients:

* `ZMod n` is a principal ideal ring (`IsPrincipalIdealRing.of_surjective` along `ℤ ↠ ZMod n`),
  so Baer's criterion only has to extend a map out of `span {a}`;
* the *double-annihilator* fact `zmod_dvd_of_ann_le`: in `ZMod n`, if everything that kills `a`
  kills `b`, then `a ∣ b`.  With `d = gcd(a.val, n)`, the element `n / d` kills `a`, hence kills
  `b`, which forces `d ∣ b.val`; and Bézout makes `d` a multiple of `a` in `ZMod n`.

The consequence used downstream is `zmod_injective`, feeding `MP_6_P_80` (self-injectivity is
stable under arbitrary products) for `RING_000179 = ∏_i ℤ/(2^i)`. -/

/-- **The double-annihilator property of `ZMod n`.**  If every `r` killing `a` also kills `b`,
then `a ∣ b`. -/
theorem zmod_dvd_of_ann_le {n : ℕ} [NeZero n] {a b : ZMod n}
    (h : ∀ r : ZMod n, r * a = 0 → r * b = 0) : a ∣ b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set A := a.val with hA
  set B := b.val with hB
  set d := Nat.gcd A n with hd
  have hdA : d ∣ A := Nat.gcd_dvd_left A n
  have hdn : d ∣ n := Nat.gcd_dvd_right A n
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right A hn
  have hacast : ((A : ℕ) : ZMod n) = a := ZMod.natCast_rightInverse a
  have hbcast : ((B : ℕ) : ZMod n) = b := ZMod.natCast_rightInverse b
  -- `n / d` annihilates `a`
  have hkill : ((n / d : ℕ) : ZMod n) * a = 0 := by
    rw [← hacast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨A', hA'⟩ := hdA
    refine ⟨A', ?_⟩
    calc n / d * A = n / d * (d * A') := by rw [hA']
      _ = (n / d * d) * A' := by ring
      _ = n * A' := by rw [Nat.div_mul_cancel hdn]
  -- hence it annihilates `b`, which forces `d ∣ B`
  have hkillb := h _ hkill
  rw [← hbcast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hkillb
  have hdB : d ∣ B := by
    obtain ⟨k, hk⟩ := hkillb
    have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    have h1 : (n / d) * B = (n / d) * (d * k) := by
      rw [hk]
      calc n * k = (d * (n / d)) * k := by rw [← hnd]
        _ = (n / d) * (d * k) := by ring
    have h2 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
    exact ⟨k, Nat.eq_of_mul_eq_mul_left h2 h1⟩
  -- Bézout: `d = A * s + n * t`, so `(d : ZMod n) = a * s`
  have hbez : (d : ℤ) = (A : ℤ) * Nat.gcdA A n + (n : ℤ) * Nat.gcdB A n :=
    Nat.gcd_eq_gcd_ab A n
  have hdz : ((d : ℕ) : ZMod n) = a * ((Nat.gcdA A n : ℤ) : ZMod n) := by
    have := congrArg (fun z : ℤ => ((z : ℤ) : ZMod n)) hbez
    simpa [hacast, ZMod.natCast_self] using this
  obtain ⟨B', hB'⟩ := hdB
  refine ⟨((Nat.gcdA A n : ℤ) : ZMod n) * (B' : ℕ), ?_⟩
  have : b = ((d : ℕ) : ZMod n) * ((B' : ℕ) : ZMod n) := by
    rw [← hbcast, hB', Nat.cast_mul]
  rw [this, hdz]
  ring

/-- **`ZMod n` is self-injective** (Baer's criterion). -/
theorem zmod_baer (n : ℕ) [NeZero n] : Module.Baer (ZMod n) (ZMod n) := by
  have : IsPrincipalIdealRing (ZMod n) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
  intro I g
  have : Submodule.IsPrincipal I := IsPrincipalIdealRing.principal I
  set a : ZMod n := Submodule.IsPrincipal.generator I with hadef
  have haI : a ∈ I := Submodule.IsPrincipal.generator_mem I
  have hspan : Ideal.span {a} = I := Ideal.span_singleton_generator I
  set b : ZMod n := g ⟨a, haI⟩ with hbdef
  have hann : ∀ r : ZMod n, r * a = 0 → r * b = 0 := by
    intro r hr
    have hz : r • (⟨a, haI⟩ : I) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_smul, smul_eq_mul] using hr
    have := congrArg g hz
    rw [map_smul, map_zero] at this
    simpa [smul_eq_mul] using this
  obtain ⟨c, hc⟩ := zmod_dvd_of_ann_le hann
  refine ⟨LinearMap.toSpanSingleton (ZMod n) (ZMod n) c, ?_⟩
  intro x hx
  have hx' : x ∈ Ideal.span {a} := by rwa [hspan]
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
  have hsub : (⟨r * a, hx⟩ : I) = r • (⟨a, haI⟩ : I) := by
    apply Subtype.ext
    simp [smul_eq_mul]
  rw [hsub, map_smul]
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← hbdef, hc]
  ring

/-- **`ZMod n` is injective as a module over itself.** -/
theorem zmod_injective (n : ℕ) [NeZero n] : Module.Injective (ZMod n) (ZMod n) :=
  Module.Baer.injective (zmod_baer n)

end DartLean
