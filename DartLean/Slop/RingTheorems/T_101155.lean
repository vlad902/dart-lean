module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Regular.GoodearlPrimitive
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

universe u

namespace DartLean

/-! # `T_101155` — directly irreducible ∧ regular ∧ left CS ⟹ fully prime

**Strengthening.**  The proposed row was *prime ∧ regular ∧ left self-injective ⟹ fully prime*
(`0:9 ∧ 0:14 ∧ 2:80 ⟹ 0:17`).  Here prime is weakened to directly irreducible (`P_38`) and left
self-injective to left CS (`P_110`); the proposed row follows since prime ⟹ directly irreducible
and self-injective ⟹ CS (`isCSRing_of_injective`).  `T_101155_of_P_80` records it.

**Proof.**  `R` is regular, left CS and (being regular) left
nonsingular.
1. *`R` is prime* (`prime_of_directlyIrreducible`).  If `a R b = 0` with `a ≠ 0`, the left ideal
   `N = {x | x R b = 0}` is two-sided and closed (nonsingularity), so `N = R k` for an idempotent
   `k` (CS).  As `N` is a right ideal, `k R (1 - k) = 0`; for `y = (1 - k) x k` regularity gives
   `y = y z y = 0`, so `k` is central, hence `k = 1` and `b = 0`.
2. *Comparability* (`GoodearlPrimitive.comparable`; Goodearl 1973 Lemma 5′): for idempotents
   `e, f`, `R e ≲ R f` or `R f ≲ R e`.
3. *Fully prime* (Goodearl VNRR Prop 8.5).  Let `I` be a proper ideal, `a R b ⊆ I`; write
   `a = a x a`, `b = b y b`, `e = x a`, `f = y b`.  If `R e ≲ R f`, `e = α f β` and
   `a = a e = (a α y b) β ∈ I`; if `R f ≲ R e`, `f = α e β` and
   `b = b f f = b α x (a β y b) ∈ I`.

**Citation**: K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979 (DaRT `PUB_000007`, the
1991 Krieger reprint), Cor 13.4 (regular + right CS = right continuous), Cor 13.21 (right
continuous regular rings satisfy general comparability) and Prop 8.5 (comparability axiom ⟹
all proper ideals prime).  For `B(R) = {0, 1}` (directly irreducible), general comparability is
the comparability axiom.  The proposed row is Cor 9.16 + Prop 8.5.  Goodearl is right-handed, so
his statements give `T_101155_mirror` directly.
-/

namespace RegularCSFullyPrime

variable {R : Type u} [Ring R]

/-- The left ideal `{x | x R b = 0}`. -/
def annR (b : R) : Ideal R where
  carrier := {x | ∀ r : R, x * r * b = 0}
  add_mem' {x y} hx hy r := by rw [add_mul, add_mul, hx r, hy r, add_zero]
  zero_mem' r := by rw [zero_mul, zero_mul]
  smul_mem' s x hx := by
    intro r
    have h := hx r
    calc s • x * r * b = s * (x * r * b) := by rw [smul_eq_mul]; noncomm_ring
      _ = 0 := by rw [h, mul_zero]

theorem mem_annR {b x : R} : x ∈ annR b ↔ ∀ r : R, x * r * b = 0 := Iff.rfl

theorem mul_mem_annR {b x : R} (hx : x ∈ annR b) (s : R) : x * s ∈ annR b := fun r => by
  rw [mul_assoc x, hx (s * r)]

/-- **A directly irreducible, von Neumann regular, left CS ring is prime.** -/
theorem prime_of_directlyIrreducible (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (h38 : P_38 R) : P_9 R := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  obtain ⟨k, hk, hess⟩ := exists_idem_isEssentialIn hcs (annR b)
  -- `R k ≤ N`: `N` is closed, by nonsingularity
  have hkN : ∀ x ∈ (Ideal.span {k} : Ideal R), x ∈ annR b := by
    intro x hx r
    refine hns _ ?_
    have hE : IsEssential (Submodule.comap (LinearMap.toSpanSingleton R R x) (annR b)) :=
      isEssential_comap_of_isEssentialIn (LinearMap.toSpanSingleton R R x) hess
        (fun s => (Ideal.span {k}).smul_mem s hx)
    refine IsEssential.mono (fun s hs => ?_) hE
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hs
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    rw [← mul_assoc, ← mul_assoc, hs r]
  have hk_mem : k ∈ annR b := hkN k (Ideal.mem_span_singleton_self k)
  have hNk : ∀ x ∈ annR b, x * k = x := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hk).mp (hess.le hx)
  -- `k R (1 - k) = 0`
  have hkx : ∀ x : R, k * x * k = k * x := fun x => hNk _ (mul_mem_annR hk_mem x)
  -- `k` is central
  have hcen : ∀ x : R, k * x = x * k := by
    intro x
    set y := x * k - k * x * k with hy
    obtain ⟨z, hz⟩ := hreg y
    have hyzy : y * z * y = 0 := by
      have h1 : k * z * k = k * z := hkx z
      rw [hy]
      have : (x * k - k * x * k) * z * (x * k - k * x * k)
          = (x - k * x) * (k * z - k * z * k) * x * k := by noncomm_ring
      rw [this, h1, sub_self, mul_zero, zero_mul, zero_mul]
    have hy0 : y = 0 := by rw [hz, hyzy]
    rw [hy, sub_eq_zero] at hy0
    rw [hy0, hkx]
  rcases h38 k hk hcen with rfl | rfl
  · exact ha (by simpa using (hNk a hab).symm)
  · exact hb (by simpa using hk_mem 1)

/-- **Fully prime from comparability**: in a prime, von Neumann regular, left CS ring every
proper two-sided ideal is prime. -/
theorem fullyPrime (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R) (hprime : P_9 R) :
    P_17 R := by
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  intro I _
  rw [prime_quotient_iff]
  intro a b hab
  obtain ⟨x, hx⟩ := hreg a
  obtain ⟨y, hy⟩ := hreg b
  have he : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    conv_rhs => rw [hx]
    noncomm_ring
  have hf : IsIdempotentElem (y * b) := by
    change y * b * (y * b) = y * b
    conv_rhs => rw [hy]
    noncomm_ring
  rcases GoodearlPrimitive.comparable hreg hcs hns hprime he hf with
    ⟨α, β, -, hαf, -, hαβ⟩ | ⟨α, β, -, hαe, -, hαβ⟩
  · left
    have hae : a * (x * a) = a := by rw [← mul_assoc]; exact hx.symm
    have he' : x * a = α * (y * b) * β := by rw [hαf, hαβ]
    have : a = a * (α * y) * b * β := by
      calc a = a * (α * (y * b) * β) := by rw [← he', hae]
        _ = a * (α * y) * b * β := by noncomm_ring
    rw [this]
    exact I.mul_mem_right _ _ (hab _)
  · right
    have hbf : b * (y * b) = b := by rw [← mul_assoc]; exact hy.symm
    have hf' : y * b = α * (x * a) * β := by rw [hαe, hαβ]
    have : b = b * α * x * (a * (β * y) * b) := by
      calc b = b * (y * b) * (y * b) := by rw [hbf, hbf]
        _ = b * (α * (x * a) * β) * (y * b) := by rw [← hf']
        _ = b * α * x * (a * (β * y) * b) := by noncomm_ring
    rw [this]
    exact I.mul_mem_left _ _ (hab _)

end RegularCSFullyPrime

variable {R : Type u} [Ring R]

/-- **T_101155** (DaRT sides `0:38 ∧ 0:14 ∧ 2:110 ⟹ 0:17`): *a directly irreducible, von Neumann
regular, left CS ring is fully prime.* -/
@[dart_ring_theorem]
theorem T_101155 : P_38 R ∧ P_14 R ∧ P_110.left R → P_17 R := by
  rintro ⟨h38, h14, h110⟩
  have hcs : IsCSRing R := isCSRing_of_P_110 h110
  exact RegularCSFullyPrime.fullyPrime h14 hcs
    (RegularCSFullyPrime.prime_of_directlyIrreducible h14 hcs h38)

/-- The mirror of **T_101155** (DaRT sides `0:38 ∧ 0:14 ∧ 3:110 ⟹ 0:17`). -/
theorem T_101155_mirror : P_38 R ∧ P_14 R ∧ P_110.right R → P_17 R := by
  rintro ⟨h38, h14, h110⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_17).mpr
    (T_101155 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_38).mp h38,
      (SymmetricRingProperty.symmetric_iff' R P_14).mp h14, h110⟩)

/-- The proposed row of **T_101155** (`0:9 ∧ 0:14 ∧ 2:80 ⟹ 0:17`), a special case. -/
theorem T_101155_of_P_80 : P_9 R ∧ P_14 R ∧ P_80.left R → P_17 R := by
  rintro ⟨h9, h14, h80⟩
  exact RegularCSFullyPrime.fullyPrime h14 (isCSRing_of_injective h80) h9

end DartLean
