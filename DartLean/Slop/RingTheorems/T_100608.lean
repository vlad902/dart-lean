module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100608` — Abelian ∧ semiperfect ∧ essential socle ⟹ Kasch (same side)

**Proof** (left-handed).  By Nicholson–Yousif, *Quasi-Frobenius Rings*, Prop. 1.44, `R` is left
Kasch as soon as every maximal left ideal `m` has a nonzero right annihilator
(`p81_left_of_forall_isMaximal_ann`).  Given `m`, semiperfectness gives an idempotent `e ≠ 0` with
`1 - e ∈ m` and `x e ∈ m ⟹ x e ∈ J` (Lam, *FCNR*, (24.12);
`IsSemiperfectRing.exists_idempotent_of_isMaximal`).  The left ideal `Re` is nonzero, so the
essential left socle meets it: pick `0 ≠ c = r e ∈ soc(_RR)`.  `e` is central (Abelian), so
`e c = c`.  For `x ∈ m`, `x e = x - x(1 - e) ∈ m`, so `x e ∈ J`, and `J · soc = 0` gives
`x c = (x e) c = 0`.

The commutative case is the special case.  Abelian cannot be dropped (`T_n(k)`, `n ≥ 2`, is
Artinian, hence semiperfect with essential socle, and not Kasch), and semiperfect cannot be
weakened to semilocal: the commutative semilocal ring `A ⋉ (K / A_{(x)})`,
`A = k[x]_{(x),(x-1)}`, `K = k(x)`, has essential socle but `r((x-1)A ⋉ M) = 0`.
Own proof; a search of DaRT's publications and the held Nicholson–Yousif texts found no
statement of this implication (N–Y Thm 3.12 needs mininjectivity instead of Abelian).
-/

namespace AbelianSemiperfectKasch

variable {R : Type u} [Ring R]

/-- **Abelian ∧ semiperfect ∧ essential left socle ⟹ left Kasch.** -/
theorem P_81_left (h40 : P_40 R) (h25 : P_25 R) (h101 : P_101.left R) : P_81.left R := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨e, he, he0, h1e, hJ⟩ :=
    (ContKasch.isSemiperfectRing_of_P_25 h25).exists_idempotent_of_isMaximal hm
  have hK : Ideal.span ({e} : Set R) ≠ ⊥ := by
    intro h
    have := Ideal.mem_span_singleton_self e
    rw [h] at this
    exact he0 (by simpa using this)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp (h101 _ hK)
  obtain ⟨hcs, hce⟩ := Submodule.mem_inf.mp hc
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hce
  have hec : e * (r * e) = r * e := by rw [← mul_assoc, h40 e he r, mul_assoc, he.eq]
  refine ⟨r * e, hc0, fun x hx => ?_⟩
  have hxe : x * e ∈ m := by
    have h1 : x * (1 - e) ∈ m := by simpa [smul_eq_mul] using m.smul_mem x h1e
    have : x * e = x - x * (1 - e) := by noncomm_ring
    rw [this]
    exact m.sub_mem hx h1
  rw [← hec, ← mul_assoc]
  exact jacobson_mul_socle_eq_zero (hJ x hxe) hcs

end AbelianSemiperfectKasch

variable {R : Type u} [Ring R]

/-- **T_100608** (matching `T_100608/LOG.yaml`, side codes `0 ∧ 0 ∧ 2 ⟹ 2`): *Abelian ∧ semiperfect ∧
essential left socle ⟹ left Kasch*. -/
@[dart_ring_theorem]
theorem T_100608 : P_40 R ∧ P_25 R ∧ P_101.left R → P_81.left R :=
  fun ⟨h40, h25, h101⟩ => AbelianSemiperfectKasch.P_81_left h40 h25 h101

/-- **T_100608, mirror** (side codes `0 ∧ 0 ∧ 3 ⟹ 3`): *Abelian ∧ semiperfect ∧ essential right socle
⟹ right Kasch*. -/
theorem T_100608_right : P_40 R ∧ P_25 R ∧ P_101.right R → P_81.right R :=
  fun ⟨h40, h25, h101⟩ => AbelianSemiperfectKasch.P_81_left (R := Rᵐᵒᵖ)
    (P_40.symmetric h40) (P_25.symmetric h25) h101

end DartLean
