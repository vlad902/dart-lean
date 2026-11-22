module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan

@[expose] public section

universe u

namespace DartLean

/-! # `T_100762` — left principal ideal ring ∧ essential right socle ⟹ left Artinian

**Proof** (self-contained; it uses only that the two-sided ideals `Soc(R_R)` and `r(Soc(R_R))`
are principal as left ideals, and that `R` is left Noetherian).  Let `S = Soc(R_R)`.

1. `S` is a two-sided ideal, so `S = R s₀`; put `T = r(S) = r(s₀)`, a two-sided ideal.
2. `R/T ≅ s₀R ⊆ S` as right modules, so `R/T` is a semisimple ring.
3. `T = R t`; since `T` is two-sided, `tR ⊆ Rt`, hence `tᵏR ⊆ Rtᵏ` for all `k`.
4. `t` is nilpotent: by ACC choose `n` with `ℓ(tⁿ) = ℓ(tⁿ⁺¹)`.  If `tⁿ ≠ 0`, essentiality of `S`
   gives `0 ≠ tⁿr ∈ S`; write `tⁿr = ctⁿ`.  As `S t = 0`, `ctⁿ⁺¹ = 0`, so `ctⁿ = 0 = tⁿr`.
5. So `T = Rt` is nilpotent (`Tᵏ ⊆ Rtᵏ`), `T = J(R)` and `R` is semiprimary; a left Noetherian
   semiprimary ring is left Artinian (Hopkins–Levitzki).

The side matters: the same-side statement (left PIR ∧ essential *left* socle) is false.  The
PIR hypothesis is not just Noetherianity: `A ⋉ M` with `A = M = k[x]`, `x` acting on the right of
`M` as `1`, is left Noetherian with essential right socle `0 ⋉ M = R·(0,1)`, but
`r(0 ⋉ M) = (x - 1)A ⋉ M = R(x-1,0) + R(0,1)` is not left principal and not nilpotent.
-/

variable {R : Type u} [Ring R]

open MulOpposite

/-- **T_100762** (matching `T_100762/LOG.yaml`, side codes `2:66 ∧ 3:101 ⟹ 2:63`): *a left principal
ideal ring with essential right socle is left Artinian.* -/
@[dart_ring_theorem]
theorem T_100762 : P_66.left R ∧ P_101.right R → P_63.left R := by
  rintro ⟨h66, h101⟩
  change IsPrincipalIdealRing R at h66
  change IsEssential (Ring.socle Rᵐᵒᵖ) at h101
  change IsArtinianRing R
  -- `S`: the right socle, as a (two-sided, hence left) ideal of `R`.
  let S : Ideal R :=
    { carrier := {x | op x ∈ Ring.socle Rᵐᵒᵖ}
      add_mem' := fun {a b} ha hb => by
        simpa [Set.mem_ofPred_eq, op_add] using add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change op (c * x) ∈ Ring.socle Rᵐᵒᵖ
        rw [op_mul]
        exact Ideal.mul_mem_right _ _ hx }
  obtain ⟨s₀, hs₀⟩ := (IsPrincipalIdealRing.principal S).principal
  have hSmem : ∀ x : R, op x ∈ Ring.socle Rᵐᵒᵖ → ∃ a, a * s₀ = x := fun x hx => by
    have : x ∈ S := hx
    rw [hs₀] at this
    exact Ideal.mem_span_singleton'.mp this
  have hs₀S : op s₀ ∈ Ring.socle Rᵐᵒᵖ := by
    have : s₀ ∈ S := by rw [hs₀]; exact Ideal.mem_span_singleton_self s₀
    exact this
  -- `s₀ R ⊆ S = R s₀`.
  have hSr : ∀ r : R, ∃ a, a * s₀ = s₀ * r := fun r =>
    hSmem _ (by rw [op_mul]; exact Submodule.smul_mem _ (op r) hs₀S)
  -- `T = r(S) = r(s₀)`, a two-sided ideal, principal as a left ideal: `T = R t`.
  let T : Ideal R :=
    { carrier := {x | s₀ * x = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_add, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
        obtain ⟨a, ha⟩ := hSr c
        rw [← mul_assoc, ← ha, mul_assoc, hx, mul_zero] }
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal T).principal
  have hTmem : ∀ x : R, s₀ * x = 0 → ∃ a, a * t = x := fun x hx => by
    have : x ∈ T := hx
    rw [ht] at this
    exact Ideal.mem_span_singleton'.mp this
  have ht0 : s₀ * t = 0 := by
    have : t ∈ T := by rw [ht]; exact Ideal.mem_span_singleton_self t
    exact this
  -- `t` normalizes: `t R ⊆ R t`, hence `tᵏ R ⊆ R tᵏ`.
  have hnorm1 : ∀ r : R, ∃ c, t * r = c * t := fun r => by
    obtain ⟨c, hc⟩ := hTmem (t * r) (by rw [← mul_assoc, ht0, zero_mul])
    exact ⟨c, hc.symm⟩
  have hnorm : ∀ (k : ℕ) (r : R), ∃ c, t ^ k * r = c * t ^ k := by
    intro k
    induction k with
    | zero => intro r; exact ⟨r, by simp⟩
    | succ k ih =>
      intro r
      obtain ⟨c₁, hc₁⟩ := hnorm1 r
      obtain ⟨c₂, hc₂⟩ := ih c₁
      exact ⟨c₂, by rw [pow_succ, mul_assoc, hc₁, ← mul_assoc, hc₂, mul_assoc]⟩
  -- every element of the right socle kills `t` on the left.
  have hSt : ∀ y : R, op y ∈ Ring.socle Rᵐᵒᵖ → y * t = 0 := fun y hy => by
    obtain ⟨a, rfl⟩ := hSmem y hy
    rw [mul_assoc, ht0, mul_zero]
  -- ACC on the left annihilators `ℓ(tᵏ)`.
  let f : ℕ →o Ideal R :=
    { toFun := fun k => LinearMap.ker (LinearMap.toSpanSingleton R R (t ^ k))
      monotone' := fun k l hkl x hx => by
        simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hx ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
        rw [pow_add, ← mul_assoc, hx, zero_mul] }
  have hf : ∀ k (x : R), x ∈ f k ↔ x * t ^ k = 0 := fun k x => by
    change LinearMap.toSpanSingleton R R (t ^ k) x = 0 ↔ _
    simp
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  -- `t` is nilpotent: otherwise `tⁿ R` meets the right socle, which kills `t`.
  have htn : t ^ n = 0 := by
    by_contra hne
    have hK : Ideal.span {op (t ^ n)} ≠ (⊥ : Ideal Rᵐᵒᵖ) := by
      rw [Ne, Ideal.span_singleton_eq_bot, op_eq_zero_iff]; exact hne
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (h101 _ hK)
    obtain ⟨hzS, hzK⟩ := Submodule.mem_inf.mp hz
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hzK
    have hmem : op (t ^ n * a.unop) ∈ Ring.socle Rᵐᵒᵖ := by simpa using hzS
    obtain ⟨c, hc⟩ := hnorm n a.unop
    have h1 := hSt _ hmem
    rw [hc, mul_assoc, ← pow_succ] at h1
    have h2 : c ∈ f n := by rw [hn (n + 1) (by omega)]; exact (hf _ _).mpr h1
    rw [hf] at h2
    apply hz0
    have : a * op (t ^ n) = op (t ^ n * a.unop) := by simp
    rw [this, hc, h2, op_zero]
  -- On the opposite side: `N = ker (a ↦ a · op s₀) = op T`.
  let N : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op s₀))
  have hNmem : ∀ a : Rᵐᵒᵖ, a ∈ N ↔ s₀ * a.unop = 0 := fun a => by
    simp only [N, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [← op_unop a, ← op_mul, op_eq_zero_iff, unop_op]
  have : N.IsTwoSided := ⟨fun {a} b ha => by
    rw [hNmem] at ha ⊢
    obtain ⟨c, hc⟩ := hSr b.unop
    rw [unop_mul, ← mul_assoc, ← hc, mul_assoc, ha, mul_zero]⟩
  -- `N ^ k ⊆ {a | unop a ∈ R tᵏ}`.
  let P : ℕ → Submodule Rᵐᵒᵖ Rᵐᵒᵖ := fun k =>
    { carrier := {a | ∃ c, a.unop = c * t ^ k}
      add_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [unop_add, hc, hd, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun b a ⟨c, hc⟩ => by
        obtain ⟨c', hc'⟩ := hnorm k b.unop
        exact ⟨c * c', by rw [smul_eq_mul, unop_mul, hc, mul_assoc, hc', mul_assoc]⟩ }
  have hNpow : ∀ k, N ^ k ≤ P k := by
    intro k
    induction k with
    | zero => intro a _; exact ⟨a.unop, by simp⟩
    | succ k ih =>
      rw [Submodule.pow_succ]
      refine Submodule.mul_le.mpr fun m hm n' hn' => ?_
      obtain ⟨c, hc⟩ := ih hm
      obtain ⟨d, hd⟩ := hTmem _ ((hNmem n').mp hn')
      obtain ⟨c', hc'⟩ := hnorm1 c
      exact ⟨d * c', by
        rw [unop_mul, hc, ← hd, mul_assoc, ← mul_assoc t, hc', pow_succ', mul_assoc,
          mul_assoc]⟩
  have hNnil : N ^ n = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    obtain ⟨c, hc⟩ := hNpow n ha
    rw [htn, mul_zero] at hc
    rw [Submodule.mem_bot, ← op_unop a, hc, op_zero]
  -- `Rᵐᵒᵖ ⧸ N ≅ s₀ R ⊆ Soc(R_R)` is semisimple.
  have hss : IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N) := by
    let φ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op s₀)
    have hle : LinearMap.range φ ≤ Ring.socle Rᵐᵒᵖ := by
      rintro _ ⟨a, rfl⟩
      exact Submodule.smul_mem _ a hs₀S
    have : IsSemisimpleModule Rᵐᵒᵖ (LinearMap.range φ) :=
      IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact IsSemisimpleModule.congr φ.quotKerEquivRange
  have hssR : IsSemisimpleRing (Rᵐᵒᵖ ⧸ N) := by
    rw [IsSemisimpleRing, isSemisimpleModule_iff,
      ← (Lenagan.quotientSubmoduleOrderIso N).complementedLattice_iff, ← isSemisimpleModule_iff]
    exact hss
  have : IsSemiprimaryRing Rᵐᵒᵖ := FPFNoeth.isSemiprimaryRing_of hNnil hssR
  have : IsSemiprimaryRing R := (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := R)).mp this
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

/-- **T_100762, mirror** (side codes `3:66 ∧ 2:101 ⟹ 3:63`): `T_100762` at `Rᵐᵒᵖ`. -/
theorem T_100762_right : P_66.right R ∧ P_101.left R → P_63.right R := fun ⟨h66, h101⟩ ↦
  T_100762 (R := Rᵐᵒᵖ) ⟨h66, P_101.well_defined (RingEquiv.opOp R) h101⟩

end DartLean
