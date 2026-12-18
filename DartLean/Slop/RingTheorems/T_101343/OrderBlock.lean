module

public import DartLean.Slop.Localization.TwoSidedOrders
public import DartLean.Slop.Radicals.SemiprimaryTops

@[expose] public section

universe v w

namespace DartLean

/-! # The order lemma: the block of a simple module meeting `R` lies in `R` (for `T_101343`)

Let `ι : R → Q` be a two-sided order (`IsOrder`) in a semiprimary ring `Q`, `J = J(Q)`,
`π : Q → Q̄ = Q ⧸ J`, `ρ = π ∘ ι`.  Let `x₀ ∈ Q` generate a simple left `Q`-module `Q x₀` such that
`R x₀` is a simple left `R`-module (elementwise: `ι r x₀ ≠ 0 ⟹ x₀ ∈ R ι r x₀`).

**`exists_idem_of_simple` (D).**  There is an idempotent `ε ∈ R` with `Q ι(ε) ⊆ ι(R)`,
`ι(ε) Q ⊆ ι(R)`, `ι(ε)` central modulo `J`, and `ι(ε) w = w` for all `w ∈ Q x₀`.

1. (`exists_mul_eq_self_forall_mul_mem_jacobson`) There is `g ∈ Q` with `g x₀ = x₀` and
   `b g ∈ J` whenever `b x₀ = 0`: `γ = ḡ` generates a complement of `ann(x₀)‾` in `Q̄`.
2. `R̄ γ ≅ R x₀`, so `R̄ γ` is simple; a left fraction of `g` gives `γ ∈ R̄`.
3. (`exists_central_idem_core`, in `Q̄`)  The two-sided ideal `Q̄ γ Q̄` is `Q̄ h` with `h` central
   idempotent, `h = ∑ pᵢ γ qᵢ`, `γ h = γ`.  With common denominators `ρ(c) pᵢ = ρ(aᵢ)`,
   `qᵢ ρ(d) = ρ(bᵢ)`, `z = h u = ∑ ρ(aᵢ) γ ρ(bᵢ)` (`u = ρ(c d)` a unit) lies in the Artinian
   `R`-module `M = ∑ R̄ γ ρ(bᵢ)`.  The chain `R̄ zᵐ` stabilizes, so `h = r z ∈ R̄`; then for
   `ρ(s)` a unit the chain `R̄ h ρ(s)ᵐ ⊆ M` stabilizes, so `h ρ(s)⁻¹ ∈ R̄`, and right fractions
   give `Q̄ h ⊆ R̄`.
4. Lift `h` to an idempotent `ε ∈ R` (the kernel of `ρ` is nil) and apply the conductor lemma
   (`TwoSidedOrders.lean`) on both sides.

**`forall_mul_mem_range_of_simple`.**  Any idempotent `e` with simple top and `e Q x₀ ≠ 0` has
`Q e Q ⊆ ι(R)` (`mk_mul_eq_zero_or_eq` gives `ē ε̄ = ē`, then
`mem_of_isIdempotentElem_of_sub_mem_jacobson` puts `e` in `Q ι(ε) Q`).  Its hypotheses are
supplied for `x₀` in a simple left ideal `S` by `isSimpleModule_span_of_mem` and, when
`S ≅ top(e)`, by `exists_mul_mul_ne_zero_of_nonempty_linearEquiv`.
-/

namespace QF101343

open MulOpposite TwoSidedSpan SemiprimaryTop TwoSidedOrder

/-! ### Generic module lemmas -/

section Modules

variable {R : Type v} {N : Type w} [Ring R] [AddCommGroup N] [Module R N]

/-- `R v` is simple when `v ≠ 0` and every nonzero `r v` regenerates `v`. -/
theorem isSimpleModule_span_singleton {v : N} (hv : v ≠ 0)
    (h : ∀ r : R, r • v ≠ 0 → ∃ r' : R, r' • r • v = v) :
    IsSimpleModule R (Submodule.span R {v}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨by simpa using hv, fun K hK => ?_⟩
  by_contra hK0
  obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hK.le hkK)
  obtain ⟨r', hr'⟩ := h r hk0
  have : Submodule.span R {v} ≤ K := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hr']
    exact K.smul_mem r' hkK
  exact hK.not_ge this

/-- **Chains of cyclic submodules in an Artinian module.**  If `f (m + 1) ∈ R f m` and all `f m`
lie in an Artinian submodule, then `f n ∈ R f (n + 1)` for some `n`. -/
theorem exists_eq_smul_succ (M : Submodule R N) [IsArtinian R M] (f : ℕ → N)
    (hf : ∀ m, f m ∈ M) (hstep : ∀ m, ∃ r : R, f (m + 1) = r • f m) :
    ∃ n, ∃ r : R, f n = r • f (n + 1) := by
  let K : ℕ → Submodule R M := fun m => (Submodule.span R {f m}).comap M.subtype
  have hanti : Antitone K := antitone_nat_of_succ_le fun m x hx => by
    simp only [K, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    obtain ⟨r, hr⟩ := hstep m
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
    rw [← ht, hr, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := R) (M := M) ⟨K, hanti⟩
  have hmem : (⟨f n, hf n⟩ : M) ∈ K (n + 1) := by
    have : K n = K (n + 1) := hn (n + 1) (Nat.le_succ n)
    rw [← this]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨n, r, hr.symm⟩

end Modules

/-- Cancel a unit power: `x vⁿ = y vⁿ⁺¹ ⟹ x = y v`. -/
theorem eq_mul_of_mul_pow_eq {S : Type w} [Ring S] {x y v : S} (hv : IsUnit v) (n : ℕ)
    (h : x * v ^ n = y * v ^ (n + 1)) : x = y * v := by
  rw [pow_succ', ← mul_assoc] at h
  exact (hv.pow n).mul_left_inj.mp h

/-! ### Step 3: the block in the semisimple quotient -/

section Core

variable {R : Type v} {S : Type w} [Ring R] [Ring S] [IsSemisimpleRing S] {ρ : R →+* S}

/-- **The order lemma in a semisimple ring.**  Let `ρ : R → S` have right and left fractions with
unit denominators, and let `γ ∈ ρ(R)` be nonzero with `ρ(R) γ` a simple `R`-module.  Then there
is a central idempotent `h ∈ ρ(R)` with `γ h = γ` and `S h ⊆ ρ(R)`. -/
theorem exists_central_idem_core
    (hright : ∀ q : S, ∃ a s : R, IsUnit (ρ s) ∧ q * ρ s = ρ a)
    (hleft : ∀ q : S, ∃ a s : R, IsUnit (ρ s) ∧ ρ s * q = ρ a)
    {γ : S} (hγR : γ ∈ Set.range ρ) (hγ0 : γ ≠ 0)
    (hγ : ∀ r : R, ρ r * γ ≠ 0 → ∃ r' : R, ρ r' * (ρ r * γ) = γ) :
    ∃ h : S, IsIdempotentElem h ∧ (∀ s, h * s = s * h) ∧ γ * h = γ ∧ h ∈ Set.range ρ ∧
      ∀ q, q * h ∈ Set.range ρ := by
  classical
  obtain ⟨h, hh, hc, hmem, n, p, q, hpq⟩ := exists_central_idem_of_elem γ
  have hγh : γ * h = γ := (hmem γ).mp (TwoSidedIdeal.subset_span rfl)
  obtain ⟨c, hcu, hcp⟩ := exists_left_denom hleft p
  obtain ⟨d, hdu, hdq⟩ := exists_right_denom hright q
  choose a ha using hcp
  choose b hb using hdq
  obtain ⟨g₀, rfl⟩ := hγR
  let _ : Module R S := Module.compHom S ρ
  have hsmul : ∀ (r : R) (x : S), r • x = ρ r * x := fun _ _ => rfl
  have hsimple : IsSimpleModule R (Submodule.span R {ρ g₀}) :=
    isSimpleModule_span_singleton hγ0 fun r hr => by
      rw [hsmul] at hr
      obtain ⟨r', h'⟩ := hγ r hr
      exact ⟨r', by rw [hsmul, hsmul]; exact h'⟩
  let G := Submodule.span R {ρ g₀}
  have : IsArtinian R G := inferInstance
  let F : (Fin n → G) →ₗ[R] S :=
    { toFun := fun x => ∑ i, (x i : S) * ρ (b i)
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, Submodule.coe_smul, hsmul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  let M := LinearMap.range F
  have hMsmul : ∀ (r : R) {x : S}, x ∈ M → ρ r * x ∈ M := fun r x hx => M.smul_mem r hx
  set u := ρ c * ρ d with hu
  have huu : IsUnit u := hcu.mul hdu
  set z := h * u with hz
  clear_value z u
  have hzsum : z = ∑ i, ρ (a i) * ρ g₀ * ρ (b i) := by
    have : z = ρ c * h * ρ d := by rw [hz, hu, ← mul_assoc, hc]
    rw [this, hpq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ha i, ← hb i]
    simp only [mul_assoc]
  have hzM : z ∈ M := by
    refine ⟨fun i => ⟨ρ (a i) * ρ g₀, ?_⟩, ?_⟩
    · rw [← hsmul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · change ∑ i, ρ (a i) * ρ g₀ * ρ (b i) = z
      exact hzsum.symm
  obtain ⟨z₀, hz₀⟩ : z ∈ Set.range ρ :=
    ⟨∑ i, a i * g₀ * b i, by rw [hzsum, map_sum]; simp only [map_mul]⟩
  have hpowz : ∀ k : ℕ, z ^ (k + 1) = h * u ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hz]
    | succ k ih =>
      rw [pow_succ, ih, hz]
      calc h * u ^ (k + 1) * (h * u) = h * (u ^ (k + 1) * h) * u := by simp only [mul_assoc]
        _ = h * (h * u ^ (k + 1)) * u := by rw [hc (u ^ (k + 1))]
        _ = h * u ^ (k + 1 + 1) := by rw [← mul_assoc, hh.eq, mul_assoc, ← pow_succ]
  -- chain `R̄ z^(m+1)`
  obtain ⟨m, r, hr⟩ := exists_eq_smul_succ M (fun m => z ^ (m + 1))
    (fun m => by
      change z ^ (m + 1) ∈ M
      rw [pow_succ, ← hz₀, ← map_pow]
      exact hMsmul _ (hz₀ ▸ hzM))
    (fun m => ⟨z₀, by change z ^ (m + 1 + 1) = ρ z₀ * z ^ (m + 1); rw [hz₀, pow_succ']⟩)
  change z ^ (m + 1) = ρ r * z ^ (m + 1 + 1) at hr
  rw [hpowz, hpowz, ← mul_assoc] at hr
  have hh_eq : h = ρ r * z := by
    rw [eq_mul_of_mul_pow_eq huu (m + 1) hr, hz, mul_assoc]
  have hhR : h ∈ Set.range ρ := ⟨r * z₀, by rw [hh_eq, map_mul, hz₀]⟩
  refine ⟨h, hh, hc, by rw [hγh], hhR, fun x => ?_⟩
  obtain ⟨a', s, hs, hxs⟩ := hright x
  obtain ⟨V, hV⟩ := hs
  -- chain `R̄ h ρ(s)^m`
  obtain ⟨m', r', hr'⟩ := exists_eq_smul_succ M (fun m => h * ρ s ^ m)
    (fun m => by
      change h * ρ s ^ m ∈ M
      rw [hc, ← map_pow, hh_eq, ← mul_assoc, ← map_mul]
      exact hMsmul _ hzM)
    (fun m => ⟨s, by
      change h * ρ s ^ (m + 1) = ρ s * (h * ρ s ^ m)
      rw [pow_succ', ← mul_assoc, hc (ρ s), mul_assoc]⟩)
  change h * ρ s ^ m' = ρ r' * (h * ρ s ^ (m' + 1)) at hr'
  rw [← mul_assoc] at hr'
  have h1 := eq_mul_of_mul_pow_eq (hV ▸ V.isUnit) m' hr'
  have hx : x = ρ a' * ↑V⁻¹ := by rw [← hxs, ← hV, mul_assoc, V.mul_inv, mul_one]
  obtain ⟨h₀, hh₀⟩ := hhR
  refine ⟨a' * r' * h₀, ?_⟩
  rw [map_mul, map_mul, hh₀, hx, mul_assoc (ρ a'), mul_assoc (ρ a')]
  congr 1
  calc ρ r' * h = ρ r' * h * ρ s * ↑V⁻¹ := by rw [← hV, mul_assoc _ (↑V : S), V.mul_inv, mul_one]
    _ = h * ↑V⁻¹ := by rw [← h1]
    _ = ↑V⁻¹ * h := hc _

end Core

/-! ### Steps 1, 2, 4 -/

section Order

variable {R : Type v} {Q : Type w} [Ring R] [Ring Q] [IsSemiprimaryRing Q] {ι : R →+* Q}

local notation "π" => Ideal.Quotient.mk (Ring.jacobson Q)

omit [IsSemiprimaryRing Q] in
/-- A nonzero element of a simple left ideal `S` generates it, so `Q x₀` is simple. -/
theorem isSimpleModule_span_of_mem {S : Ideal Q} (hS : IsSimpleModule Q S) {x₀ : Q}
    (hx₀S : x₀ ∈ S) (hx₀ : x₀ ≠ 0) : IsSimpleModule Q (Submodule.span Q {x₀}) := by
  have hle : Submodule.span Q {x₀} ≤ S := (Submodule.span_singleton_le_iff_mem _ _).mpr hx₀S
  have heq : Submodule.span Q {x₀} = S := by
    refine le_antisymm hle fun y hy => ?_
    obtain ⟨q, hq⟩ := IsSimpleModule.toSpanSingleton_surjective Q
      (show (⟨x₀, hx₀S⟩ : S) ≠ 0 from fun h => hx₀ (congrArg Subtype.val h)) ⟨y, hy⟩
    rw [LinearMap.toSpanSingleton_apply] at hq
    have : y = q • x₀ := (congrArg Subtype.val hq).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x₀)
  rw [heq]
  exact hS

omit [IsSemiprimaryRing Q] in
/-- If the simple left ideal `S ∋ x₀ ≠ 0` is isomorphic to the top of `e`, then `e Q x₀ ≠ 0`. -/
theorem exists_mul_mul_ne_zero_of_nonempty_linearEquiv {e : Q} (he : IsIdempotentElem e)
    (hmax : (topKernel Q e).IsMaximal) {S : Ideal Q} (hS : IsSimpleModule Q S)
    (hσ : Nonempty ((Q ⧸ topKernel Q e) ≃ₗ[Q] S)) {x₀ : Q} (hx₀S : x₀ ∈ S) (hx₀ : x₀ ≠ 0) :
    ∃ q, e * (q * x₀) ≠ 0 := by
  obtain ⟨φ⟩ := hσ
  have h1e : (Submodule.Quotient.mk 1 : Q ⧸ topKernel Q e) = Submodule.Quotient.mk e := by
    rw [Submodule.Quotient.eq, mem_topKernel, sub_mul, one_mul, he.eq, sub_self]
    exact Submodule.zero_mem _
  have hy0 : φ (Submodule.Quotient.mk 1) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact fun h => hmax.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hey : e • φ (Submodule.Quotient.mk 1) = φ (Submodule.Quotient.mk 1) := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← h1e]
  obtain ⟨q, hq⟩ := IsSimpleModule.toSpanSingleton_surjective Q
    (show (⟨x₀, hx₀S⟩ : S) ≠ 0 from fun h => hx₀ (congrArg Subtype.val h))
    (φ (Submodule.Quotient.mk 1))
  rw [LinearMap.toSpanSingleton_apply] at hq
  refine ⟨q, fun h => hy0 (Subtype.ext ?_)⟩
  have := congrArg Subtype.val hey
  rw [← hq] at this
  simp only [Submodule.coe_smul, smul_eq_mul] at this
  rw [← hq, Submodule.coe_smul, smul_eq_mul, ← this, h, Submodule.coe_zero]

omit [IsSemiprimaryRing Q] in
/-- `J` annihilates the simple module `Q x₀`. -/
theorem mul_mul_eq_zero_of_mem_jacobson {x₀ : Q}
    (hW : IsSimpleModule Q (Submodule.span Q {x₀})) {j : Q} (hj : j ∈ Ring.jacobson Q) (q : Q) :
    j * (q * x₀) = 0 := by
  have hmem := Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator (R := Q) (M := Submodule.span Q {x₀}) hj)
    ⟨q * x₀, Submodule.smul_mem _ q (Submodule.mem_span_singleton_self x₀)⟩
  exact congrArg Subtype.val hmem

/-- **Step 1.**  Some `g` has `g x₀ = x₀` and `b g ∈ J` whenever `b x₀ = 0` (`ḡ` spans a
complement of `ann(x₀)‾` in the semisimple ring `Q̄`). -/
theorem exists_mul_eq_self_forall_mul_mem_jacobson (x₀ : Q) :
    ∃ g : Q, g * x₀ = x₀ ∧ ∀ b : Q, b * x₀ = 0 → b * g ∈ Ring.jacobson Q := by
  let m : Submodule (Q ⧸ Ring.jacobson Q) (Q ⧸ Ring.jacobson Q) :=
    { carrier := {y | ∃ b, π b = y ∧ b * x₀ = 0}
      add_mem' := by
        rintro _ _ ⟨b, rfl, hb⟩ ⟨b', rfl, hb'⟩
        exact ⟨b + b', map_add _ _ _, by rw [add_mul, hb, hb', add_zero]⟩
      zero_mem' := ⟨0, map_zero _, zero_mul _⟩
      smul_mem' := by
        rintro c _ ⟨b, rfl, hb⟩
        obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨c' * b, map_mul _ _ _, by rw [mul_assoc, hb, mul_zero]⟩ }
  obtain ⟨C, hC⟩ := exists_isCompl m
  obtain ⟨_, ⟨b₁, rfl, hb₁⟩, γ, hγC, h1⟩ :=
    Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top : (1 : Q ⧸ Ring.jacobson Q) ∈ m ⊔ C)
  refine ⟨1 - b₁, by rw [sub_mul, one_mul, hb₁, sub_zero], fun b hb => ?_⟩
  have hγ : π (1 - b₁) = γ := by rw [map_sub, map_one, ← h1, add_sub_cancel_left]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hγ]
  have hmC : π b * γ ∈ m ⊓ C := by
    refine ⟨?_, C.smul_mem (π b) hγC⟩
    have : π b * γ = π b - π (b * b₁) := by rw [← hγ, map_mul, map_sub, map_one, mul_sub, mul_one]
    rw [this]
    exact m.sub_mem ⟨b, rfl, hb⟩ ⟨b * b₁, rfl, by rw [mul_assoc, hb₁, mul_zero]⟩
  rw [hC.inf_eq_bot] at hmC
  exact hmC

/-- **The order lemma (D).**  For a two-sided order `ι : R → Q` in a semiprimary ring and `x₀`
with `Q x₀` a simple `Q`-module and `R x₀` a simple `R`-module, there is an idempotent `ε ∈ R`
with `Q ι(ε) ⊆ ι(R)`, `ι(ε) Q ⊆ ι(R)`, `ι(ε)` central modulo `J`, and `ι(ε)` the identity on
`Q x₀`. -/
theorem exists_idem_of_simple (hι : IsOrder ι) {x₀ : Q}
    (hW : IsSimpleModule Q (Submodule.span Q {x₀}))
    (hX : ∀ r : R, ι r * x₀ ≠ 0 → ∃ r' : R, ι r' * (ι r * x₀) = x₀) :
    ∃ ε : R, IsIdempotentElem ε ∧ (∀ q, q * ι ε ∈ Set.range ι) ∧ (∀ q, ι ε * q ∈ Set.range ι) ∧
      (∀ q, ι ε * q - q * ι ε ∈ Ring.jacobson Q) ∧ ∀ q, ι ε * (q * x₀) = q * x₀ := by
  set ρ : R →+* Q ⧸ Ring.jacobson Q := (Ideal.Quotient.mk (Ring.jacobson Q)).comp ι with hρ
  have hρapp : ∀ r, ρ r = π (ι r) := fun _ => rfl
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl
    have := IsSimpleModule.nontrivial Q (Submodule.span Q {(0 : Q)})
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at this
    exact not_nontrivial _ this
  have hJx : ∀ j ∈ Ring.jacobson Q, j * x₀ = 0 := fun j hj => by
    simpa using mul_mul_eq_zero_of_mem_jacobson hW hj 1
  obtain ⟨g, hgx, hg⟩ := exists_mul_eq_self_forall_mul_mem_jacobson x₀
  -- `ρ r * ḡ = 0 ↔ ι r * x₀ = 0`
  have hzero : ∀ b : Q, π b * π g = 0 ↔ b * x₀ = 0 := fun b => by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun h => ?_, hg b⟩
    rw [← hgx, ← mul_assoc]
    exact hJx _ h
  have hγ : ∀ r : R, ρ r * π g ≠ 0 → ∃ r' : R, ρ r' * (ρ r * π g) = π g := by
    intro r hr
    rw [hρapp, Ne, hzero] at hr
    obtain ⟨r', hr'⟩ := hX r hr
    refine ⟨r', ?_⟩
    have : (ι r' * ι r - 1) * x₀ = 0 := by rw [sub_mul, one_mul, mul_assoc, hr', sub_self]
    rw [← hzero, map_sub, map_one, sub_mul, one_mul, sub_eq_zero, map_mul] at this
    rw [hρapp, hρapp, ← mul_assoc, this]
  have hγ0 : π g ≠ 0 := by
    rw [Ne, ← one_mul (π g), ← map_one π, hzero, one_mul]; exact hx₀
  have hright : ∀ q : Q ⧸ Ring.jacobson Q, ∃ a s : R, IsUnit (ρ s) ∧ q * ρ s = ρ a := by
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, s, hs, h⟩ := hι.right q
    exact ⟨a, s, hs.map π, by rw [hρapp, hρapp, ← map_mul, h]⟩
  have hleft : ∀ q : Q ⧸ Ring.jacobson Q, ∃ a s : R, IsUnit (ρ s) ∧ ρ s * q = ρ a := by
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, s, hs, h⟩ := hι.left q
    exact ⟨a, s, hs.map π, by rw [hρapp, hρapp, ← map_mul, h]⟩
  have hγR : π g ∈ Set.range ρ := by
    obtain ⟨y, t, ht, hty⟩ := hι.left g
    have ht0 : ρ t * π g ≠ 0 := by
      rw [hρapp, Ne, hzero]
      intro h
      obtain ⟨w, hw⟩ := ht
      apply hx₀
      rw [← one_mul x₀, ← w.inv_mul, mul_assoc, hw, h, mul_zero]
    obtain ⟨r', hr'⟩ := hγ t ht0
    exact ⟨r' * y, by rw [map_mul, hρapp y, ← hty, map_mul, ← hρapp t]; exact hr'⟩
  obtain ⟨h, hh, hc, hgh, hhR, hQh⟩ := exists_central_idem_core hright hleft hγR hγ0 hγ
  -- lift `h` to an idempotent of `R`
  have hker : ∀ x ∈ RingHom.ker ρ, IsNilpotent x := by
    intro x hx
    rw [RingHom.mem_ker, hρapp, Ideal.Quotient.eq_zero_iff_mem] at hx
    obtain ⟨k, hk⟩ := isNilpotent_of_mem_jacobson hx
    exact ⟨k, hι.inj (by rw [map_pow, hk, map_zero])⟩
  obtain ⟨ε, hε, hεh⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent ρ hker h
    (RingHom.mem_range.mpr (by obtain ⟨r, hr⟩ := hhR; exact ⟨r, hr⟩)) hh
  rw [hρapp] at hεh
  have hN : IsNilpotent (Ring.jacobson Q) := IsSemiprimaryRing.isNilpotent
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  · refine mul_mem_range_of_forall_sub_mem hι.right _ hN hε fun q => ?_
    obtain ⟨r, hr⟩ := hQh (π q)
    exact ⟨r, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hεh, ← hr, hρapp,
      sub_self]⟩
  · refine mul_mem_range_of_forall_sub_mem' hι.left _ hN hε fun q => ?_
    obtain ⟨r, hr⟩ := hQh (π q)
    exact ⟨r, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hεh, hc, ← hr, hρapp,
      sub_self]⟩
  · intro q
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hεh, hc, sub_self]
  · intro q
    have hmem : ι ε * q * g - q * g ∈ Ring.jacobson Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_mul, hεh, hc,
        mul_assoc, hc (π g), hgh, sub_self]
    have := hJx _ hmem
    rw [sub_mul, sub_eq_zero] at this
    calc ι ε * (q * x₀) = ι ε * q * g * x₀ := by rw [mul_assoc (ι ε * q), hgx, mul_assoc]
      _ = q * g * x₀ := this
      _ = q * x₀ := by rw [mul_assoc, hgx]

/-- **Corollary of D.**  If `e` is an idempotent with simple top and `e Q x₀ ≠ 0`, then
`Q e Q ⊆ ι(R)`. -/
theorem forall_mul_mem_range_of_simple (hι : IsOrder ι) {x₀ : Q}
    (hW : IsSimpleModule Q (Submodule.span Q {x₀}))
    (hX : ∀ r : R, ι r * x₀ ≠ 0 → ∃ r' : R, ι r' * (ι r * x₀) = x₀) {e : Q}
    (he : IsIdempotentElem e) (hmax : (topKernel Q e).IsMaximal) (hex : ∃ q, e * (q * x₀) ≠ 0) :
    ∀ p q, p * e * q ∈ Set.range ι := by
  obtain ⟨ε, hε, hQε, hεQ, hcen, hact⟩ := exists_idem_of_simple hι hW hX
  have hc : ∀ x, π (ι ε) * x = x * π (ι ε) := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hcen x
  have hεε : ι ε * ι ε = ι ε := by rw [← map_mul, hε.eq]
  rcases mk_mul_eq_zero_or_eq hmax hc (by rw [IsIdempotentElem, ← map_mul, hεε]) with h0 | h1
  · exfalso
    obtain ⟨q, hq⟩ := hex
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h0
    apply hq
    rw [← hact q, ← mul_assoc]
    exact mul_mul_eq_zero_of_mem_jacobson hW h0 q
  · have hA : ∀ p q, p * ι ε * q ∈ Set.range ι := fun p q => by
      obtain ⟨a, ha⟩ := hQε p
      obtain ⟨b, hb⟩ := hεQ q
      exact ⟨a * b, by rw [map_mul, ha, hb, ← mul_assoc, mul_assoc p, hεε]⟩
    have hmem : e ∈ TwoSidedIdeal.span {ι ε} := by
      refine mem_of_isIdempotentElem_of_sub_mem_jacobson he (i := 1 * ι ε * e)
        (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
          (TwoSidedIdeal.subset_span rfl))) ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, one_mul, map_mul, hc, h1, sub_self]
    exact forall_mul_mem_range_of_mem_span hA hmem

end Order

end QF101343

end DartLean
