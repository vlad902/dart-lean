module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Tactic.LinearCombination
public import DartLean.Slop.Rings.R_188.Def
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `RING_000188` is **not** primitive (`PROP_000074`, left and right)

This is Domanov's theorem (O. I. Domanov, *A prime but not primitive regular ring*, Uspekhi
Mat. Nauk **32** (1977), no. 6(198), 219–220), whose two-page proof we follow, transcribed to
**left** modules.

Suppose `M` is a faithful simple left `ℚG`-module and `0 ≠ m ∈ M`.

1. (`R_188.P74.exists_smul_eq_self`) For every nonzero two-sided ideal `I` there is `x ∈ I` with
   `x m = m` (otherwise `I m = 0`, so `I M = I ℚG m = 0`, contradicting faithfulness).
2. For an idempotent `e = eAt 0 ∈ ℚA`, the set `I = {x | ∃ F finite, c_F x = 0}` with
   `c_F = ∏_{k ∈ F} (1 - eAt k)` is a two-sided ideal containing `e` (conjugating by `g ∈ G` moves
   `eAt k` to `eAt (g k)`, `R_188.P74.single_mul_ιA`).  So some `c_F` kills `m`.
3. `𝔍 = {y ∈ ℚA | y m = 0}` is a proper ideal of the commutative ring `ℚA`; take a maximal
   `𝔐 ⊇ 𝔍`.  The pullbacks `Q_λ` of `𝔐` to the fixed countable ring `ℚ[⨁_ℕ ℤ/2]` along
   `a_i ↦ a_{iλ}` are ideals of a countable ring, of which there are at most `𝔠`; as `|Λ| > 𝔠`
   there are `μ ≠ ν` with `Q_μ = Q_ν` (`R_188.P74.exists_pair`).
4. With `eAt k = ¼(1 - a_{kμ})(1 + a_{kν})`: `c_F ∈ 𝔐` and `𝔐` prime give `1 - eAt k ∈ 𝔐`, so
   `eAt k ∉ 𝔐`, so `1 - a_{kμ} ∉ 𝔐`; maximality and `a² = 1` give `1 + a_{kμ} ∈ 𝔐`, hence
   `1 + a_{kν} ∈ 𝔐` (as `Q_μ = Q_ν`), hence `eAt k ∈ 𝔐` — a contradiction.

Right primitivity is excluded by the involution `g ↦ g⁻¹` (`R_188.P74.antiAutomorphic`). -/

namespace R_188.P74

open R_188

universe u

/-! ## Step 1: an abstract lemma on faithful simple modules -/

theorem exists_smul_eq_self {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] [FaithfulSMul R M] {m : M} (hm : m ≠ 0) (I : Ideal R)
    (hright : ∀ x ∈ I, ∀ r, x * r ∈ I) {e : R} (he : e ∈ I) (he0 : e ≠ 0) :
    ∃ x ∈ I, x • m = m := by
  let N : Submodule R M := Submodule.map (LinearMap.toSpanSingleton R M m) I
  rcases eq_bot_or_eq_top N with hN | hN
  · exfalso
    apply he0
    have hz : ∀ x ∈ I, x • m = 0 := fun x hx => by
      have : x • m ∈ N := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hN] at this
      simpa using this
    apply eq_of_smul_eq_smul (α := M)
    intro m'
    have hm' : m' ∈ Submodule.span R {m} := by
      rw [IsSimpleModule.span_singleton_eq_top R hm]; trivial
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm'
    rw [smul_smul, hz _ (hright e he r), zero_smul]
  · have : m ∈ N := by rw [hN]; trivial
    obtain ⟨x, hx, hxm⟩ := Submodule.mem_map.mp this
    exact ⟨x, hx, hxm⟩

/-! ## The group algebra `ℚA` inside `ℚG` -/

variable (prm : R_188.Param.{u})

/-- `ℚA`. -/
abbrev KA : Type u := MonoidAlgebra ℚ (Multiplicative (R_188.A prm))

/-- `ℚA ↪ ℚG`. -/
noncomputable def ιA : KA prm →+* MonoidAlgebra ℚ (R_188.G prm) :=
  MonoidAlgebra.mapDomainRingHom ℚ SemidirectProduct.inl

theorem ιA_injective : Function.Injective (ιA prm) :=
  MonoidAlgebra.mapDomain_injective SemidirectProduct.inl_injective

/-- `φ_h` on `ℚA`. -/
noncomputable def Φ (h : R_188.H) : KA prm →+* KA prm :=
  MonoidAlgebra.mapDomainRingHom ℚ (R_188.phi prm h).toMonoidHom

/-- `a_{iλ} ∈ ℚA`. -/
noncomputable def u (i : ℕ) (l : R_188.Lam prm) : KA prm := MonoidAlgebra.single (R_188.a prm i l) 1

/-- The scalar `¼`. -/
noncomputable def q : KA prm := MonoidAlgebra.single 1 (1 / 4 : ℚ)

/-- `eAt k = ¼ (1 - a_{kμ}) (1 + a_{kν})`. -/
noncomputable def eAt (μ ν : R_188.Lam prm) (k : ℕ) : KA prm :=
  q prm * ((1 - u prm k μ) * (1 + u prm k ν))

theorem u_mul_self (i : ℕ) (l : R_188.Lam prm) : u prm i l * u prm i l = 1 := by
  rw [u, MonoidAlgebra.single_mul_single, R_188.a_mul_self, one_mul, MonoidAlgebra.one_def]

theorem q_mul_four : q prm * 4 = 1 := by
  rw [q, MonoidAlgebra.ofNat_def, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.one_def]
  norm_num

theorem Φ_u (h : R_188.H) (i : ℕ) (l : R_188.Lam prm) :
    Φ prm h (u prm i l) = u prm ((h : Equiv.Perm ℕ) i) l := by
  simp only [Φ, u, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  congr 1
  exact R_188.phi_a prm h i l

theorem Φ_q (h : R_188.H) : Φ prm h (q prm) = q prm := by
  simp only [Φ, q, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  congr 1

theorem Φ_eAt (μ ν : R_188.Lam prm) (h : R_188.H) (k : ℕ) :
    Φ prm h (eAt prm μ ν k) = eAt prm μ ν ((h : Equiv.Perm ℕ) k) := by
  simp only [eAt, map_mul, map_sub, map_add, map_one, Φ_u, Φ_q]

theorem eAt_idem (μ ν : R_188.Lam prm) (k : ℕ) : eAt prm μ ν k * eAt prm μ ν k = eAt prm μ ν k := by
  have hu := u_mul_self prm k μ
  have hv := u_mul_self prm k ν
  have hq := q_mul_four prm
  simp only [eAt]
  linear_combination (2 * q prm ^ 2 * (1 - u prm k μ)) * hv +
    (q prm ^ 2 * (1 + u prm k ν) ^ 2) * hu + (q prm * ((1 - u prm k μ) * (1 + u prm k ν))) * hq

theorem eAt_ne_zero {μ ν : R_188.Lam prm} (hμν : μ ≠ ν) (k : ℕ) : eAt prm μ ν k ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (fun x : KA prm => x.coeff 1) h0
  have hY : (1 - u prm k μ) * (1 + u prm k ν) =
      1 + u prm k ν - u prm k μ - u prm k μ * u prm k ν := by ring
  have hne1 : R_188.a prm k μ ≠ 1 := R_188.a_ne_one prm k μ
  have hne2 : R_188.a prm k ν ≠ 1 := R_188.a_ne_one prm k ν
  have hne3 : R_188.a prm k μ * R_188.a prm k ν ≠ 1 := by
    intro h
    have h' : R_188.a prm k μ = R_188.a prm k ν := by
      have := congrArg (· * R_188.a prm k ν) h
      simpa [mul_assoc, R_188.a_mul_self] using this
    exact hμν (congrArg Prod.snd (R_188.a_injective prm (a₁ := (k, μ)) (a₂ := (k, ν)) h'))
  simp only [eAt, q] at h1
  rw [hY, MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add] at h1
  simp only [u, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.coe_sub, Finsupp.coe_add, Pi.add_apply, Pi.sub_apply,
    Finsupp.single_apply, hne1, hne2, hne3, ite_true, ite_false] at h1
  norm_num at h1

/-- Conjugation: `g · y = φ_{h(g)}(y) · g` for `y ∈ ℚA`. -/
theorem single_mul_ιA (g : R_188.G prm) (y : KA prm) :
    MonoidAlgebra.single g (1 : ℚ) * ιA prm y =
      ιA prm (Φ prm g.right y) * MonoidAlgebra.single g (1 : ℚ) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]
  | single a r =>
    simp only [ιA, Φ, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    apply SemidirectProduct.ext
    · change g.left * R_188.phi prm g.right a = R_188.phi prm g.right a * R_188.phi prm 1 g.left
      rw [map_one, MulAut.one_apply, mul_comm]
    · change g.right * 1 = 1 * g.right
      rw [mul_one, one_mul]

/-! ## Step 2: the two-sided ideal generated by `eAt 0` -/

/-- `c_F = ∏_{k ∈ F} (1 - eAt k)`. -/
noncomputable def c (μ ν : R_188.Lam prm) (F : Finset ℕ) : KA prm :=
  ∏ k ∈ F, (1 - eAt prm μ ν k)

theorem Φ_c (μ ν : R_188.Lam prm) (h : R_188.H) (F : Finset ℕ) :
    Φ prm h (c prm μ ν F) = c prm μ ν (F.image (h : Equiv.Perm ℕ)) := by
  classical
  rw [c, c, map_prod, Finset.prod_image (fun x _ y _ hxy => (h : Equiv.Perm ℕ).injective hxy)]
  simp only [map_sub, map_one, Φ_eAt]

theorem c_sdiff (μ ν : R_188.Lam prm) {F F' : Finset ℕ} (hF : F ⊆ F') :
    c prm μ ν F' = c prm μ ν (F' \ F) * c prm μ ν F := by
  classical
  exact (Finset.prod_sdiff hF).symm

theorem mem_add_aux (μ ν : R_188.Lam prm) {x y : MonoidAlgebra ℚ (R_188.G prm)}
    (hx : ∃ F, ιA prm (c prm μ ν F) * x = 0) (hy : ∃ F, ιA prm (c prm μ ν F) * y = 0) :
    ∃ F, ιA prm (c prm μ ν F) * (x + y) = 0 := by
  classical
  obtain ⟨F, hF⟩ := hx
  obtain ⟨F', hF'⟩ := hy
  refine ⟨F ∪ F', ?_⟩
  have h1 : ιA prm (c prm μ ν (F ∪ F')) * x = 0 := by
    rw [c_sdiff prm μ ν Finset.subset_union_left, map_mul, mul_assoc, hF, mul_zero]
  have h2 : ιA prm (c prm μ ν (F ∪ F')) * y = 0 := by
    rw [c_sdiff prm μ ν Finset.subset_union_right, map_mul, mul_assoc, hF', mul_zero]
  rw [mul_add, h1, h2, add_zero]

/-- The left ideal `{x | ∃ F, c_F x = 0}` (it is also a right ideal, `I_mul_right`). -/
noncomputable def I (μ ν : R_188.Lam prm) : Ideal (MonoidAlgebra ℚ (R_188.G prm)) where
  carrier := {x | ∃ F, ιA prm (c prm μ ν F) * x = 0}
  add_mem' hx hy := mem_add_aux prm μ ν hx hy
  zero_mem' := ⟨∅, mul_zero _⟩
  smul_mem' r x hx := by
    classical
    obtain ⟨F, hF⟩ := hx
    change ∃ F, ιA prm (c prm μ ν F) * (r * x) = 0
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨∅, by rw [zero_mul, mul_zero]⟩
    | add r s hr hs => rw [add_mul]; exact mem_add_aux prm μ ν hr hs
    | single g a =>
      refine ⟨F.image (g.right : Equiv.Perm ℕ), ?_⟩
      have hs : MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : ℚ) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [hs, smul_mul_assoc, mul_smul_comm, ← Φ_c, ← mul_assoc, ← single_mul_ιA, mul_assoc, hF,
        mul_zero, smul_zero]

theorem I_mul_right (μ ν : R_188.Lam prm) :
    ∀ x ∈ I prm μ ν, ∀ r, x * r ∈ I prm μ ν := by
  rintro x ⟨F, hF⟩ r
  exact ⟨F, by rw [← mul_assoc, hF, zero_mul]⟩

theorem ιA_eAt_mem_I (μ ν : R_188.Lam prm) : ιA prm (eAt prm μ ν 0) ∈ I prm μ ν := by
  refine ⟨{0}, ?_⟩
  rw [c, Finset.prod_singleton, ← map_mul, sub_mul, one_mul, eAt_idem, sub_self, map_zero]

/-! ## Step 3: the pigeonhole on ideals of a countable ring -/

/-- The fixed countable ring `ℚ[⨁_ℕ ℤ/2]`. -/
abbrev X : Type := MonoidAlgebra ℚ (Multiplicative (ℕ →₀ ZMod 2))

/-- `a_i ↦ a_{iλ}`. -/
noncomputable def ψ (l : R_188.Lam prm) : X →+* KA prm :=
  MonoidAlgebra.mapDomainRingHom ℚ
    (AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom fun i : ℕ => (i, l)))

/-- `a_i ∈ X`. -/
noncomputable def w (i : ℕ) : X := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1

theorem ψ_w (l : R_188.Lam prm) (i : ℕ) : ψ prm l (w i) = u prm i l := by
  simp only [ψ, w, u, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  congr 1
  change Multiplicative.ofAdd (Finsupp.mapDomain _ (Finsupp.single i (1 : ZMod 2))) = _
  rw [Finsupp.mapDomain_single]
  rfl

theorem countable_X : Countable X := by
  have : Countable (Multiplicative (ℕ →₀ ZMod 2)) :=
    Multiplicative.toAdd.injective.countable
  exact MonoidAlgebra.coeffEquiv.injective.countable

theorem card_ideal_X : Cardinal.mk (Ideal X) ≤ Cardinal.continuum := by
  have := countable_X
  calc Cardinal.mk (Ideal X) ≤ Cardinal.mk (Set X) :=
        Cardinal.mk_le_of_injective SetLike.coe_injective
    _ = 2 ^ Cardinal.mk X := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

theorem exists_pair (𝔐 : Ideal (KA prm)) :
    ∃ μ ν : R_188.Lam prm, μ ≠ ν ∧ 𝔐.comap (ψ prm μ) = 𝔐.comap (ψ prm ν) := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun l : R_188.Lam prm => 𝔐.comap (ψ prm l) :=
    fun μ ν h => by_contra fun hne => hcon μ ν hne h
  have h1 := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rw [Cardinal.lift_uzero] at h1
  have h2 : Cardinal.lift.{u} (Cardinal.mk (Ideal X)) ≤ Cardinal.continuum.{u} := by
    rw [← Cardinal.lift_continuum.{u, 0}]
    exact Cardinal.lift_le.mpr card_ideal_X
  exact absurd (h1.trans h2) (not_le.mpr (R_188.continuum_lt_card_Lam prm))

/-! ## Step 4: the contradiction -/

theorem not_left_primitive (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℚ (R_188.G prm)) M] [IsSimpleModule (MonoidAlgebra ℚ (R_188.G prm)) M]
    [FaithfulSMul (MonoidAlgebra ℚ (R_188.G prm)) M] : False := by
  classical
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℚ (R_188.G prm)) M
  obtain ⟨m0, hm0⟩ := exists_ne (0 : M)
  let 𝔍 : Ideal (KA prm) := Ideal.comap (ιA prm)
    (LinearMap.ker (LinearMap.toSpanSingleton (MonoidAlgebra ℚ (R_188.G prm)) M m0))
  have hmem : ∀ y, y ∈ 𝔍 ↔ ιA prm y • m0 = 0 := fun y => by
    simp [𝔍, Ideal.mem_comap]
  have hne : 𝔍 ≠ ⊤ := by
    intro h
    have : (1 : KA prm) ∈ 𝔍 := h ▸ Submodule.mem_top
    rw [hmem, map_one, one_smul] at this
    exact hm0 this
  obtain ⟨𝔐, h𝔐, h𝔍𝔐⟩ := Ideal.exists_le_maximal 𝔍 hne
  have hprime := h𝔐.isPrime
  obtain ⟨μ, ν, hμν, hQ⟩ := exists_pair prm 𝔐
  obtain ⟨x, hxI, hxm⟩ := exists_smul_eq_self hm0 (I prm μ ν) (I_mul_right prm μ ν)
    (ιA_eAt_mem_I prm μ ν)
    (fun h => eAt_ne_zero prm hμν 0 ((ιA_injective prm) (h.trans (map_zero _).symm)))
  obtain ⟨F, hF⟩ := hxI
  have hc : c prm μ ν F ∈ 𝔐 := by
    apply h𝔍𝔐
    rw [hmem, ← hxm, smul_smul, hF, zero_smul]
  rw [c, Ideal.IsPrime.prod_mem_iff] at hc
  obtain ⟨k, -, hk⟩ := hc
  have he_not : eAt prm μ ν k ∉ 𝔐 := by
    intro h
    apply h𝔐.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using 𝔐.add_mem hk h
  have h1u : 1 - u prm k μ ∉ 𝔐 := by
    intro h
    exact he_not (𝔐.mul_mem_left _ (𝔐.mul_mem_right _ h))
  obtain ⟨y, i, hi, hyi⟩ := h𝔐.exists_inv h1u
  have h1pu : 1 + u prm k μ ∈ 𝔐 := by
    have hu := u_mul_self prm k μ
    have : 1 + u prm k μ = i * (1 + u prm k μ) := by
      linear_combination (-(1 + u prm k μ)) * hyi - y * hu
    rw [this]
    exact 𝔐.mul_mem_right _ hi
  have hQμ : 1 + w k ∈ 𝔐.comap (ψ prm μ) := by
    rw [Ideal.mem_comap, map_add, map_one, ψ_w]; exact h1pu
  rw [hQ, Ideal.mem_comap, map_add, map_one, ψ_w] at hQμ
  exact he_not (𝔐.mul_mem_left _ (𝔐.mul_mem_left _ hQμ))

/-- `ℚG` is anti-automorphic, via `g ↦ g⁻¹`. -/
theorem antiAutomorphic : P_162 (R_188 prm) := by
  let := GroupAlgebraStar.starRing ℚ (R_188.G prm)
  exact ⟨starRingEquiv (R := MonoidAlgebra ℚ (R_188.G prm))⟩

end R_188.P74

/-- **`RING_000188` is not left primitive** (Domanov). -/
@[dart_ring_property]
theorem not_P_74_left_R_188 (prm : R_188.Param.{u}) : ¬ P_74.left (R_188 prm) := by
  rintro ⟨M, i1, i2, hs, hf⟩
  exact @R_188.P74.not_left_primitive prm M i1 i2 hs hf

/-- **`RING_000188` is not right primitive** (Domanov; by the involution `g ↦ g⁻¹`). -/
@[dart_ring_property]
theorem not_P_74_right_R_188 (prm : R_188.Param.{u}) : ¬ P_74.right (R_188 prm) := fun h =>
  not_P_74_left_R_188 prm
    ((RingProperty.left_iff_right_of_antiAutomorphic (R_188.P74.antiAutomorphic prm)).mpr h)

end DartLean
