module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_97.PuninskiSocle
public import DartLean.Slop.Injectivity.PruferPadicDuality

/-! # `R_97` is simple-injective on both sides

Simple-injectivity of `R_97` on both sides.
-/

@[expose] public section

namespace DartLean

open Triangular MulOpposite R_97 IdealHomExtension

namespace R_97

theorem two_smul_r69_smul_gen_one (a : R_69) : (2 : R_69) • a • Zpinf.gen 1 = 0 := by
  rw [smul_smul, mul_comm, ← smul_smul,
    Zpinf.smul_gen_one_eq_zero_of_two_dvd (dvd_refl (2 : R_69)), smul_zero]

theorem two_smul_padic_smul_gen_one (b : ℤ_[2]) : (2 : ℤ_[2]) • b • Zpinf.gen 1 = 0 := by
  rw [smul_comm, Zpinf.two_smul_gen_one, smul_zero]

/-- A map of `ℤ(2^∞)` into its `2`-torsion is zero on the elements divisible by `2`;
divisibility then forces the scalar `h` to be `0`. -/
theorem eq_zero_of_smul_two_torsion {h : ℤ_[2]} (hh : ∀ n : Zpinf, (2 : ℤ_[2]) • h • n = 0) :
    h = 0 := by
  refine Zpinf.eq_zero_of_forall_smul_eq_zero fun n => ?_
  obtain ⟨n', rfl⟩ := Zpinf.exists_smul_eq (two_ne_zero : (2 : ℤ_[2]) ≠ 0) n
  rw [smul_comm]; exact hh n'

end R_97

open R_97

/-- **`R_97` is left simple-injective** (`PROP_000107`, left).  A map `f : T → R` from a left
ideal with simple image lands in the unique minimal left ideal `[[0, N₁], [0, 0]]`, so
`f(x) = f(e₁₁ x)`; on the first row `U = {(a, n) : [[a, n], [0, 0]] ∈ T} ⊆ ℤ_(2) ⊕ ℤ(2^∞)` it is a
`ℤ_(2)`-linear map into `ℤ(2^∞)`, which extends (injectivity of `ℤ(2^∞)`) to
`(a, n) ↦ a n₀ + h n` with `h ∈ End(ℤ(2^∞)) = ℤ₂`.  Hence `f` is right multiplication by
`[[0, n₀], [0, h]]`; and `h = 0` as soon as `T` has a nonzero `(2,2)` entry, since then
`U ⊇ 0 ⊕ ℤ(2^∞)` and `h` maps the divisible group into its `2`-torsion. -/
@[dart_ring_property]
theorem P_107_left_R_97 : P_107.left R_97 := by
  intro T f hs
  rw [isSimpleModule_iff_isAtom] at hs
  have hrange := eq_span_t_of_isAtom_left hs
  have hval : ∀ x : T, ∃ m : Zpinf, f x = M 0 0 m ∧ (2 : R_69) • m = 0 := fun x => by
    have hx : f x ∈ Ideal.span {M 0 0 (Zpinf.gen 1)} := hrange ▸ LinearMap.mem_range_self f x
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨entA r • Zpinf.gen 1, ?_, two_smul_r69_smul_gen_one _⟩
    rw [← hr, eq_M r, M_mul_M]; simp
  -- the first row of `T`
  let U : Submodule R_69 (R_69 × Zpinf) :=
    { carrier := {u | M u.1 0 u.2 ∈ T}
      add_mem' := fun {u v} hu hv => by
        have := T.add_mem hu hv
        rw [M_add_M, add_zero] at this
        exact this
      zero_mem' := by simp
      smul_mem' := fun c u hu => by
        have := T.mul_mem_left (M c 0 0) hu
        rw [M_mul_M, mul_zero, smul_zero, add_zero] at this
        exact this }
  have hU : ∀ u, u ∈ U ↔ M u.1 0 u.2 ∈ T := fun u => Iff.rfl
  let φ : U →ₗ[R_69] Zpinf :=
    { toFun := fun u => entN (f ⟨M u.val.1 0 u.val.2, u.property⟩)
      map_add' := fun u v => by
        rw [← entN_add97, ← map_add]
        congr 2
        apply Subtype.ext
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, M_add_M, add_zero]
      map_smul' := fun c u => by
        have hsm : (⟨M (c • u).val.1 0 (c • u).val.2, (c • u).property⟩ : T) =
            M c 0 0 • (⟨M u.val.1 0 u.val.2, u.property⟩ : T) := by
          apply Subtype.ext
          simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, M_mul_M]
          simp
        rw [hsm, map_smul, smul_eq_mul, entN_mul97, RingHom.id_apply]
        simp }
  obtain ⟨Φ, hΦ⟩ := Zpinf.exists_extend_r69 U φ
  obtain ⟨n₀, h, hnh⟩ := Zpinf.r69Hom_eq Φ
  have hφ : ∀ (a : R_69) (n : Zpinf) (hu : M a 0 n ∈ T),
      entN (f ⟨M a 0 n, hu⟩) = a • n₀ + h • n := fun a n hu => by
    rw [← hnh]
    exact (hΦ ⟨(a, n), hu⟩).symm
  -- the `(2,2)` entries of `T` kill `h`
  have hbh : ∀ x ∈ T, entB x * h = 0 := fun x hx => by
    by_cases hb : entB x = 0
    · rw [hb, zero_mul]
    rw [mul_eq_zero]
    right
    refine eq_zero_of_smul_two_torsion fun n => ?_
    obtain ⟨m, hm⟩ := Zpinf.exists_smul_eq hb n
    have hn : M 0 0 n ∈ T := by
      have := T.mul_mem_left (M 0 0 m) hx
      rw [eq_M x, M_mul_M, hm, zero_mul, zero_mul, zero_smul, zero_add] at this
      exact this
    obtain ⟨v, hv, hv2⟩ := hval ⟨M 0 0 n, hn⟩
    have := hφ 0 n hn
    rw [hv, entN_M, zero_smul, zero_add] at this
    rw [← this]
    rw [← map_ofNat R_69ToPadic 2, ← Zpinf.r69_smul_def]
    exact hv2
  refine ⟨LinearMap.toSpanSingleton R_97 R_97 (M 0 h n₀), fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  obtain ⟨a, b, n, rfl⟩ := exists_M x
  have h1 : M a 0 n ∈ T := by
    have := T.mul_mem_left (M 1 0 0) hx
    rw [M_mul_M] at this
    simpa using this
  have h2 : M 0 b 0 ∈ T := by
    have := T.mul_mem_left (M 0 1 0) hx
    rw [M_mul_M] at this
    simpa using this
  have hsplit : (⟨M a b n, hx⟩ : T) = ⟨M a 0 n, h1⟩ + ⟨M 0 b 0, h2⟩ := by
    apply Subtype.ext
    simp [M_add_M]
  have he2 : (⟨M 0 b 0, h2⟩ : T) = M 0 1 0 • (⟨M a b n, hx⟩ : T) := by
    apply Subtype.ext
    simp only [SetLike.val_smul, smul_eq_mul, M_mul_M]
    simp
  have hf2 : f ⟨M 0 b 0, h2⟩ = 0 := by
    rw [he2, map_smul, smul_eq_mul]
    obtain ⟨v, hv, -⟩ := hval ⟨M a b n, hx⟩
    rw [hv, M_mul_M]; simp
  rw [hsplit, map_add, hf2, add_zero]
  obtain ⟨v, hv, -⟩ := hval ⟨M a 0 n, h1⟩
  have hφ' := hφ a n h1
  rw [hv, entN_M] at hφ'
  rw [hv, hφ', M_mul_M, mul_zero]
  have := hbh _ hx
  rw [entB_M] at this
  rw [this]

/-- **`R_97` is right simple-injective** (`PROP_000107`, right).  A map `f : T → R` from a right
ideal with simple image lands in the unique minimal right ideal `[[0, N₁], [0, 0]]`, so
`f(x) = f(x e₂₂)`; on the second column `Z = {(n, b) : [[0, n], [0, b]] ∈ T} ⊆ ℤ(2^∞) ⊕ ℤ₂` it is a
`ℤ₂`-linear map into `ℤ(2^∞)`, which extends (injectivity of `ℤ(2^∞)` over `ℤ₂`) to
`(n, b) ↦ β n + b n₀`.  The scalar `β ∈ ℤ₂` must be replaced by an element `c₁ ∈ ℤ_(2)`: either
`ℤ(2^∞) ⊕ 0 ⊆ Z`, and then `β = 0` (it maps the divisible group into its `2`-torsion), or the
`ℤ(2^∞)`-coordinates of `Z` are bounded, `T` has zero `(1,1)` entries, and an integer
approximation of `β` does the job.  Then `f` is left multiplication by `[[c₁, n₀], [0, 0]]`. -/
@[dart_ring_property]
theorem P_107_right_R_97 : P_107.right R_97 := by
  intro T f hs
  rw [isSimpleModule_iff_isAtom] at hs
  have hrange := eq_span_t_of_isAtom_right hs
  have hval : ∀ x : T, ∃ m : Zpinf, f x = op (M 0 0 m) ∧ (2 : ℤ_[2]) • m = 0 := fun x => by
    have hx : f x ∈ Ideal.span {op (M 0 0 (Zpinf.gen 1))} :=
      hrange ▸ LinearMap.mem_range_self f x
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨entB r.unop • Zpinf.gen 1, ?_, two_smul_padic_smul_gen_one _⟩
    rw [← hr, ← op_unop r, ← op_mul, eq_M r.unop, M_mul_M]; simp
  have hmulop : ∀ (x : R_97) (y : R_97ᵐᵒᵖ), op x * y = op (y.unop * x) := fun x y => by
    rw [← op_unop y, ← op_mul, unop_op]
  -- the second column of `T`
  let Z : Submodule ℤ_[2] (Zpinf × ℤ_[2]) :=
    { carrier := {z | op (M 0 z.2 z.1) ∈ T}
      add_mem' := fun {u v} hu hv => by
        have := T.add_mem hu hv
        rw [← op_add, M_add_M, add_zero] at this
        exact this
      zero_mem' := by simp
      smul_mem' := fun c u hu => by
        have := T.mul_mem_left (op (M 0 c 0)) hu
        rw [hmulop, unop_op, M_mul_M, mul_zero, smul_zero, zero_add, mul_comm] at this
        exact this }
  let ψ : Z →ₗ[ℤ_[2]] Zpinf :=
    { toFun := fun z => entN (f ⟨op (M 0 z.val.2 z.val.1), z.property⟩).unop
      map_add' := fun u v => by
        rw [← entN_add97, ← unop_add, ← map_add]
        congr 3
        apply Subtype.ext
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, ← op_add, M_add_M, add_zero]
      map_smul' := fun c u => by
        have hsm : (⟨op (M 0 (c • u).val.2 (c • u).val.1), (c • u).property⟩ : T) =
            op (M 0 c 0) • (⟨op (M 0 u.val.2 u.val.1), u.property⟩ : T) := by
          apply Subtype.ext
          simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hmulop,
            unop_op, M_mul_M]
          simp [mul_comm]
        change entN (f _).unop = _
        rw [hsm, map_smul, smul_eq_mul, hmulop, unop_op, entN_mul97, RingHom.id_apply]
        simp }
  obtain ⟨Ψ, hΨ⟩ := Zpinf.exists_extend_padic Z ψ
  obtain ⟨β, n₀, hβn⟩ := Zpinf.padicHom_eq Ψ
  have hψ : ∀ (n : Zpinf) (b : ℤ_[2]) (hz : op (M 0 b n) ∈ T),
      entN (f ⟨op (M 0 b n), hz⟩).unop = β • n + b • n₀ := fun n b hz => by
    rw [← hβn]
    exact (hΨ ⟨(n, b), hz⟩).symm
  -- an element `c₁ ∈ ℤ_(2)` acting on `Z` like `β`, and killing the `(1,1)` entries of `T`
  obtain ⟨c₁, hc₁Z, hc₁T⟩ : ∃ c₁ : R_69, (∀ n b, op (M 0 b n) ∈ T → c₁ • n = β • n) ∧
      ∀ x ∈ T, c₁ * entA x.unop = 0 := by
    rcases Zpinf.top_or_bounded Z with hK | ⟨J, hJ⟩
    · have hβ : β = 0 := by
        refine eq_zero_of_smul_two_torsion fun n => ?_
        obtain ⟨v, hv, hv2⟩ := hval ⟨op (M 0 0 n), hK n⟩
        have := hψ n 0 (hK n)
        rw [hv, unop_op, entN_M, zero_smul, add_zero] at this
        rw [← this]; exact hv2
      exact ⟨0, fun n b _ => by rw [hβ, zero_smul, zero_smul], fun x _ => zero_mul _⟩
    · obtain ⟨m, hm⟩ := Zpinf.exists_int_smul_eq_of_bounded β J
      refine ⟨(m : R_69), fun n b hz => ?_, fun x hx => ?_⟩
      · rw [Zpinf.r69_smul_def, map_intCast]
        exact hm n (hJ (n, b) hz)
      · rw [mul_eq_zero]
        right
        by_contra ha
        obtain ⟨m', hm'⟩ := Zpinf.exists_r69_smul_eq ha (Zpinf.gen (J + 1))
        have hz : op (M 0 0 (Zpinf.gen (J + 1))) ∈ T := by
          have := T.mul_mem_left (op (M 0 0 m')) hx
          rw [hmulop, eq_M x.unop, M_mul_M, hm', mul_zero, mul_zero, zero_smul, add_zero] at this
          exact this
        exact two_pow_smul_gen_succ_ne_zero J (hJ (Zpinf.gen (J + 1), 0) hz)
  refine ⟨LinearMap.toSpanSingleton R_97ᵐᵒᵖ R_97ᵐᵒᵖ (op (M c₁ 0 n₀)), fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  obtain ⟨a, b, n, hxe⟩ := exists_M x.unop
  have hxop : x = op (M a b n) := by rw [← hxe, op_unop]
  subst hxop
  have h1 : op (M 0 b n) ∈ T := by
    have := T.mul_mem_left (op (M 0 1 0)) hx
    rw [hmulop, unop_op, M_mul_M] at this
    simpa using this
  have h2 : op (M a 0 0) ∈ T := by
    have := T.mul_mem_left (op (M 1 0 0)) hx
    rw [hmulop, unop_op, M_mul_M] at this
    simpa using this
  have hsplit : (⟨op (M a b n), hx⟩ : T) = ⟨op (M 0 b n), h1⟩ + ⟨op (M a 0 0), h2⟩ := by
    apply Subtype.ext
    simp [← op_add, M_add_M]
  have he1 : (⟨op (M a 0 0), h2⟩ : T) = op (M 1 0 0) • (⟨op (M a b n), hx⟩ : T) := by
    apply Subtype.ext
    simp only [SetLike.val_smul, smul_eq_mul, hmulop, unop_op, M_mul_M]
    simp
  have hf2 : f ⟨op (M a 0 0), h2⟩ = 0 := by
    rw [he1, map_smul, smul_eq_mul, hmulop]
    obtain ⟨v, hv, -⟩ := hval ⟨op (M a b n), hx⟩
    rw [hv, unop_op, M_mul_M]; simp
  rw [hsplit, map_add, hf2, add_zero]
  obtain ⟨v, hv, -⟩ := hval ⟨op (M 0 b n), h1⟩
  have hψ' := hψ n b h1
  rw [hv, unop_op, entN_M] at hψ'
  rw [hv, hψ', hmulop, unop_op, M_mul_M, zero_mul, ← hc₁Z n b h1]
  have := hc₁T _ hx
  rw [unop_op, entA_M] at this
  rw [this]

end DartLean
