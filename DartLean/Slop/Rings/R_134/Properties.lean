module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_134.Coords
public import DartLean.Slop.Polynomial.CoeffVanishTwisted
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.ChainConditions.NoetherianFiniteKernel
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Rings.R_134.Subsets
public import DartLean.Slop.FPF.FPFCharacterObstruction
public import Mathlib.RingTheory.Finiteness.Prod
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

/-! # `R_134`: ring-property facts

Proofs of `P_m` facts about `R_134` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000134` is **semicommutative** (`PROP_000032`): `uv = 0 → uxv = 0`.

From the normal form `R_134 = 𝔽₂[c] ⊕ N` with `N = 𝔽₂a ⊕ 𝔽₂b` square-zero: `uv = 0` forces
`(toPoly u)(toPoly v) = 0` in the domain `𝔽₂[X]`, so `u ∈ N` or `v ∈ N`.

* If `u ∈ N` the right action of `R` on `N` is by a scalar (`R_134.N_mul`), so
  `u x v = λ · (u v) = 0`.
* If `v ∈ N` the left action of `R` on `N` factors through the *commutative* ring `𝔽₂[c]`
  (`R_134.mul_N`), so `u x v = (toPoly x)(c) · (u v) = 0`. -/
@[dart_ring_property]
theorem P_32_R_134 : P_32 R_134 := by
  intro u v huv x
  have hpq : R_134.toPoly u * R_134.toPoly v = 0 := by rw [← map_mul, huv, map_zero]
  rcases mul_eq_zero.mp hpq with hp | hq
  · have hu : u ∈ R_134.N := R_134.mem_N_of_toPoly_eq_zero hp
    rw [R_134.N_mul hu x, mul_assoc, huv, mul_zero]
  · have hv : v ∈ R_134.N := R_134.mem_N_of_toPoly_eq_zero hq
    have h1 : u * v = R_134.evalc (R_134.toPoly u) * v := R_134.mul_N hv u
    have h2 : u * x * v = R_134.evalc (R_134.toPoly (u * x)) * v := R_134.mul_N hv (u * x)
    rw [h2, map_mul, mul_comm, map_mul, mul_assoc, ← h1, huv, mul_zero]

end

section

/-- In `RING_000134` every commutator lies in the square-zero ideal `N`, since `R/N ≅ 𝔽₂[c]` is
commutative. -/
theorem R_134_commutator_mem_N (x y : R_134) : x * y - y * x ∈ R_134.N := by
  refine R_134.mem_N_of_toPoly_eq_zero ?_
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self]

/-- `RING_000134` is a polynomial-identity ring (`PROP_000051`): `(xy - yx)² = 0`. -/
@[dart_ring_property]
theorem P_51_R_134 : P_51 R_134 :=
  P51.P_51_of_comm_sq_zero fun x y =>
    R_134.N_mul_N (R_134_commutator_mem_N x y) (R_134_commutator_mem_N x y)

end

section

namespace R_134

theorem ker_toPoly_finite : {x : R_134 | toPoly x = 0}.Finite := by
  have h : {x : R_134 | toPoly x = 0} = N := by
    ext z; exact ⟨mem_N_of_toPoly_eq_zero, toPoly_eq_zero_of_mem_N⟩
  rw [h]
  exact Set.Finite.subset (Set.toFinite _) N_subset

end R_134

/-- `RING_000134` is **left Noetherian** (`PROP_000064`).

DART's reason: *"In the exact sequence `0 → J(R) → R → R/J(R) → 0` the outside modules are
Noetherian, hence `R` is."*  Formalized as the cheaper equivalent: `toPoly : R_134 ↠ 𝔽₂[X]` is a
surjection with **finite** kernel `N = 𝔽₂a ⊕ 𝔽₂b` (four elements) onto the Noetherian ring
`𝔽₂[X]`, and `DartLean.isNoetherianRing_of_finite_ker` reflects Noetherianity across it. -/
@[dart_ring_property]
theorem P_64_left_R_134 : P_64.left R_134 :=
  isNoetherianRing_of_finite_ker R_134.toPoly R_134.toPoly_surjective
    R_134.ker_toPoly_finite inferInstance

/-- `RING_000134` is **right Noetherian** (`PROP_000064`).

The same argument as `P_64_left_R_134` on `R_134ᵐᵒᵖ` (via `RingHom.op toPoly` and
`(𝔽₂[X])ᵐᵒᵖ ≅ 𝔽₂[X]`) gives the right side. -/
@[dart_ring_property]
theorem P_64_right_R_134 : P_64.right R_134 := by
  have hop : IsNoetherianRing (Polynomial (ZMod 2))ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv _ (RingEquiv.toOpposite (Polynomial (ZMod 2)))
  refine isNoetherianRing_of_finite_ker (RingHom.op R_134.toPoly) ?_ ?_ hop
  · intro y
    obtain ⟨x, hx⟩ := R_134.toPoly_surjective y.unop
    exact ⟨MulOpposite.op x, by
      apply MulOpposite.unop_injective
      simpa using hx⟩
  · have himg : {x : R_134ᵐᵒᵖ | (RingHom.op R_134.toPoly) x = 0}
        = MulOpposite.op '' {x : R_134 | R_134.toPoly x = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, RingHom.op_apply_apply]
      constructor
      · intro hx
        exact ⟨x.unop, by simpa using congrArg MulOpposite.unop hx, MulOpposite.op_unop x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    rw [himg]
    exact R_134.ker_toPoly_finite.image _

end

section

open MulOpposite

namespace R_134

/-- `R c ∩ N = 0`: an element `r c` with `toPoly (r c) = 0` has `r ∈ N`, and `N c = 0`. -/
theorem eq_zero_of_mem_span_c_of_mem_N {y : R_134} (hyc : y ∈ Ideal.span {c}) (hyN : y ∈ N) :
    y = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyc
  have hr : toPoly r = 0 := by
    have := toPoly_eq_zero_of_mem_N hyN
    rw [map_mul, toPoly_c] at this
    exact (mul_eq_zero.mp this).resolve_right Polynomial.X_ne_zero
  rw [N_mul' (mem_N_of_toPoly_eq_zero hr), χ₀_c, map_zero, zero_mul]

/-- `c` is injective on `R_134` from the left: `c y = 0` forces `toPoly y = 0`, i.e. `y ∈ N`,
where `c` swaps the coordinates. -/
theorem eq_zero_of_c_mul_eq_zero {y : R_134} (h : c * y = 0) : y = 0 := by
  have hp : toPoly y = 0 := by
    have := congrArg toPoly h
    rw [map_mul, toPoly_c, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
  refine eq_zero_of_mem_N (mem_N_of_toPoly_eq_zero hp) ?_ ?_
  · rw [← coB_c_mul, h, map_zero]
  · rw [← coA_c_mul, h, map_zero]

theorem χ₀_eq_zero_of_a_mul_eq_zero {y : R_134} (h : a * y = 0) : χ₀ y = 0 := by
  rw [N_mul' a_mem_N] at h
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (χ₀ y) with h0 | h1
  · exact h0
  · rw [h1, map_one, one_mul] at h
    exact absurd h a_ne_zero

theorem χ₁_eq_zero_of_mul_a_eq_zero {y : R_134} (h : y * a = 0) : χ₁ y = 0 := by
  have hz : y * z = 0 := by rw [z, mul_add, mul_b_eq, h, mul_zero, add_zero]
  rw [mul_z] at hz
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (χ₁ y) with h0 | h1
  · exact h0
  · rw [h1, map_one, one_mul] at hz
    exact absurd hz z_ne_zero

end R_134

open R_134 in
/-- **`RING_000134` is not left FPF** (`PROP_000079`).  `M = R/Rc ⊕ R/N` is cyclic-by-cyclic and
faithful (`Rc ∩ N = 0`).  A functional on `R/Rc` is right multiplication by some `Y` with
`c Y = 0`, so it vanishes; one on `R/N` is right multiplication by `Y` with `a Y = 0`, so
`(toPoly Y)(0) = 0`.  Hence the character `χ₀ = (toPoly ·)(0)` kills the trace of `M`, and `M` is
not a generator. -/
@[dart_ring_property]
theorem not_P_79_left_R_134 : ¬ P_79.left R_134 := by
  intro h
  have hfaith : FaithfulSMul R_134 ((R_134 ⧸ Ideal.span {c}) × (R_134 ⧸ Nideal)) :=
    ⟨fun {r₁ r₂} hr => by
      have h1 := congrArg Prod.fst (hr (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1))
      have h2 := congrArg Prod.snd (hr (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1))
      simp only [Prod.smul_fst, Prod.smul_snd] at h1 h2
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1 h2
      exact sub_eq_zero.mp (eq_zero_of_mem_span_c_of_mem_N h1 h2)⟩
  obtain ⟨n, f, hf⟩ := h ((R_134 ⧸ Ideal.span {c}) × (R_134 ⧸ Nideal)) inferInstance hfaith
  refine not_surjective_of_character_kills_dual χ₀ (fun g m => ?_) n f hf
  obtain ⟨m₁, m₂⟩ := m
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m₁
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m₂
  set g₁ := g ∘ₗ LinearMap.inl R_134 (R_134 ⧸ Ideal.span {c}) (R_134 ⧸ Nideal)
  set g₂ := g ∘ₗ LinearMap.inr R_134 (R_134 ⧸ Ideal.span {c}) (R_134 ⧸ Nideal)
  have hsplit : g (Submodule.Quotient.mk x, Submodule.Quotient.mk y)
      = g₁ (Submodule.Quotient.mk x) + g₂ (Submodule.Quotient.mk y) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hY₁ := quotient_dual_one_ann _ g₁ (Ideal.mem_span_singleton_self c)
  have hY₂ := quotient_dual_one_ann _ g₂ (show a ∈ Nideal from a_mem_N)
  rw [hsplit, quotient_dual_apply _ g₁ x, quotient_dual_apply _ g₂ y,
    eq_zero_of_c_mul_eq_zero hY₁, mul_zero, zero_add, map_mul, χ₀_eq_zero_of_a_mul_eq_zero hY₂,
    mul_zero]

open R_134 in
/-- **`RING_000134` is not right FPF** (`PROP_000079`).  `M = R/aR` (`aR = 𝔽₂ a`) is a faithful
cyclic right module (the largest two-sided ideal inside `𝔽₂ a` is `0`, as `c a = b`).  A
functional on `M` is left multiplication by some `y` with `y a = 0`, hence `y z = 0` and
`(toPoly y)(1) = 0`; so the character `χ₁ = (toPoly ·)(1)` kills the trace of `M`. -/
@[dart_ring_property]
theorem not_P_79_right_R_134 : ¬ P_79.right R_134 := by
  intro h
  have hmemL : ∀ X ∈ (Ideal.span {op a} : Ideal R_134ᵐᵒᵖ), X.unop = 0 ∨ X.unop = a :=
    fun X hX => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hX
      rw [unop_mul, unop_op]
      exact DartLean.R_134.N_mul_eq_zero_or_self a_mem_N _
  have hfaith : FaithfulSMul R_134ᵐᵒᵖ (R_134ᵐᵒᵖ ⧸ (Ideal.span {op a} : Ideal R_134ᵐᵒᵖ)) :=
    ⟨fun {r₁ r₂} hr => by
      have hd : ∀ x : R_134ᵐᵒᵖ, (r₁ - r₂) * x ∈ (Ideal.span {op a} : Ideal R_134ᵐᵒᵖ) := by
        intro x
        have := hr (Submodule.Quotient.mk x)
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
          smul_eq_mul, smul_eq_mul, ← sub_mul] at this
        exact this
      obtain ⟨δ, hδ⟩ := op_surjective (r₁ - r₂)
      have e1 := hmemL _ (hd 1)
      rw [mul_one, ← hδ, unop_op] at e1
      have e2 := hmemL _ (hd (op c))
      rw [← hδ, ← op_mul, unop_op] at e2
      rcases e1 with h0 | ha
      · rw [← sub_eq_zero, ← hδ, h0, op_zero]
      · exfalso
        rw [ha, c_mul_a] at e2
        rcases e2 with h0 | h0
        · exact b_ne_zero h0
        · exact a_ne_b h0.symm⟩
  obtain ⟨n, f, hf⟩ := h (R_134ᵐᵒᵖ ⧸ (Ideal.span {op a} : Ideal R_134ᵐᵒᵖ)) inferInstance hfaith
  refine not_surjective_of_character_kills_dual (χ₁.fromOpposite fun _ _ => Commute.all _ _)
    (fun g m => ?_) n f hf
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hY := quotient_dual_one_ann _ g (Ideal.mem_span_singleton_self (op a))
  rw [quotient_dual_apply]
  generalize g (Submodule.Quotient.mk 1) = Y at hY ⊢
  obtain ⟨y, rfl⟩ := op_surjective Y
  obtain ⟨x, rfl⟩ := op_surjective x
  rw [← op_mul] at hY ⊢
  have hχ := χ₁_eq_zero_of_mul_a_eq_zero ((op_eq_zero_iff _).mp hY)
  change χ₁ (unop (op (y * x))) = 0
  rw [unop_op, map_mul, hχ, zero_mul]

end

section

open MulOpposite

/-! ### `RING_000134` is a left and right Ore ring (`PROP_000094`)

Write `s = f(c) + m` (`f = toPoly s`, `m ∈ N`).  A regular `s` has `f(0) = 1` (else `a s = 0`)
and `f(1) = 1` (else `s z = 0`, `z = a + b`).  Every regular element is *normal*:

* `s r = r' s` with `r' = g(c) + (s r - g(c) s)`, `g = toPoly r`: the bracket lies in
  `N = ker toPoly` and `N s = f(0) N`, so `r' s = g(c) s + (s r - g(c) s)`.
* `r s = s r''` with `r'' = g(c) + s (r s - s g(c))`: now `s` acts on `N` by a matrix
  `[[e, e'], [e', e]]` with `e + e' = f(1) = 1`, whose square is the identity in
  characteristic `2`. -/

namespace R_134

theorem mul_mul_of_χ₁_eq_one {s : R_134} (hs : χ₁ s = 1) {k : R_134} (hk : k ∈ N) :
    s * (s * k) = k := by
  have he := ea_add_eb s
  rw [hs] at he
  have hsk := mul_mem_N s hk
  refine N_ext (mul_mem_N s hsk) hk ?_ ?_
  · rw [coA_mul_of_mem_N s hsk, coA_mul_of_mem_N s hk, coB_mul_of_mem_N s hk]
    generalize ea s = e₁ at he ⊢
    generalize eb s = e₂ at he ⊢
    generalize coA k = A
    generalize coB k = B
    revert e₁ e₂ A B
    decide
  · rw [coB_mul_of_mem_N s hsk, coA_mul_of_mem_N s hk, coB_mul_of_mem_N s hk]
    generalize ea s = e₁ at he ⊢
    generalize eb s = e₂ at he ⊢
    generalize coA k = A
    generalize coB k = B
    revert e₁ e₂ A B
    decide

end R_134

open R_134 in
/-- **`RING_000134` is left Ore** (`PROP_000094`). -/
@[dart_ring_property]
theorem P_94_left_R_134 : P_94.left R_134 := by
  change Nonempty (OreLocalization.OreSet (nonZeroDivisors R_134))
  rw [OreLocalization.nonempty_oreSet_iff]
  refine ⟨fun r₁ r₂ s h => ⟨1, ?_⟩, fun r s => ?_⟩
  · have h0 : (r₁ - r₂) * s = 0 := by rw [sub_mul, h, sub_self]
    rw [sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)]
  · have hs0 : χ₀ (s : R_134) = 1 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases (χ₀ (s : R_134)) with h | h
      · exfalso
        exact a_ne_zero ((mem_nonZeroDivisors_iff.mp s.property).2 a
          (by rw [N_mul' a_mem_N, h, map_zero, zero_mul]))
      · exact h
    have hn : (s : R_134) * r - evalc (toPoly r) * s ∈ N := by
      refine mem_N_of_toPoly_eq_zero ?_
      rw [map_sub, map_mul, map_mul, toPoly_evalc, mul_comm, sub_self]
    refine ⟨evalc (toPoly r) + ((s : R_134) * r - evalc (toPoly r) * s), s, ?_⟩
    rw [add_mul, N_mul' hn, hs0, map_one, one_mul]
    abel

open R_134 in
/-- **`RING_000134` is right Ore** (`PROP_000094`). -/
@[dart_ring_property]
theorem P_94_right_R_134 : P_94.right R_134 := by
  change Nonempty (OreLocalization.OreSet (nonZeroDivisors R_134ᵐᵒᵖ))
  rw [OreLocalization.nonempty_oreSet_iff]
  refine ⟨fun r₁ r₂ s h => ⟨1, ?_⟩, fun r s => ?_⟩
  · have h0 : (r₁ - r₂) * s = 0 := by rw [sub_mul, h, sub_self]
    rw [sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)]
  · obtain ⟨S, hS⟩ := s
    obtain ⟨σ, rfl⟩ := op_surjective S
    obtain ⟨ρ, rfl⟩ := op_surjective r
    have hs1 : χ₁ σ = 1 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases (χ₁ σ) with h | h
      · exfalso
        refine z_ne_zero (op_injective ((mem_nonZeroDivisors_iff.mp hS).2 (op z) ?_))
        rw [← op_mul, mul_z, h, map_zero, zero_mul, op_zero]
      · exact h
    have hk : ρ * σ - σ * evalc (toPoly ρ) ∈ N := by
      refine mem_N_of_toPoly_eq_zero ?_
      rw [map_sub, map_mul, map_mul, toPoly_evalc, mul_comm, sub_self]
    refine ⟨op (evalc (toPoly ρ) + σ * (ρ * σ - σ * evalc (toPoly ρ))), ⟨op σ, hS⟩, ?_⟩
    change op σ * op ρ = op (evalc (toPoly ρ) + σ * (ρ * σ - σ * evalc (toPoly ρ))) * op σ
    rw [← op_mul, ← op_mul, mul_add, mul_mul_of_χ₁_eq_one hs1 hk]
    congr 1
    abel

end

section

theorem R_134_commutator_mem_jacobson (x y : R_134) :
    x * y - y * x ∈ Ring.jacobson R_134 := by
  rw [R_134_jacobson_eq, ← R_134.Nideal_eq_span]
  exact R_134_commutator_mem_N x y

/-- `RING_000134` is left quasi-duo (`PROP_000096`): `R/J(R) ≅ 𝔽₂[c]` is commutative. -/
@[dart_ring_property]
theorem P_96_left_R_134 : P_96.left R_134 :=
  DartLean.P_96_of_commutator_mem_jacobson R_134_commutator_mem_jacobson

/-- `RING_000134` is right quasi-duo (`PROP_000096`). -/
@[dart_ring_property]
theorem P_96_right_R_134 : P_96.right R_134 :=
  DartLean.P_96_of_commutator_mem_jacobson (R := R_134ᵐᵒᵖ) fun x y => by
    obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    exact R_134_commutator_mem_jacobson y x

end

section

/-- `F₂⟨a, b, c⟩ ≃ F₂[FreeMonoid (Fin 3)]` is countable: `FreeMonoid (Fin 3)` is countable
(it is `List (Fin 3)`) and `MonoidAlgebra` is a `Finsupp`. -/
instance : Countable (MonoidAlgebra (ZMod 2) (FreeMonoid (Fin 3))) :=
  Function.Surjective.countable (f := MonoidAlgebra.ofCoeff (R := ZMod 2)
    (M := FreeMonoid (Fin 3))) fun x => ⟨x.coeff, rfl⟩

instance : Countable NielsenFree :=
  Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod 2)
    (X := Fin 3)).toEquiv.symm

/-- `RING_000134` is **countable** (`PROP_000149`): it is a quotient of the countable free
algebra `F₂⟨a, b, c⟩`. -/
@[dart_ring_property]
theorem P_149_R_134 : P_149 R_134 := by
  dsimp [P_149]
  exact Function.Surjective.countable R_134.mk_surjective

end

section

open Polynomial

/-! ### `RING_000134` is Armendariz (`PROP_000155`)

`R = 𝔽₂[c] ⊕ N`, `N = 𝔽₂a ⊕ 𝔽₂b` square-zero; `R` acts on `N` from the right by the scalar
`χ₀ = (toPoly ·)(0)` and from the left by the matrix `[[ea, eb], [eb, ea]]` with
`ea + eb = χ₁ = (toPoly ·)(1)` (`DartLean/Slop/Rings/R_134/Coords.lean`).  Let `f g = 0`.
Mapping to the domain `𝔽₂[c][t]`, `toPoly f = 0` or `toPoly g = 0`.

* `f ∈ N[t]`: `fᵢ gⱼ = χ₀(gⱼ) fᵢ`; the leading-coefficient lemma (`coA`/`coB` of `f` against
  `χ₀` of `g`) gives `f = 0` or `χ₀(g) = 0`.
* `g ∈ N[t]`: the left action is by `Λ = 𝔽₂[σ]/(σ² - 1)`, which is Armendariz.  Three applications
  of the leading-coefficient lemma follow the filtration `N ⊃ 𝔽₂ z ⊃ 0` (`z = a + b`):
  `χ₁(f) · λ(g)` (`λ = coA + coB`), then `χ₁(f) · coB(g)` on `𝔽₂ z`, then `eb(f) · λ(g)` once
  `χ₁(f) = 0`. -/

namespace R_134

/-- `λ = coA + coB`, the coordinate of `N/𝔽₂ z`. -/
noncomputable def coL : R_134 →+ ZMod 2 := coA + coB

theorem coL_apply (x : R_134) : coL x = coA x + coB x := rfl

/-- `eb` as an additive map. -/
noncomputable def ebHom : R_134 →+ ZMod 2 := coB.comp (AddMonoidHom.mulRight a)

theorem ebHom_apply (x : R_134) : ebHom x = eb x := rfl

theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y; decide

end R_134

open R_134 in
/-- **`RING_000134` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_134 : P_155 R_134 := by
  intro f g hfg i j
  have hmap : f.map toPoly * g.map toPoly = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have hcoeffN : ∀ (h : Polynomial R_134), h.map toPoly = 0 → ∀ k, h.coeff k ∈ N := by
    intro h hh k
    refine mem_N_of_toPoly_eq_zero ?_
    rw [← Polynomial.coeff_map, hh, Polynomial.coeff_zero]
  rcases mul_eq_zero.mp hmap with hf | hg
  · -- all coefficients of `f` lie in `N`
    have hfN := hcoeffN f hf
    by_cases hχ : ∃ j₁, (χ₀ : R_134 →+ ZMod 2) (g.coeff j₁) ≠ 0
    · obtain ⟨j₁, hj₁⟩ := hχ
      have hA := McCoy.coeff_vanish_twisted coA χ₀ coA (· ∈ N) (fun _ => True)
        (fun u s hu _ => by rw [N_mul' hu, coA_algebraMap_mul]; rfl) hfN (fun _ => trivial) hfg hj₁
      have hB := McCoy.coeff_vanish_twisted coB χ₀ coB (· ∈ N) (fun _ => True)
        (fun u s hu _ => by rw [N_mul' hu, coB_algebraMap_mul]; rfl) hfN (fun _ => trivial) hfg hj₁
      rw [eq_zero_of_mem_N (hfN i) (hA i) (hB i), zero_mul]
    · push Not at hχ
      rw [N_mul' (hfN i), show χ₀ (g.coeff j) = 0 from hχ j, map_zero, zero_mul]
  · -- all coefficients of `g` lie in `N`
    have hgN := hcoeffN g hg
    have hprod : ∀ i j, coA (f.coeff i * g.coeff j) = 0 → coB (f.coeff i * g.coeff j) = 0 →
        f.coeff i * g.coeff j = 0 := fun i j hA hB =>
      eq_zero_of_mem_N (mul_mem_N _ (hgN j)) hA hB
    -- a coefficient of `f` with `χ₁ = 0` acts on `N` by `eb · λ` into `𝔽₂ z`
    have hnil : ∀ u s : R_134, χ₁ u = 0 → s ∈ N →
        coA (u * s) = eb u * coL s ∧ coB (u * s) = eb u * coL s := by
      intro u s hu hs
      have hab : ea u = eb u := zmod2_eq_of_add_eq_zero (by rw [ea_add_eb, hu])
      rw [coA_mul_of_mem_N u hs, coB_mul_of_mem_N u hs, hab, coL_apply]
      constructor <;> ring
    -- step A: `λ(u s) = λ(s) χ₁(u)` for `s ∈ N`
    have hstepA : ∀ u s : R_134, True → s ∈ N → coL (u * s) = coL s * χ₁ u := by
      intro u s _ hs
      rw [coL_apply, coL_apply, coA_mul_of_mem_N u hs, coB_mul_of_mem_N u hs, ← ea_add_eb]
      ring
    by_cases hL : ∃ j₁, coL (g.coeff j₁) ≠ 0
    · obtain ⟨j₁, hj₁⟩ := hL
      have hχ := McCoy.coeff_vanish_twisted coL coL (χ₁ : R_134 →+ ZMod 2) (fun _ => True)
        (· ∈ N) hstepA (fun _ => trivial) hgN hfg hj₁
      -- step C: `coB (u s) = λ(s) eb(u)` when `χ₁ u = 0`
      have heb := McCoy.coeff_vanish_twisted coB coL ebHom (fun u => χ₁ u = 0) (· ∈ N)
        (fun u s hu hs => by rw [(hnil u s hu hs).2, ebHom_apply, mul_comm]) hχ hgN hfg hj₁
      have h1 := hnil _ _ (hχ i) (hgN j)
      rw [← ebHom_apply, heb i, zero_mul] at h1
      exact hprod i j h1.1 h1.2
    · push Not at hL
      -- every `gⱼ` lies in `𝔽₂ z`; `fᵢ gⱼ` has both coordinates `χ₁(fᵢ) · coB(gⱼ)`
      have hcoords : ∀ u s : R_134, s ∈ N → coL s = 0 →
          coA (u * s) = coB s * χ₁ u ∧ coB (u * s) = coB s * χ₁ u := by
        intro u s hs hLs
        have hAB : coA s = coB s := zmod2_eq_of_add_eq_zero hLs
        rw [coA_mul_of_mem_N u hs, coB_mul_of_mem_N u hs, ← ea_add_eb, hAB]
        constructor <;> ring
      by_cases hB : ∃ j₁, coB (g.coeff j₁) ≠ 0
      · obtain ⟨j₁, hj₁⟩ := hB
        have hχ := McCoy.coeff_vanish_twisted coB coB (χ₁ : R_134 →+ ZMod 2) (fun _ => True)
          (fun s => s ∈ N ∧ coL s = 0) (fun u s _ hs => (hcoords u s hs.1 hs.2).2)
          (fun _ => trivial) (fun j => ⟨hgN j, hL j⟩) hfg hj₁
        have h1 := hcoords (f.coeff i) _ (hgN j) (hL j)
        have h0 : χ₁ (f.coeff i) = 0 := hχ i
        rw [h0, mul_zero] at h1
        exact hprod i j h1.1 h1.2
      · push Not at hB
        have h1 := hcoords (f.coeff i) _ (hgN j) (hL j)
        rw [hB j, zero_mul] at h1
        exact hprod i j h1.1 h1.2

end

section

namespace R_134

/-! ### `R_134` has the unique-generator property on the right but not on the left

`R_134 = 𝔽₂[c] ⊕ N`, `N = 𝔽₂a ⊕ 𝔽₂b` square-zero, `c·a = b`, `c·b = a`, `a·c = b·c = 0`.

* **Left failure.**  `c·a = b` and `c·b = a`, so `R a = R b` outright.  But every unit of `R_134`
  is `1 + n` with `n ∈ N` (`isUnit_iff_toPoly_eq_one`), and `N·N = 0`, so `u·b = b` for every
  unit `u`; since `a ≠ b`, `a` is not `u·b`.  (This is DART's *"`Ra = Rb` but `aU(R) = {a}`"*.)
* **Right success.**  If `αR = βR` then `α = βr`, `β = αs`, so `α = α(sr)`.  Applying
  `toPoly` and cancelling in the domain `𝔽₂[X]`: either `toPoly α ≠ 0`, and then
  `toPoly s · toPoly r = 1`, forcing `toPoly r = 1` (the only unit of `𝔽₂[X]`) and hence `r` a
  unit; or `toPoly α = 0`, in which case `α, β ∈ N`, and the right action of `R` on `N` is by the
  scalar `(toPoly r).coeff 0 ∈ {0, 1}`, giving `α = β` or `α = β = 0`. -/

/-- `R·a = R·b`, since `a = c·b` and `b = c·a`. -/
theorem span_a_eq_span_b :
    {x : R_134 | ∃ r : R_134, x = r * a} = {x : R_134 | ∃ r : R_134, x = r * b} := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r * c, by rw [mul_assoc, c_mul_b]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r * c, by rw [mul_assoc, c_mul_a]⟩

/-- **Right UGP for `R_134`**: `αR = βR ⟹ α = β·u` for a unit `u`. -/
theorem exists_isUnit_of_right_ideal_eq (α β : R_134)
    (h : {x : R_134 | ∃ r : R_134, x = α * r} = {x : R_134 | ∃ r : R_134, x = β * r}) :
    ∃ u : R_134, IsUnit u ∧ α = β * u := by
  obtain ⟨r, hr⟩ : ∃ r : R_134, α = β * r := by
    have : α ∈ {x : R_134 | ∃ r : R_134, x = β * r} := h ▸ ⟨1, (mul_one α).symm⟩
    exact this
  obtain ⟨s, hs⟩ : ∃ s : R_134, β = α * s := by
    have : β ∈ {x : R_134 | ∃ r : R_134, x = α * r} := h.symm ▸ ⟨1, (mul_one β).symm⟩
    exact this
  by_cases hp : toPoly α = 0
  · -- `α ∈ N`; the right action of `R` on `N` is by a scalar in `𝔽₂`
    have hαN : α ∈ N := mem_N_of_toPoly_eq_zero hp
    have hβN : β ∈ N := by
      refine mem_N_of_toPoly_eq_zero ?_
      rw [hs, map_mul, hp, zero_mul]
    have hval := N_mul hβN r
    rw [← hr] at hval
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) ((toPoly r).coeff 0) with h0 | h1
    · refine ⟨1, isUnit_one, ?_⟩
      have hα0 : α = 0 := by rw [hval, h0, map_zero, zero_mul]
      have hβ0 : β = 0 := by rw [hs, hα0, zero_mul]
      rw [hα0, hβ0, mul_one]
    · exact ⟨1, isUnit_one, by rw [hval, h1, map_one, one_mul, mul_one]⟩
  · -- `toPoly α ≠ 0`: cancel in the domain `𝔽₂[X]`
    have hchain : α = α * (s * r) := by rw [← mul_assoc, ← hs, hr]
    have hpoly : toPoly α * (toPoly s * toPoly r) = toPoly α * 1 := by
      rw [mul_one, ← map_mul, ← map_mul, ← hchain]
    have hsr : toPoly s * toPoly r = 1 := mul_left_cancel₀ hp hpoly
    have hru : IsUnit (toPoly r) :=
      ⟨⟨toPoly r, toPoly s, by rw [mul_comm]; exact hsr, hsr⟩, rfl⟩
    have hr1 : toPoly r = 1 := by
      rw [Polynomial.isUnit_iff] at hru
      obtain ⟨t, ht, htr⟩ := hru
      have : t = 1 := by
        rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) t with rfl | rfl
        · exact absurd ht (by simp)
        · rfl
      rw [← htr, this, map_one]
    exact ⟨r, isUnit_iff_toPoly_eq_one.mpr hr1, hr⟩

end R_134

/-- `RING_000134` does **not** have the left UGP (`PROP_000157`); this is Nielsen's example.
DART records `left = false`. -/
@[dart_ring_property]
theorem not_P_157_left_R_134 : ¬ P_157.left R_134 := by
  intro h
  obtain ⟨u, hu, hab⟩ := h R_134.a R_134.b R_134.span_a_eq_span_b
  rw [R_134.mul_N_of_isUnit hu R_134.b_mem_N] at hab
  exact R_134.a_ne_b hab

/-- `RING_000134` **has** the right UGP (`PROP_000157`); this is Nielsen's example.
DART records `right = true`. -/
@[dart_ring_property]
theorem P_157_right_R_134 : P_157.right R_134 := by
  intro A B hAB
  have hset : {x : R_134 | ∃ r : R_134, x = A.unop * r}
      = {x : R_134 | ∃ r : R_134, x = B.unop * r} := by
    ext y
    have key : ∀ C : R_134ᵐᵒᵖ, (∃ r : R_134, y = C.unop * r) ↔
        ∃ t : R_134ᵐᵒᵖ, MulOpposite.op y = t * C := by
      intro C
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨MulOpposite.op r, rfl⟩
      · rintro ⟨t, ht⟩
        exact ⟨t.unop, by simpa using congrArg MulOpposite.unop ht⟩
    simp only [Set.mem_ofPred_eq, key]
    exact Set.ext_iff.mp hAB (MulOpposite.op y)
  obtain ⟨u, hu, huv⟩ := R_134.exists_isUnit_of_right_ideal_eq A.unop B.unop hset
  refine ⟨MulOpposite.op u, hu.op, ?_⟩
  apply MulOpposite.unop_injective
  simpa using huv

end

section

namespace R_134

open Polynomial

/-- `c` swaps the coordinates of `N`. -/
theorem c_mul_N_coords (α β : ZMod 2) :
    c * (algebraMap (ZMod 2) R_134 α * a + algebraMap (ZMod 2) R_134 β * b)
      = algebraMap (ZMod 2) R_134 β * a + algebraMap (ZMod 2) R_134 α * b := by
  rw [mul_add, ← mul_assoc, ← mul_assoc, (Algebra.commutes α c).symm, mul_assoc,
    (Algebra.commutes β c).symm, mul_assoc, c_mul_a, c_mul_b]
  abel

/-- `(c + 1)² = c² + 1` kills `N` on the left. -/
theorem evalc_X_add_one_sq_mul_N {n : R_134} (hn : n ∈ N) :
    evalc ((X + 1) ^ 2) * n = 0 := by
  rw [CharTwo.add_sq, map_add, map_pow, evalc_X, one_pow, map_one, add_mul, one_mul, pow_two,
    mul_assoc, DartLean.R_134.c_mul_c_mul_of_mem_N hn, DartLean.R_134.add_self]

/-- The generator `Q = X (X + 1)²` of the second ideal (`c (c + 1)²`). -/
noncomputable def Q : (ZMod 2)[X] := X * (X + 1) ^ 2

theorem Q_coeff_zero : Q.coeff 0 = 0 := by simp [Q]

/-- `y · P(c)` only depends on `toPoly y` when `P(0) = 0`. -/
theorem mul_evalc_of_coeff_zero (y : R_134) {P : (ZMod 2)[X]} (hP : P.coeff 0 = 0) :
    y * evalc P = evalc (toPoly y * P) := by
  have hm := sub_evalc_mem_N y
  have hy : y = evalc (toPoly y) + (y - evalc (toPoly y)) := by abel
  conv_lhs => rw [hy]
  rw [add_mul, N_mul hm, toPoly_evalc, hP, map_zero, zero_mul, add_zero, ← map_mul]

/-- The ideal `{p(c) · c (c+1)²}` of `R_134` (the copy of `c(c+1)² 𝔽₂[c]` inside `𝔽₂[c]`). -/
noncomputable def J2 : TwoSidedIdeal R_134 :=
  TwoSidedIdeal.mk' {x | ∃ p, x = evalc (p * Q)}
    ⟨0, by simp⟩
    (fun {x y} ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [hp, hq, add_mul, map_add]⟩)
    (fun {x} ⟨p, hp⟩ => ⟨-p, by rw [hp, neg_mul, map_neg]⟩)
    (fun {r x} ⟨p, hp⟩ => ⟨toPoly r * p, by
      rw [hp, mul_evalc_of_coeff_zero r (by rw [mul_coeff_zero, Q_coeff_zero, mul_zero]),
        mul_assoc]⟩)
    (fun {x r} ⟨p, hp⟩ => by
      refine ⟨p * toPoly r, ?_⟩
      have hm := sub_evalc_mem_N r
      have hr : r = evalc (toPoly r) + (r - evalc (toPoly r)) := by abel
      have hQ : evalc (p * Q) * (r - evalc (toPoly r)) = 0 := by
        have : p * Q = (X + 1) ^ 2 * (p * X) := by
          simp only [Q]; ring
        rw [this, map_mul, mul_assoc]
        exact evalc_X_add_one_sq_mul_N (evalc_mul_mem_N _ hm)
      rw [hp]
      conv_lhs => rw [hr]
      rw [mul_add, hQ, add_zero, ← map_mul]
      congr 1
      ring)

theorem mem_J2 {x : R_134} : x ∈ J2 ↔ ∃ p, x = evalc (p * Q) := by
  simp [J2, TwoSidedIdeal.mem_mk']

theorem c_mul_a_add_b : c * (a + b) = a + b := by
  rw [mul_add, c_mul_a, c_mul_b, add_comm]

theorem w_mem_N : a + b ∈ N := N_add a_mem_N b_mem_N

theorem evalc_mul_w_mem (P : (ZMod 2)[X]) : evalc P * (a + b) = 0 ∨ evalc P * (a + b) = a + b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, add_mul]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq]
      · exact Or.inl (zero_add 0)
      · exact Or.inr (zero_add _)
      · exact Or.inr (add_zero _)
      · exact Or.inl (DartLean.R_134.add_self _)
  | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalc_C, evalc_X, mul_assoc]
      have hpow : c ^ n * (a + b) = a + b := by
        induction n with
        | zero => rw [pow_zero, one_mul]
        | succ m ih => rw [pow_succ', mul_assoc, ih, c_mul_a_add_b]
      rw [hpow]
      rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) r with rfl | rfl
      · left; rw [map_zero, zero_mul]
      · right; rw [map_one, one_mul]

/-- The ideal `{0, a + b}`. -/
def J1 : TwoSidedIdeal R_134 :=
  TwoSidedIdeal.mk' {x | x = 0 ∨ x = a + b}
    (Or.inl rfl)
    (fun {x y} hx hy => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp
      · simp
      · simp
      · exact Or.inl (DartLean.R_134.add_self _))
    (fun {x} hx => by
      rcases hx with rfl | rfl
      · simp
      · exact Or.inr (by rw [neg_eq_iff_add_eq_zero]; exact DartLean.R_134.add_self _))
    (fun {r x} hx => by
      rcases hx with rfl | rfl
      · simp
      · rw [mul_N w_mem_N]; exact evalc_mul_w_mem _)
    (fun {x r} hx => by
      rcases hx with rfl | rfl
      · simp
      · exact N_mul_eq_zero_or_self w_mem_N r)

theorem mem_J1 {x : R_134} : x ∈ J1 ↔ x = 0 ∨ x = a + b := by
  simp [J1, TwoSidedIdeal.mem_mk']

end R_134

/-- `RING_000134` is not subdirectly irreducible (`PROP_000178`): `{0, a + b}` and
`c (c+1)² 𝔽₂[c]` are nonzero two-sided ideals with zero intersection. -/
@[dart_ring_property]
theorem not_P_178_R_134 : ¬ P_178 R_134 := by
  rintro ⟨I, hI, hmin⟩
  have hne : ∀ J : TwoSidedIdeal R_134, (∃ x ∈ J, x ≠ 0) → J ≠ ⊥ := by
    rintro J ⟨x, hx, hx0⟩ hJ
    rw [hJ, TwoSidedIdeal.mem_bot] at hx
    exact hx0 hx
  have hw : (R_134.a + R_134.b) ≠ 0 := by
    intro h
    have := congrArg (R_134.toMat) h
    rw [map_add, R_134.toMat_a, R_134.toMat_b, map_zero] at this
    revert this; decide
  have h1 := hmin R_134.J1 (hne _ ⟨_, R_134.mem_J1.2 (Or.inr rfl), hw⟩)
  have hQ0 : R_134.evalc R_134.Q ≠ 0 := by
    intro h
    have := congrArg R_134.toPoly h
    rw [R_134.toPoly_evalc, map_zero] at this
    simp only [R_134.Q, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at this
    rcases this with h | h
    · exact Polynomial.X_ne_zero h
    · simpa using congrArg (Polynomial.eval 0) h
  have h2 := hmin R_134.J2 (hne _ ⟨R_134.evalc R_134.Q, R_134.mem_J2.2 ⟨1, by rw [one_mul]⟩, hQ0⟩)
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (hc x hx))
  have hx1 := R_134.mem_J1.1 (h1 hxI)
  obtain ⟨p, hp⟩ := R_134.mem_J2.1 (h2 hxI)
  rcases hx1 with h0 | h0
  · exact hx0 h0
  · have := congrArg R_134.toPoly (h0.symm.trans hp)
    rw [R_134.toPoly_evalc, map_add, R_134.toPoly_a, R_134.toPoly_b, add_zero] at this
    have hpQ : p * R_134.Q = 0 := this.symm
    rw [hpQ, map_zero] at hp
    exact hx0 hp

end

end DartLean
