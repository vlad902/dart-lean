module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Rings.R_195.Subsets
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.Slop.Rings.R_195.P_156
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

/-! # `R_195`: ring-property facts

Proofs of `P_m` facts about `R_195` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **DART's `PROP_000021` (nilpotent radical) for `RING_000195`**, Small's Noetherian non-Ore
ring.

`J(R_195)` is the set `J_195` of strictly upper triangular elements (`R_195_jacobson_eq`), and
`J_195³ = 0` (`J_195_mul_mul_eq_zero`). -/
@[dart_ring_property]
theorem P_21_R_195 : P_21 R_195 := by
  refine RadicalShape.P_21_of_mul_mul_eq_zero fun x hx y hy z hz => ?_
  have h : ∀ w : R_195, w ∈ Ring.jacobson R_195 → w ∈ J_195 := fun w hw => by
    rw [← R_195_jacobson_eq]; exact hw
  exact J_195_mul_mul_eq_zero (h x hx) (h y hy) (h z hz)

end

section

/-- **`RING_000195` is directly irreducible (`PROP_000038`).**  A central idempotent commutes with
`E₁₁, E₂₂, E₁₂, E₁₃, E₁₄`; this kills the off-diagonal entries and forces the diagonal to be
`(a, a mod 2, a, a mod 2)` with `a² = a`, i.e. `a ∈ {0, 1}`. -/
@[dart_ring_property]
theorem P_38_R_195 : P_38 R_195 := by
  intro e he hc
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective e
  have hI := he.eq
  rw [e195_mul, R_195.e195_inj_iff_basics] at hI
  obtain ⟨ha, -, -, -, hu, -, hw, hz⟩ := hI
  have h11 := hc (e195 1 0 0 0 0 0 0 0)
  have h22 := hc (e195 0 0 0 0 1 0 0 0)
  have h12 := hc (e195 0 1 0 0 0 0 0 0)
  have h13 := hc (e195 0 0 1 0 0 0 0 0)
  have h14 := hc (e195 0 0 0 1 0 0 0 0)
  rw [e195_mul, e195_mul, R_195.e195_inj_iff_basics] at h11 h22 h12 h13 h14
  simp only [mul_one, one_mul, mul_zero, add_zero, Int.cast_one, zero_mul, and_self, and_true,
    true_and, zero_add, Int.cast_zero] at h11 h22 h12 h13 h14
  obtain ⟨rfl, rfl, rfl⟩ := h11
  obtain ⟨-, rfl⟩ := h22
  obtain ⟨rfl, -⟩ := h12
  obtain rfl := h13
  obtain rfl := h14
  have h01 : a = 0 ∨ a = 1 := by
    have : a * (a - 1) = 0 := by rw [mul_sub, ha]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  rcases h01 with rfl | rfl
  · left; rw [e195_zero]; simp
  · right; rw [e195_one]; simp

end

section

/-- **`PROP_000051` (polynomial identity) holds for `RING_000195`** (Small's Noetherian, non-Ore
ring), DART's `has_on_left = true` (a symmetric property; DART records no reason).

`R_195` is realized here as a `Subring` of `M₂(ℤ) × M₄(𝔽₂)`, and that ambient ring is module-finite
over its central subring `ℤ` (`4 + 16` generators), hence PI by `P51.P_51_of_moduleFinite`;
`MP_3_P_51` passes this to the subring. -/
@[dart_ring_property]
theorem P_51_R_195 : P_51 R_195 :=
  MP_3_P_51 S_195
    (P51.P_51_of_moduleFinite ℤ (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 4) (Fin 4) (ZMod 2)))

end

section

/-- The ambient ring `M₂(ℤ) × M₄(𝔽₂)` is a finitely generated `ℤ`-module (`ℤ⁴` times a finite
group), hence a Noetherian `ℤ`-module. -/
instance R_195_ambient_finite :
    Module.Finite ℤ (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  have h1 : Module.Finite ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Module.Finite ℤ (Fin 2 → Fin 2 → ℤ))
  have h2 : Module.Finite ℤ (Matrix (Fin 4) (Fin 4) (ZMod 2)) := Module.Finite.of_finite
  infer_instance

/-- Small's ring is a `ℤ`-submodule of `M₂(ℤ) × M₄(𝔽₂)`, hence a Noetherian `ℤ`-module. -/
instance R_195_isNoetherian_int : IsNoetherian ℤ R_195 :=
  isNoetherian_of_injective (M := R_195)
    (AddMonoidHom.toIntLinearMap (S_195.subtype).toAddMonoidHom) Subtype.val_injective

instance R_195_moduleFinite : Module.Finite ℤ R_195 :=
  ⟨IsNoetherian.noetherian ⊤⟩

instance R_195_op_moduleFinite : Module.Finite ℤ R_195ᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv ℤ (M := R_195))

/-! DART records `RING_000195 × PROP_000064` as **has, on both sides**.  Small's `4 × 4` ring has
only `ℤ` and `ℤ/2` entries, so it is a finitely generated module over the central subring `ℤ`;
`IsNoetherianRing.of_finite` then gives Noetherianity on each side. -/

/-- `PROP_000064` (Noetherian) holds on the left for `RING_000195`. -/
@[dart_ring_property]
theorem P_64_left_R_195 : P_64.left R_195 := by
  dsimp [P_64, RingProperty.left]
  exact IsNoetherianRing.of_finite ℤ R_195

/-- `PROP_000064` (Noetherian) holds on the right for `RING_000195`. -/
@[dart_ring_property]
theorem P_64_right_R_195 : P_64.right R_195 := by
  dsimp [P_64, RingProperty.right]
  exact IsNoetherianRing.of_finite ℤ R_195ᵐᵒᵖ

end

section

namespace R_195

theorem E14_ne_zero : DartLean.R_195.u4R ≠ 0 := by
  intro h
  rw [DartLean.R_195.u4R, e195_zero, R_195.e195_inj_iff_basics] at h
  simp at h

/-- `s · E₁₄ = (s₁₁ mod 2) · E₁₄`, so `l(E₁₄) = {s | s₁₁ even}`. -/
theorem mul_E14 (a : ℤ) (b : ZMod 2) (c : ℤ) (d u v : ZMod 2) (w : ℤ) (z : ZMod 2) :
    e195 a b c d u v w z * DartLean.R_195.u4R = e195 0 0 0 (a : ZMod 2) 0 0 0 0 := by
  rw [DartLean.R_195.u4R, e195_mul, R_195.e195_inj_iff_basics]
  simp

end R_195

/-- `RING_000195` is **not** left nonsingular (`PROP_000073`): `l.ann(E₁₄) = {s | s₁₁ even}` is
essential (for `k ≠ 0`, either `k` or `2k` is a nonzero element of it), so `E₁₄` is left
singular. -/
@[dart_ring_property]
theorem not_P_73_left_R_195 : ¬ P_73.left R_195 := by
  intro h
  refine R_195.E14_ne_zero (h DartLean.R_195.u4R ?_)
  intro K hK hbot
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective k
  have hann : ∀ x : R_195, x ∈ leftAnnihilator {DartLean.R_195.u4R} → x ∈ K → x = 0 := by
    intro x hx hxK
    have : x ∈ leftAnnihilator {DartLean.R_195.u4R} ⊓ K := ⟨hx, hxK⟩
    rw [hbot] at this
    simpa using this
  by_cases ha : (a : ZMod 2) = 0
  · refine hk0 (hann _ ?_ hkK)
    rw [mem_leftAnnihilator_singleton, R_195.mul_E14, ha, e195_zero]
  · have hkk : e195 a b c d u v w z + e195 a b c d u v w z ∈ K := K.add_mem hkK hkK
    rw [e195_add] at hkk
    have h0 := hann _ ?_ hkk
    · rw [e195_zero, R_195.e195_inj_iff_basics] at h0
      apply ha
      have : a + a = 0 := h0.1
      have h2 : a = 0 := by omega
      rw [h2]; simp
    · rw [mem_leftAnnihilator_singleton, R_195.mul_E14, Int.cast_add, CharTwo.add_self_eq_zero,
        e195_zero]

namespace R_195

/-- The test elements for right nonsingularity: if `x ≠ 0` then one of `E₃₃, E₄₄, E₂₂, E₁₃`
(1-indexed) gives a nonzero `p` with `x (p y) = 0 → p y = 0`. -/
theorem exists_p_right_nonsingular (x : R_195) (hx : x ≠ 0) :
    ∃ p : R_195, p ≠ 0 ∧ ∀ y : R_195, x * (p * y) = 0 → p * y = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  by_cases hcw : c ≠ 0 ∨ w ≠ 0
  · refine ⟨e195 0 0 0 0 0 0 1 0, by rw [Ne, e195_zero, e195_inj_iff_basics]; simp, fun y hy => ?_⟩
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, e195_mul, e195_zero, e195_inj_iff_basics] at hy
    rw [e195_mul, e195_zero, e195_inj_iff_basics]
    rcases hcw with h | h <;> simp_all
  push Not at hcw
  obtain ⟨rfl, rfl⟩ := hcw
  by_cases hdvz : d ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0
  · refine ⟨e195 0 0 0 0 0 0 0 1, by rw [Ne, e195_zero, e195_inj_iff_basics]; simp, fun y hy => ?_⟩
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, e195_mul, e195_zero, e195_inj_iff_basics] at hy
    rw [e195_mul, e195_zero, e195_inj_iff_basics]
    rcases DartLean.SemiArtinianCompletion.zmod2_cases z' with rfl | rfl
    · simp
    · rcases hdvz with h | h | h <;> simp_all
  push Not at hdvz
  obtain ⟨rfl, rfl, rfl⟩ := hdvz
  by_cases hbu : b ≠ 0 ∨ u ≠ 0
  · refine ⟨e195 0 0 0 0 1 0 0 0, by rw [Ne, e195_zero, e195_inj_iff_basics]; simp, fun y hy => ?_⟩
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, e195_mul, e195_zero, e195_inj_iff_basics] at hy
    rw [e195_mul, e195_zero, e195_inj_iff_basics]
    rcases hbu with h | h
    · obtain rfl : b = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases b).resolve_left h
      simp_all
    · obtain rfl : u = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases u).resolve_left h
      simp_all
  push Not at hbu
  obtain ⟨rfl, rfl⟩ := hbu
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx e195_zero.symm
  refine ⟨e195 0 0 1 0 0 0 0 0, by rw [Ne, e195_zero, e195_inj_iff_basics]; simp, fun y hy => ?_⟩
  obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
  rw [e195_mul, e195_mul, e195_zero, e195_inj_iff_basics] at hy
  rw [e195_mul, e195_zero, e195_inj_iff_basics]
  simp_all

end R_195

/-- `RING_000195` **is** right nonsingular (`PROP_000073`): for `x ≠ 0` one of the right ideals
`E₃₃R, E₄₄R, E₂₂R, E₁₃R` (1-indexed) is nonzero and meets `r.ann(x)` trivially, so `r.ann(x)`
is not essential. -/
@[dart_ring_property]
theorem P_73_right_R_195 : P_73.right R_195 :=
  EndFinsupp.isLeftNonsingular_mop_of_exists R_195.exists_p_right_nonsingular

end

section

namespace R_195

/-- Commutators of `R_195` are strictly upper triangular (the four diagonal quotients
`πa, πu, πw, πz` land in commutative rings), hence lie in the Jacobson radical
(`R_195_jacobson_eq`). -/
theorem commutator_mem_jacobson (x y : R_195) : x * y - y * x ∈ Ring.jacobson R_195 := by
  apply R_195.mem_jacobson_of_mem_J
  rw [mem_J_195_iff]
  simp only [map_sub, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end R_195

/-- **`RING_000195` is left quasi-duo (`PROP_000096`)**: `R/J = ℤ × 𝔽₂ × ℤ × 𝔽₂` is commutative,
i.e. all commutators lie in `J` (`R_195_jacobson_eq`). -/
@[dart_ring_property]
theorem P_96_left_R_195 : P_96.left R_195 :=
  DartLean.P_96_of_commutator_mem_jacobson R_195.commutator_mem_jacobson

/-- **`RING_000195` is right quasi-duo (`PROP_000096`)**: the same argument in `R_195ᵐᵒᵖ`, where
a commutator is the negative of the `op` of a commutator of `R_195`. -/
@[dart_ring_property]
theorem P_96_right_R_195 : P_96.right R_195 := by
  refine DartLean.P_96_of_commutator_mem_jacobson (R := R_195ᵐᵒᵖ) fun x y => ?_
  have h : x * y - y * x = MulOpposite.op (-(x.unop * y.unop - y.unop * x.unop)) := by
    simp
  rw [h]
  refine (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mpr ?_
  exact Ring.jacobson R_195 |>.neg_mem (R_195.commutator_mem_jacobson _ _)

end

section

/-! **`PROP_000098` ("simple socle") fails for `RING_000195` on both sides.**  DART records `false`
on both sides (no reason text; its recorded left socle has `𝔽₂`-length `2` and its right socle
length `3`).

No socle computation is needed: `E₀₃` and `E₀₁` generate two *distinct* minimal **left** ideals,
and `E₀₃`, `E₁₃` two distinct minimal **right** ideals, so neither socle can be an atom. -/

/-- `PROP_000098` for `RING_000195`, **left** — see the note above. -/
@[dart_ring_property]
theorem not_P_98_left_R_195 : ¬ P_98.left R_195 := not_P_98_of_two_atoms R_195.isAtom_span_E03 R_195.isAtom_span_E01 R_195.span_E03_ne_span_E01

/-- `PROP_000098` for `RING_000195`, **right** — see the note above. -/
@[dart_ring_property]
theorem not_P_98_right_R_195 : ¬ P_98.right R_195 :=
  not_P_98_of_two_atoms R_195.isAtom_span_op_E03 R_195.isAtom_span_op_E13
  R_195.span_op_E03_ne_span_op_E13

end

section

/-! ### `RING_000195` is not left CS (`PROP_000110`)

`L = R g` with `g = 2E₁₁ + E₁₃` (1-indexed) is `{(2n)E₁₁ + nE₁₃}`.  If `L ≤ D` with `D ⊕ D' = R`,
write `1 = e + e'` (`e ∈ D`, `e' ∈ D'`); then `g e' = g - g e ∈ D ∩ D' = 0`, so `g e = g`, which
reads `2e₁₁ = 2` and `2e₁₃ + e₃₃ = 1`, so `e₃₃` is odd.  Then `f = E₃₃ e = e₃₃ E₃₃ ∈ D` is nonzero,
and `R f` has zero `(1,1)` entries, while the only element of `L` with zero `(1,1)` entry is `0`.
So `L ⊓ R f = 0` and `L` is not essential in `D`. -/

namespace R_195

open R_195

/-- `g = 2E₁₁ + E₁₃` (1-indexed). -/
def g : R_195 := e195 2 0 1 0 0 0 0 0

theorem eq_zero_of_mem_span_g {x : R_195} (hx : x ∈ Ideal.span {g}) (ha : πa x = 0) : x = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective t
  rw [g, e195_mul, πa_e195] at ha
  have ha0 : a = 0 := by omega
  subst ha0
  rw [g, e195_mul, e195_zero, e195_inj_iff_basics]
  simp

theorem not_essentialIn {D D' : Ideal R_195} (hDD : IsCompl D D') (hL : Ideal.span {g} ≤ D) :
    ¬ IsEssentialIn (Ideal.span {g}) D := by
  rintro ⟨-, hess⟩
  have hgD : g ∈ D := hL (Ideal.subset_span rfl)
  have h1 : (1 : R_195) ∈ D ⊔ D' := by rw [hDD.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  have hgz : g * z = 0 := by
    have hzD : g * z ∈ D := by
      have : g * z = g - g * y := by rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hyz, mul_one]
      rw [this]
      exact D.sub_mem hgD (D.mul_mem_left g hy)
    have hzD' : g * z ∈ D' := D'.mul_mem_left g hz
    exact (Submodule.disjoint_def.mp hDD.disjoint) _ hzD hzD'
  have hgy : g * y = g := by
    have := congrArg (g * ·) hyz
    simp only [mul_add, hgz, add_zero, mul_one] at this
    exact this
  obtain ⟨a, b, c, d, u, v, w, z', rfl⟩ := e195_surjective y
  rw [g, e195_mul, e195_inj_iff_basics] at hgy
  have hw : w ≠ 0 := by
    intro hw0
    subst hw0
    simp at hgy
    omega
  set f : R_195 := e195 0 0 0 0 0 0 w 0
  have hfD : f ∈ D := by
    have : f = e195 0 0 0 0 0 0 1 0 * e195 a b c d u v w z' := by
      rw [e195_mul, e195_inj_iff_basics]; simp
    rw [this]
    exact D.mul_mem_left _ hy
  have hK : Ideal.span {f} ≠ ⊥ := by
    intro h0
    have : f ∈ Ideal.span {f} := Ideal.subset_span rfl
    rw [h0, Submodule.mem_bot, e195_zero, e195_inj_iff_basics] at this
    exact hw this.2.2.2.2.2.2.1
  refine hess (Ideal.span {f}) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfD)) hK ?_
  refine eq_bot_iff.mpr fun x ⟨hxL, hxK⟩ => ?_
  refine (Submodule.mem_bot _).mpr (eq_zero_of_mem_span_g hxL ?_)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hxK
  rw [map_mul, πa_e195, mul_zero]

end R_195

/-- `RING_000195` is **not** left CS (`PROP_000110`). -/
@[dart_ring_property]
theorem not_P_110_left_R_195 : ¬ P_110.left R_195 := by
  intro h
  have hne : Ideal.span {R_195.g} ≠ ⊥ := by
    intro h0
    have : R_195.g ∈ Ideal.span {R_195.g} := Ideal.subset_span rfl
    rw [h0, Submodule.mem_bot, R_195.g, e195_zero, R_195.e195_inj_iff_basics] at this
    simp at this
  obtain ⟨D, ⟨D', hDD⟩, hess⟩ := h _ hne
  exact R_195.not_essentialIn hDD hess.1 hess

end

section

namespace R_195

/-- DART's idempotent `E₂₂ + E₃₃` (1-indexed): the parameters `u = w = 1`. -/
def ePair : ↥S_195 := e195 0 0 0 0 1 0 1 0

theorem ePair_idempotent : IsIdempotentElem ePair := by
  change ePair * ePair = ePair
  rw [ePair, e195_mul, R_195.e195_inj_iff_basics]
  simp

/-- The corner `eRe` for `e = E₂₂ + E₃₃` is the diagonal part `(u, w)`: the `(2,3)` and `(3,2)`
entries vanish. -/
theorem ePair_corner (a : ℤ) (b : ZMod 2) (c : ℤ) (d u v : ZMod 2) (w : ℤ) (z : ZMod 2) :
    ePair * e195 a b c d u v w z * ePair = e195 0 0 0 0 u 0 w 0 := by
  rw [ePair, e195_mul, e195_mul, R_195.e195_inj_iff_basics]
  simp

end R_195

/-- `RING_000195` is **not** compressible (`PROP_000144`): for `e = E₂₂ + E₃₃` the corner `eRe` is
the commutative ring `𝔽₂ × ℤ`, so `E₂₂ ∈ Z(eRe)`, but a central element `z` has `z₂₂ = z₃₃ mod 2`
and `e z e = (z₂₂, z₃₃)` never equals `E₂₂ = (1, 0)`. -/
@[dart_ring_property]
theorem not_P_144_R_195 : ¬ P_144 R_195 := by
  intro h
  have hcc := h R_195.ePair R_195.ePair_idempotent
  have hmem : e195 0 0 0 0 1 0 0 0 ∈ cornerCenter R_195.ePair := by
    refine ⟨⟨e195 0 0 0 0 1 0 0 0, ?_⟩, ?_⟩
    · exact R_195.ePair_corner 0 0 0 0 1 0 0 0
    · rintro y ⟨r, rfl⟩
      obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective r
      beta_reduce
      rw [R_195.ePair_corner, e195_mul, e195_mul, R_195.e195_inj_iff_basics]
      simp [mul_comm]
  rw [hcc] at hmem
  obtain ⟨z, hz, hzeq⟩ := hmem
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective z
  rw [Semigroup.mem_center_iff] at hz
  have h12 := hz (e195 0 1 0 0 0 0 0 0)
  have h13 := hz (e195 0 0 1 0 0 0 0 0)
  rw [e195_mul, e195_mul, R_195.e195_inj_iff_basics] at h12 h13
  change R_195.ePair * e195 a b c d u v w z * R_195.ePair = _ at hzeq
  rw [R_195.ePair_corner, R_195.e195_inj_iff_basics] at hzeq
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Int.cast_zero] at h12 h13
  obtain ⟨-, -, -, -, hu, -, hw, -⟩ := hzeq
  have h12u := h12.2.1
  have h13w := h13.2.2.1
  subst hw
  rw [← h13w, hu] at h12u
  simp at h12u

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000195` (Small's Noetherian,
non-Ore ring): it is a subring of `M₂(ℤ) × M₄(𝔽₂)`, which is countable. -/
@[dart_ring_property]
theorem P_149_R_195 : P_149 R_195 := by
  dsimp [P_149, R_195]
  have h1 : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have h2 : Countable (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
    inferInstanceAs (Countable (Fin 4 → Fin 4 → ZMod 2))
  infer_instance

end

section

namespace R_195

/-- `y = E₁₃ + 5E₃₃` (1-indexed) for the left UGP counterexample. -/
def yL : ↥S_195 := e195 0 0 1 0 0 0 5 0
/-- `x = 2E₁₃ + 5E₃₃`. -/
def xL : ↥S_195 := e195 0 0 2 0 0 0 5 0

theorem xL_eq : xL = e195 2 0 0 0 1 0 1 1 * yL := by
  rw [xL, yL, e195_mul, R_195.e195_inj_iff_basics]; simp

theorem yL_eq : yL = e195 3 0 (-1) 0 1 0 1 1 * xL := by
  rw [xL, yL, e195_mul, R_195.e195_inj_iff_basics]; simp

/-- No unit `u` has `x = u y`: the `(1,3)` entry would be `u₁₁ + 5u₁₃ = 2` with `u₁₁ = ±1`. -/
theorem xL_ne_unit_mul (u : ↥S_195) (hu : IsUnit u) : xL ≠ u * yL := by
  intro h
  have hua : πa u = 1 ∨ πa u = -1 := Int.isUnit_iff.mp (hu.map (πa : ↥S_195 →+* ℤ))
  obtain ⟨a, b, c, d, u', v, w, z, rfl⟩ := e195_surjective u
  rw [xL, yL, e195_mul, R_195.e195_inj_iff_basics] at h
  have h1 := h.2.2.1
  simp only [πa_e195] at hua
  simp at h1
  omega

/-- `y = 5E₁₁ + E₁₃` (1-indexed) for the right UGP counterexample. -/
def yR : ↥S_195 := e195 5 0 1 0 0 0 0 0
/-- `x = 5E₁₁ + 2E₁₃`. -/
def xR : ↥S_195 := e195 5 0 2 0 0 0 0 0

theorem xR_eq : xR = yR * e195 1 0 0 0 1 0 2 1 := by
  rw [xR, yR, e195_mul, R_195.e195_inj_iff_basics]; simp

theorem yR_eq : yR = xR * e195 1 0 (-1) 0 1 0 3 1 := by
  rw [xR, yR, e195_mul, R_195.e195_inj_iff_basics]; simp

/-- No unit `u` has `x = y u`: the `(1,3)` entry would be `5u₁₃ + u₃₃ = 2` with `u₃₃ = ±1`. -/
theorem xR_ne_mul_unit (u : ↥S_195) (hu : IsUnit u) : xR ≠ yR * u := by
  intro h
  have huw : πw u = 1 ∨ πw u = -1 := Int.isUnit_iff.mp (hu.map (πw : ↥S_195 →+* ℤ))
  obtain ⟨a, b, c, d, u', v, w, z, rfl⟩ := e195_surjective u
  rw [xR, yR, e195_mul, R_195.e195_inj_iff_basics] at h
  have h1 := h.2.2.1
  simp only [πw_e195] at huw
  simp at h1
  omega

end R_195

/-- `RING_000195` does **not** have the left unique generator property (`PROP_000157`):
`x = 2E₁₃ + 5E₃₃` and `y = E₁₃ + 5E₃₃` generate the same left ideal (`x = (2E₁₁+E₂₂+E₃₃+E₄₄)y`,
`y = (3E₁₁+E₂₂+E₃₃+E₄₄-E₁₃)x`) but `x ≠ u y` for every unit `u`, since the `(1,3)` entry of
`u y` is `u₁₁ + 5u₁₃` with `u₁₁ = ±1`. -/
@[dart_ring_property]
theorem not_P_157_left_R_195 : ¬ P_157.left R_195 := by
  intro h
  have hset : {z : ↥S_195 | ∃ r : ↥S_195, z = r * R_195.xL} =
      {z : ↥S_195 | ∃ r : ↥S_195, z = r * R_195.yL} := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * e195 2 0 0 0 1 0 1 1, by rw [mul_assoc, ← R_195.xL_eq]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * e195 3 0 (-1) 0 1 0 1 1, by rw [mul_assoc, ← R_195.yL_eq]⟩
  obtain ⟨u, hu, hxu⟩ := h R_195.xL R_195.yL hset
  exact R_195.xL_ne_unit_mul u hu hxu

/-- `RING_000195` does **not** have the right unique generator property (`PROP_000157`):
`x = 5E₁₁ + 2E₁₃` and `y = 5E₁₁ + E₁₃` generate the same right ideal
(`x = y(E₁₁+E₂₂+2E₃₃+E₄₄)`, `y = x(E₁₁+E₂₂+3E₃₃+E₄₄-E₁₃)`) but `x ≠ y u` for every unit `u`,
since the `(1,3)` entry of `y u` is `5u₁₃ + u₃₃` with `u₃₃ = ±1`. -/
@[dart_ring_property]
theorem not_P_157_right_R_195 : ¬ P_157.right R_195 := by
  intro h
  have hset : {z : (↥S_195)ᵐᵒᵖ | ∃ r : (↥S_195)ᵐᵒᵖ, z = r * MulOpposite.op R_195.xR} =
      {z : (↥S_195)ᵐᵒᵖ | ∃ r : (↥S_195)ᵐᵒᵖ, z = r * MulOpposite.op R_195.yR} := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r * MulOpposite.op (e195 1 0 0 0 1 0 2 1), ?_⟩
      rw [mul_assoc, ← MulOpposite.op_mul, ← R_195.xR_eq]
    · rintro ⟨r, rfl⟩
      refine ⟨r * MulOpposite.op (e195 1 0 (-1) 0 1 0 3 1), ?_⟩
      rw [mul_assoc, ← MulOpposite.op_mul, ← R_195.yR_eq]
  obtain ⟨u, hu, hxu⟩ := h (MulOpposite.op R_195.xR) (MulOpposite.op R_195.yR) hset
  have hu' : IsUnit u.unop := isUnit_unop.mpr hu
  refine R_195.xR_ne_mul_unit u.unop hu' ?_
  have := congrArg MulOpposite.unop hxu
  simpa using this

end

end DartLean
