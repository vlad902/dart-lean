module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.Regular.EquivalentIdempotents
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

namespace DartLean

open P158

/-! # Metaproperties of `P_158` (IC rings, "internal cancellation")

DART records `PROP_000158` as having `METAPROP_000005` (arbitrary products, `MP_6`, hence `MP_5`
via the generic bridge), `METAPROP_000007` (**any**-idempotent corner `eRe`, `MP_7`, hence `MP_8`
via the generic bridge), and `METAPROP_000014` (power series rings) — all citing Khurana–Lam,
*Rings with internal cancellation*, J. Algebra **284** (2005) 203–235 (a free copy from
T.Y. Lam's homepage is truncated after p. 212, i.e. partway through §5).

All three facts route through `Def.lean`'s already-proved Khurana–Lam equivalence
`ICMod R M ↔ RegUReg (Module.End R M)` (Ehrlich's theorem, `ICMod.regUReg_end`/`RegUReg.icMod`)
together with `Module.End R R ≃+* Rᵐᵒᵖ` (`RingEquiv.moduleEndSelf`, already used by `Def.lean`'s own
`symmetric` proof) — matching the paper's own remark that "IC is a left-right symmetric condition"
because it reduces to `reg(R) = ureg(R)`, a manifestly symmetric condition on `R` itself. -/

/-- `IC R` reduces to `RegUReg Rᵐᵒᵖ`, one direction. Same composite as `P_158`'s own `symmetric`
field, pulled out for reuse by `MP_6_P_158`/`MP_7_P_158`. -/
theorem IC.regUReg_op {R : Type u} [Ring R] (h : IC R) : RegUReg Rᵐᵒᵖ :=
  RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv
    (ICMod.regUReg_end (show ICMod R R from h))

/-- The converse of `IC.regUReg_op`. -/
theorem regUReg_op_ic {R : Type u} [Ring R] (h : RegUReg Rᵐᵒᵖ) : IC R :=
  RegUReg.icMod (RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).toMulEquiv h)

/-- `RegUReg` descends from the opposite monoid, the mirror image of `RegUReg.op`. Together with
`RegUReg.op` this says `RegUReg` is a self-opposite condition, so `IC.regUReg_op` upgrades to the
element-level characterization `IC R ↔ RegUReg R`. -/
theorem RegUReg.unop {S : Type*} [Monoid S] (h : RegUReg Sᵐᵒᵖ) : RegUReg S := by
  rintro a ⟨x, hx⟩
  obtain ⟨u, hu⟩ := h (MulOpposite.op a)
    ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa [mul_assoc] using hx)⟩
  refine ⟨⟨(u : Sᵐᵒᵖ).unop, ((u⁻¹ : (Sᵐᵒᵖ)ˣ) : Sᵐᵒᵖ).unop, ?_, ?_⟩, ?_⟩
  · rw [← MulOpposite.unop_mul, u.inv_mul, MulOpposite.unop_one]
  · rw [← MulOpposite.unop_mul, u.mul_inv, MulOpposite.unop_one]
  · simpa [mul_assoc] using congrArg MulOpposite.unop hu

/-- **`IC R` is the elementwise condition "every regular element of `R` is unit-regular"**
(Khurana–Lam (1.2), via Ehrlich's theorem in `Def.lean`). -/
theorem ic_iff_regUReg {R : Type u} [Ring R] : IC R ↔ RegUReg R :=
  ⟨fun h => RegUReg.unop (IC.regUReg_op h), fun h => regUReg_op_ic (RegUReg.op h)⟩

/-- **Unit-regularity of regular elements descends along a surjection with kernel inside `J(R)`**
(Khurana–Lam Prop. 5.2(1)): a direct application of `exists_unit_of_quotient`
(`DartLean/Slop/Regular/EquivalentIdempotents.lean`). -/
theorem RegUReg.of_ker_le_jacobson {R S : Type*} [Ring R] [Ring S] (π : R →+* S)
    (hsurj : Function.Surjective π) (hker : ∀ r : R, π r = 0 → r ∈ Ring.jacobson R)
    (h : RegUReg S) : RegUReg R := by
  rintro a ⟨x, hx⟩
  exact exists_unit_of_quotient π hsurj hker hx
    (h (π a) ⟨π x, by rw [← map_mul, ← map_mul, hx]⟩)

/-- **The kernel of `R⟦X⟧ → R` lies in `J(R⟦X⟧)`.** A power series with zero constant coefficient
`f` has `1 + y * f * z` again of constant coefficient `1`, hence a unit
(`PowerSeries.isUnit_iff_constantCoeff`, which holds over an arbitrary — possibly noncommutative —
ring); `mem_jacobson_iff_isUnit` is exactly this two-sided criterion. -/
theorem mem_jacobson_powerSeries {R : Type u} [Ring R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) : f ∈ Ring.jacobson (PowerSeries R) := by
  rw [mem_jacobson_iff_isUnit]
  intro y z
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hf])

/-- **`RegUReg` transfers to arbitrary products of monoids.** If `a : ∀ i, S i` is regular
(witnessed by `x`), each coordinate `a i` is regular in `S i` (witnessed by `x i`), so `RegUReg
(S i)` gives a unit `u i : (S i)ˣ` with `a i * u i * a i = a i`; assembling `(u i)` into a unit of
`∀ i, S i` (units of a product are exactly tuples of units, componentwise inverse) witnesses
`a * ↑U * a = a`. No finiteness on `ι` is needed. -/
theorem RegUReg.pi {ι : Type u} {S : ι → Type u} [∀ i, Monoid (S i)]
    (h : ∀ i, RegUReg (S i)) : RegUReg (∀ i, S i) := by
  rintro a ⟨x, hx⟩
  have hx' : ∀ i, a i * x i * a i = a i := fun i => congrFun hx i
  choose u hu using fun i => h i (a i) ⟨x i, hx' i⟩
  refine ⟨⟨fun i => (u i : S i), fun i => (↑(u i)⁻¹ : S i), ?_, ?_⟩, ?_⟩
  · funext i; exact (u i).val_inv
  · funext i; exact (u i).inv_val
  · funext i; exact hu i

/-- The opposite of a product ring is the product of the opposites, coordinatewise —
`op x ↦ (fun i => op (x.unop i))`. Only needed as a `MulEquiv` (multiplication reverses order on
both sides identically, so the underlying map is literally the identity on the level of
functions). -/
def piMulOppositeMulEquiv {ι : Type u} (S : ι → Type u) [∀ i, Mul (S i)] :
    (∀ i, S i)ᵐᵒᵖ ≃* ∀ i, (S i)ᵐᵒᵖ where
  toFun x i := MulOpposite.op (MulOpposite.unop x i)
  invFun y := MulOpposite.op (fun i => (y i).unop)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by funext i; exact MulOpposite.unop_injective rfl

/-- **Arbitrary products.** `IC (R i)` for every `i` gives `RegUReg (R i)ᵐᵒᵖ` (`IC.regUReg_op`),
hence `RegUReg (∀ i, (R i)ᵐᵒᵖ)` (`RegUReg.pi`), hence `RegUReg (∀ i, R i)ᵐᵒᵖ` (transport along
`piMulOppositeMulEquiv`), hence `IC (∀ i, R i)` (`regUReg_op_ic`). -/
@[dart_metaproperty]
theorem MP_6_P_158 : MP_6 P_158 := by
  dsimp [MP_6, P_158, RingProperty.left]
  intro ι _ R _ hR
  have h1 : ∀ i, RegUReg (R i)ᵐᵒᵖ := fun i => IC.regUReg_op (hR i)
  have h2 : RegUReg (∀ i, (R i)ᵐᵒᵖ) := RegUReg.pi h1
  exact regUReg_op_ic (RegUReg.of_mulEquiv (piMulOppositeMulEquiv R).symm h2)

@[dart_metaproperty]
theorem MP_5_P_158 : MP_5 P_158 := MP_5_of_MP_6 MP_6_P_158

/-- **Modular step.** If `P, Q ≤ N` are complementary *within* `N` (`P ⊓ Q = ⊥`, `P ⊔ Q = N`) and
`N, N'` are complementary in the whole module, then `P` and `Q ⊔ N'` are complementary in the
whole module. The nontrivial half is disjointness: `x ∈ P ⊓ (Q ⊔ N')` writes as `x = q + n'`
(`q ∈ Q`, `n' ∈ N'`); since `x, q ∈ N`, also `n' = x - q ∈ N`, so `n' ∈ N ⊓ N' = ⊥`, forcing
`x = q ∈ P ⊓ Q = ⊥`. -/
theorem isCompl_sup_of_le {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    {N N' P Q : Submodule R M} (hNN' : IsCompl N N') (hPN : P ≤ N) (hQN : Q ≤ N)
    (hPQbot : P ⊓ Q = ⊥) (hPQtop : P ⊔ Q = N) :
    IsCompl P (Q ⊔ N') := by
  constructor
  · rw [disjoint_iff]
    apply le_antisymm _ bot_le
    rintro x ⟨hxP, hxQN'⟩
    obtain ⟨q, hq, n', hn', rfl⟩ := Submodule.mem_sup.mp hxQN'
    have hxN : q + n' ∈ N := hPN hxP
    have hqN : q ∈ N := hQN hq
    have hn'N : n' ∈ N := by
      have heq : n' = (q + n') - q := by abel
      rw [heq]; exact N.sub_mem hxN hqN
    have hn'0 : n' = 0 := by
      have hd := hNN'.disjoint
      rw [disjoint_iff] at hd
      have hmem : n' ∈ N ⊓ N' := ⟨hn'N, hn'⟩
      rw [hd] at hmem
      exact hmem
    have hqP : q ∈ P := by rw [hn'0, add_zero] at hxP; exact hxP
    have hqbot : q ∈ P ⊓ Q := ⟨hqP, hq⟩
    rw [hPQbot] at hqbot
    simp [hqbot, hn'0]
  · rw [codisjoint_iff, ← sup_assoc, hPQtop]
    exact hNN'.sup_eq_top

/-- **A direct summand of an internally cancellable module is internally cancellable.** If
`M = N ⊕ N'` and `A, B ≤ N` with `A ⊕ B = N` and `A ≅ A'` (similarly `A', B' ≤ N`), then
(via `isCompl_sup_of_le`, applied with `P := B`, `Q := A`) `B` and `A ⊔ N'` are complementary in
`M`, and likewise `B'` and `A' ⊔ N'`. The evident isomorphism `(A ⊔ N') ≅ (A' ⊔ N')` (`φ` on `A`,
the identity on `N'`, glued via `prodEquivOfIsCompl`) then feeds `hM` directly to produce
`B ≅ B'` — no circularity, unlike naively pairing `N'` with `B`/`B'` instead. -/
theorem ICMod.of_isCompl {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    {N N' : Submodule R M} (hNN' : IsCompl N N') (hM : ICMod R M) :
    ICMod R N := by
  intro A B A' B' hAB hA'B' hiso
  set Av : Submodule R M := A.map N.subtype with hAv
  set Bv : Submodule R M := B.map N.subtype with hBv
  set A'v : Submodule R M := A'.map N.subtype with hA'v
  set B'v : Submodule R M := B'.map N.subtype with hB'v
  have hinj : Function.Injective (N.subtype) := Subtype.val_injective
  have hAle : Av ≤ N := Submodule.map_subtype_le N A
  have hBle : Bv ≤ N := Submodule.map_subtype_le N B
  have hA'le : A'v ≤ N := Submodule.map_subtype_le N A'
  have hB'le : B'v ≤ N := Submodule.map_subtype_le N B'
  have hABbot : Av ⊓ Bv = ⊥ := by
    rw [hAv, hBv, ← Submodule.map_inf N.subtype hinj, hAB.inf_eq_bot, Submodule.map_bot]
  have hABtop : Av ⊔ Bv = N := by
    rw [hAv, hBv, ← Submodule.map_sup, hAB.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hA'B'bot : A'v ⊓ B'v = ⊥ := by
    rw [hA'v, hB'v, ← Submodule.map_inf N.subtype hinj, hA'B'.inf_eq_bot, Submodule.map_bot]
  have hA'B'top : A'v ⊔ B'v = N := by
    rw [hA'v, hB'v, ← Submodule.map_sup, hA'B'.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]
  have hcompl1 : IsCompl (Av ⊔ N') Bv :=
    (isCompl_sup_of_le hNN' hBle hAle (by rwa [inf_comm]) (by rwa [sup_comm])).symm
  have hcompl2 : IsCompl (A'v ⊔ N') B'v :=
    (isCompl_sup_of_le hNN' hB'le hA'le (by rwa [inf_comm]) (by rwa [sup_comm])).symm
  obtain ⟨φ⟩ := hiso
  have hdisjA : Disjoint Av N' := hNN'.disjoint.mono_left hAle
  have hdisjA' : Disjoint A'v N' := hNN'.disjoint.mono_left hA'le
  have hdisjRangeA : Disjoint (LinearMap.range (Av.subtype)) (LinearMap.range (N'.subtype)) := by
    rw [Submodule.range_subtype, Submodule.range_subtype]; exact hdisjA
  have hdisjRangeA' : Disjoint (LinearMap.range (A'v.subtype)) (LinearMap.range (N'.subtype)) := by
    rw [Submodule.range_subtype, Submodule.range_subtype]; exact hdisjA'
  have hkerA : LinearMap.ker (Av.subtype.coprod N'.subtype) = ⊥ := by
    rw [LinearMap.ker_coprod_of_disjoint_range Av.subtype N'.subtype hdisjRangeA]
    simp
  have hkerA' : LinearMap.ker (A'v.subtype.coprod N'.subtype) = ⊥ := by
    rw [LinearMap.ker_coprod_of_disjoint_range A'v.subtype N'.subtype hdisjRangeA']
    simp
  have heqA : Av ⊔ N' = LinearMap.range (Av.subtype.coprod N'.subtype) :=
    Submodule.sup_eq_range Av N'
  have heqA' : A'v ⊔ N' = LinearMap.range (A'v.subtype.coprod N'.subtype) :=
    Submodule.sup_eq_range A'v N'
  set eA : (Av × N') ≃ₗ[R] ↥(Av ⊔ N') :=
    (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hkerA)).trans (LinearEquiv.ofEq _ _ heqA.symm)
  set eA' : (A'v × N') ≃ₗ[R] ↥(A'v ⊔ N') :=
    (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hkerA')).trans
      (LinearEquiv.ofEq _ _ heqA'.symm)
  set eBv : (B : Type u) ≃ₗ[R] Bv := Submodule.equivMapOfInjective N.subtype hinj B
  set eB'v : (B' : Type u) ≃ₗ[R] B'v := Submodule.equivMapOfInjective N.subtype hinj B'
  have eAv : (Av : Type u) ≃ₗ[R] A'v :=
    (Submodule.equivMapOfInjective N.subtype hinj A).symm.trans
      (φ.trans (Submodule.equivMapOfInjective N.subtype hinj A'))
  set Φ : (Av × N') ≃ₗ[R] (A'v × N') := eAv.prodCongr (LinearEquiv.refl R N')
  have hbig : (↥(Av ⊔ N') : Type u) ≃ₗ[R] ↥(A'v ⊔ N') := eA.symm.trans (Φ.trans eA')
  obtain ⟨ψ⟩ := hM (Av ⊔ N') Bv (A'v ⊔ N') B'v hcompl1 hcompl2 ⟨hbig⟩
  exact ⟨eBv.trans (ψ.trans eB'v.symm)⟩

/-- **The corner `eRe` for an arbitrary idempotent, matching DART's own strength** (Khurana–Lam,
Prop. 5.6, "Peirce corner rings" — the proof there is exactly this: `R_R = eR ⊕ (1-e)R`, so the
direct summand `(eR)_R` is IC by `ICMod.of_isCompl`; `End_R(Re) ≅ (eRe)ᵐᵒᵖ`
(`Corner.equivEndOp`, already unconditional on fullness) then transports `RegUReg` back to the
corner via Ehrlich's theorem both ways). -/
@[dart_metaproperty]
theorem MP_7_P_158 : MP_7 P_158 := by
  dsimp [MP_7, P_158, RingProperty.left]
  intro R _ e idem h
  have hcompl : IsCompl (Ideal.span ({e} : Set R)) (Ideal.span ({1 - e} : Set R)) :=
    isCompl_span_singleton_idempotent idem
  have hRe : ICMod R ↥(Ideal.span ({e} : Set R)) := ICMod.of_isCompl hcompl h
  have hEndOp : RegUReg (Module.End R ↥(Ideal.span ({e} : Set R)))ᵐᵒᵖ := hRe.regUReg_end.op
  have hCorner : RegUReg idem.Corner :=
    RegUReg.of_mulEquiv (Corner.equivEndOp idem).symm.toMulEquiv hEndOp
  exact regUReg_op_ic hCorner.op

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_158` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_158 : MP_8 P_158 := MP_8_of_MP_7 MP_7_P_158

/-- **Power series rings.** Khurana–Lam, Corollary 5.4(1): `S` is IC iff `S⟦X⟧` is IC; DART records
the direction `MP_14` needs (`S` IC ⟹ `S⟦X⟧` IC).

Khurana–Lam's own route is taken verbatim: `IC` is the elementwise condition `RegUReg`
(`ic_iff_regUReg`), which by Prop. 5.2(1) (`RegUReg.of_ker_le_jacobson`, proved in
`DartLean/Slop/Regular/EquivalentIdempotents.lean` from Lam's (21.21) lifting of *equivalences* of idempotents
along `J(R)`) descends along any surjection with kernel in the radical.  Here that surjection is
`PowerSeries.constantCoeff : R⟦X⟧ ↠ R`, split by `PowerSeries.C`, whose kernel — the ideal
generated by `X` — lies in `J(R⟦X⟧)` (`mem_jacobson_powerSeries`).

No idempotent ever has to be *lifted* through `constantCoeff`: the idempotents `ax`, `xa`
attached to a regular element already live in `R⟦X⟧`; only their equivalence is transported.
This is why `J ⊆ rad(R)` suffices and no nil/complete hypothesis is needed. -/
@[dart_metaproperty]
theorem MP_14_P_158 : MP_14 P_158 := by
  dsimp [MP_14, P_158, RingProperty.left]
  intro R _ h
  refine ic_iff_regUReg.mpr (RegUReg.of_ker_le_jacobson (PowerSeries.constantCoeff)
    (fun s => ⟨PowerSeries.C s, by simp⟩) (fun _ hf => mem_jacobson_powerSeries hf)
    (ic_iff_regUReg.mp h))

/-! ### Localizations (`MP_9`) -/

/-- **Every commutative ring is an IC ring.**  By `ic_iff_regUReg` it suffices that every von
Neumann regular element is *unit*-regular, and in a commutative ring an explicit unit is available:
if `a x a = a`, put `e := a x` (idempotent) and `u := x a x + (1 - e)`, whose inverse is
`a + (1 - e)`; then `a u a = a`.  This is the elementwise shadow of "in a commutative ring
`R = aR ⊕ ann(a)` splits canonically", and it is why the IC condition — genuinely restrictive for
noncommutative rings — is vacuous on the commutative side. -/
theorem P158.regUReg_of_comm {R : Type*} [CommRing R] : RegUReg R := by
  rintro a ⟨x, hx⟩
  refine ⟨⟨x * a * x + (1 - a * x), a + (1 - a * x), ?_, ?_⟩, ?_⟩
  · linear_combination (2 * x - x ^ 2 - 1) * hx
  · linear_combination (2 * x - x ^ 2 - 1) * hx
  · change a * (x * a * x + (1 - a * x)) * a = a
    linear_combination (a * x + 1 - a) * hx

/-- Every commutative ring satisfies DART's `PROP_000158`. -/
theorem P_158_of_isMulCommutative (R : Type*) [Ring R] (hc : IsMulCommutative R) :
    P_158 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ic_iff_regUReg.mpr P158.regUReg_of_comm

/-- **`MP_9` for `PROP_000158` (IC ring)** — DART-unrecorded (`METAPROP_000009` has no record for
`PROP_000158`).

Degenerate but real, like `MP_9_P_51`: `MP_9` only ever evaluates a property on **commutative**
rings, and every commutative ring is IC (`P_158_of_isMulCommutative`), so the hypothesis on `R` is
unused.  Khurana–Lam, *Rings with internal cancellation*, J. Algebra **284** (2005) 153–172, (1.2)
— internal cancellation is equivalent to "every regular element is unit-regular", and in a
commutative ring the unit `x a x + (1 - a x)` always works. -/
@[dart_metaproperty]
theorem MP_9_P_158 : MP_9 P_158 :=
  MP_9_of_forall_isMulCommutative P_158 P_158_of_isMulCommutative

/-! ### The centre (`MP_10`) -/

/-- **`MP_10` (centre) for `PROP_000158` (IC ring)** — DART-unrecorded (`METAPROP_000010` has no
record for `PROP_000158`).  This closes the `P_158` lead ("IC ring, module-theoretic not elementwise").

Degenerate but real, exactly like `MP_9_P_158`: `MP_10` evaluates the property only on the
**commutative** ring `Z(R)`, and every commutative ring is IC
(`P_158_of_isMulCommutative`, via Khurana-Lam's `ic_iff_regUReg` and the explicit unit
`x a x + (1 - a x)`), so the hypothesis on `R` is unused.  Khurana-Lam, *Rings with internal
cancellation*, J. Algebra **284** (2005) 153-172, (1.2). -/
@[dart_metaproperty]
theorem MP_10_P_158 : MP_10 P_158 :=
  MP_10_of_forall_isMulCommutative P_158 P_158_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property (IC) holds for every
commutative ring (`P_158_of_isMulCommutative`), this closes both DART-unrecorded pairs.  `MP_13`
is *not* free: the completion `NCAdicCompletion` of a noncommutative ring need not be commutative,
and it is refuted (`not_MP_13_P_158` in `MetaRefutations.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000158`).  Degenerate, exactly as `MP_9_P_158`/`MP_10_P_158`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_158 : MP_11 P_158 :=
  MP_11_of_forall_isMulCommutative P_158 P_158_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000158`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_158 : MP_15 P_158 :=
  MP_15_of_forall_isMulCommutative P_158 P_158_of_isMulCommutative

end DartLean
