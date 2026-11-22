module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_45.Meta
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingTheorems.T_242

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_46` (π-regular rings)

DART records only `MP_4` (quotient rings, `P_46 ==> P_47`, DART logic). The witness for π-regular
of a preimage pushes forward through *any* ring hom (surjective or not, on the relevant elements),
so this is proved directly from the predicate itself rather than factoring through `P_47`'s
matching `MP_4` fact: knowing quotients-of-*exchange*-rings are exchange (`MP_4_P_47`) says
nothing about π-regularity of the quotient, since π-regular is a strictly stronger, purely
algebraic condition that has nothing to do with the exchange machinery. The direct argument below
is a one-liner, strictly shorter than routing through `P_47` would have been (which offers no
usable bridge for this predicate at all). -/

/-- **Quotients of π-regular rings are π-regular.** Push the witness `x, n` for a preimage `a` of
`ā` forward along the (surjective) quotient map: `MP_4`'s hypothesis `I ≠ ⊤` is never used. -/
@[dart_metaproperty]
theorem MP_4_P_46 : MP_4 P_46 := by
  dsimp [MP_4, P_46, RingProperty.left]
  intro R _ I _ hR ā
  obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective ā
  obtain ⟨x, n, hn, hx⟩ := hR a
  refine ⟨I.ringCon.mk' x, n, hn, ?_⟩
  have := congrArg I.ringCon.mk' hx
  simpa using this

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000046`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_46` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_46 : MP_7 P_46 := by
  dsimp [MP_7, P_46, RingProperty.left]
  intro R _ e he h q
  obtain ⟨x, n, hn, hx⟩ := h q.val
  have h1 : q.val ^ n * e = q.val ^ n := by
    rw [← Corner.coe_pow he q n hn]; exact Corner.coe_mul_e he _
  have h2 : e * q.val ^ n = q.val ^ n := by
    rw [← Corner.coe_pow he q n hn]; exact Corner.e_mul_coe he _
  refine ⟨Corner.embed he x, n, hn, Corner.val_inj he ?_⟩
  rw [Corner.coe_mul, Corner.coe_mul, Corner.coe_embed, Corner.coe_pow he q n hn]
  calc q.val ^ n * (e * x * e) * q.val ^ n
      = ((q.val ^ n * e) * x) * (e * q.val ^ n) := by simp only [mul_assoc]
    _ = q.val ^ n * x * q.val ^ n := by rw [h1, h2]
    _ = q.val ^ n := hx

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000046`).

If `q.1 ^ n * x * q.1 ^ n = q.1 ^ n` in `R`, then `e * x * e` works in the corner: `q.1 ^ n` is a
corner element (for `n > 0`), so it absorbs `e` on both sides and the two extra `e`'s cancel.
(The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_46 : MP_8 P_46 := MP_8_of_MP_7 MP_7_P_46

/-- **The centre of a π-regular ring is π-regular.**  DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000046`).

The proof is one line of real content on top of `Center.exists_central_weakInverse`
(`DartLean/Slop/RingProperties/P_24/Center.lean`): for a central `z`, the element `c = zⁿ`
supplied by π-regularity of `R` is **central and von Neumann regular**, and a central regular
element always has a *central* weak inverse, which is exactly the witness `Z(R)` needs.

Compare U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209–232, Cor. 4.3(ii)
("a semi-invariant subring of a π-regular ring is π-regular"; `Z(R) = Cent_R(R)` is
semi-invariant by his Prop. 3.1(b)).  First's "π-regular" is the *strong* notion, i.e. `P_45`
(his footnote 2), so `MP_10_P_45` below is literally his corollary; this weak-π-regular version
does not follow from it, but the elementary argument covers both. -/
@[dart_metaproperty]
theorem MP_10_P_46 : MP_10 P_46 := by
  dsimp [MP_10, P_46, RingProperty.left]
  intro R _ h a
  obtain ⟨x, n, hn, hx⟩ := h (a : R)
  have hc : ∀ g : R, g * ((a : R) ^ n) = ((a : R) ^ n) * g := fun g ↦
    Subring.mem_center_iff.mp (pow_mem a.property n) g
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hc hx.symm
  refine ⟨v, n, hn, ?_⟩
  apply Subtype.ext
  push_cast
  exact hv.symm

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000046`).

The same bridge again, one rewrite deeper than `MP_9_P_45`: over a *commutative* ring
`π`-regularity already implies strong `π`-regularity, because `aⁿ = aⁿ x aⁿ = a²ⁿ x` exhibits
`aⁿ = aⁿ⁺¹ (aⁿ⁻¹ x)`.  So `algebraMap R (Localization S)` is surjective
(`surjective_algebraMap_localization_of_forall_pow_eq`) and `MP_9` collapses into `MP_4`, which
is immediate for a palindromic elementwise identity.  Goodearl Ch. 3. -/
@[dart_metaproperty]
theorem MP_9_P_46 : MP_9 P_46 := by
  dsimp [MP_9, P_46, RingProperty.left]
  intro R _ S _ h
  have hsurj : Function.Surjective (algebraMap R (Localization S)) :=
    surjective_algebraMap_localization_of_forall_pow_eq S fun s => by
      obtain ⟨x, n, hn, hx⟩ := h s
      refine ⟨n, s ^ (n - 1) * x, ?_⟩
      have hnn : n + 1 + (n - 1) = n + n := by omega
      calc s ^ n = s ^ n * x * s ^ n := hx.symm
        _ = s ^ (n + n) * x := by ring
        _ = s ^ (n + 1 + (n - 1)) * x := by rw [hnn]
        _ = s ^ (n + 1) * (s ^ (n - 1) * x) := by rw [pow_add, mul_assoc]
  intro z
  obtain ⟨a, rfl⟩ := hsurj z
  obtain ⟨x, n, hn, hx⟩ := h a
  exact ⟨algebraMap R _ x, n, hn, by rw [← map_pow, ← map_mul, ← map_mul, hx]⟩

/-- **`MP_11` (locality) holds for `P_46`** (π-regular), DART-unrecorded.  On a
commutative ring π-regular = strongly π-regular (`T_242`, `T_125`), and the latter is stalk-local
(`MP_11_P_45`). -/
@[dart_metaproperty]
theorem MP_11_P_46 : MP_11.{u} P_46 := by
  intro R _ _ H
  exact T_125 (MP_11_P_45 (R := R) fun 𝔭 _ => T_242 ⟨H 𝔭, ⟨⟨mul_comm⟩⟩⟩)

end DartLean
