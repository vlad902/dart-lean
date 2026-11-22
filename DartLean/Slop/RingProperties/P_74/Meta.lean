module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.RingTheorems.T_168
public import Mathlib.Algebra.Algebra.IsSimpleRing

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_74` (primitive: has a faithful simple left module)

DART records `MP_1` (Morita invariance), `MP_2` (matrix rings) and `MP_8` (the *full*-idempotent
corner `eRe`) for `PROP_000074` — notably *not* `MP_7` (the unconditional corner), unlike
`P_14`/`P_6`'s pattern above. `MP_2` is proved *directly* here (the column module `Mⁿ`, no Morita
theory), and `MP_1` is then free from `MP_2` + `MP_8` via `DartLean.Morita`'s
`MP_1_of_MP_2_and_MP_8`.

**The mathematics.** This is Lam, *A First Course in Noncommutative Rings*, Exercise 11.3: *"Let
`R` be a left primitive ring. Show that for any nonzero idempotent `e ∈ R`, the ring `A = eRe` is
also left primitive."* Lam's exercise needs only `e ≠ 0`, not fullness (`ReR = R`) — if `M` is the
faithful simple `R`-module witnessing primitivity, `eM ≠ 0` follows directly from `e ≠ 0` and
faithfulness alone (if `eM = 0` then `e` acts as the zero endomorphism of `M`, so `e = 0` by
faithfulness — no need to invoke `ReR = R` to relate `eM` back to all of `M`). So the module-
theoretic content below never uses fullness at all; fullness enters this file only in the exact
same role it plays in `P_2/Meta.lean`'s/`P_54/Meta.lean`'s `MP_8` proofs — forcing `e ≠ 0` (a full
idempotent cannot be `0`, since `TwoSidedIdeal.span {0} = ⊥ ≠ ⊤`). `MP_7` (unconditional, dropping
`e ≠ 0` too) is genuinely false: the corner of the *zero* idempotent is the zero ring, which has no
faithful simple module at all (its only module is `0`), so `P_74` fails there — matching DART's
restriction to `MP_8` exactly, and explaining why (unlike `P_14`/`P_6`) there is no stronger
unconditional fact to prove instead. -/

open scoped Matrix.Module in
/-- **Matrix rings.** Direct, no Morita theory: if `M` is a faithful simple left `R`-module then
the column space `Mⁿ` is a faithful simple left `Mₙ(R)`-module, for the action
`(A • v) i = ∑ j, A i j • v j` (Mathlib's `Matrix.Module.matrixModule`).

* *Simple*: a nonzero submodule `N ≤ Mⁿ` contains some `v` with `v j₀ ≠ 0`; then
  `Matrix.single i j₀ r • v = Pi.single i (r • v j₀)` (`Matrix.Module.single_smul`) lies in `N`,
  and `R ∙ (v j₀) = M` by simplicity of `M`, so `N` contains every `Pi.single i m`, hence every
  `w = ∑ i, Pi.single i (w i)`.
* *Faithful*: `(A • Pi.single j m) i = A i j • m`, so `A • v = B • v` for all `v` forces
  `A i j • m = B i j • m` for all `m`, i.e. `A i j = B i j` by faithfulness of `M`.

`0 < n` is essential (and used, via `Nonempty (Fin n)`): `M₀(R)` is the zero ring, which has no
faithful simple module. -/
@[dart_metaproperty]
theorem MP_2_P_74 : MP_2 P_74 := by
  dsimp [MP_2, P_74, RingProperty.left]
  intro R _ n hn h
  obtain ⟨M, _, _, hsimple, hfaithful⟩ := h
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnt : Nontrivial M := hsimple.nontrivial
  have : Inhabited (Fin n) := ⟨⟨0, hn⟩⟩
  have hntpi : Nontrivial (Fin n → M) := Pi.nontrivial
  have hSimpleOrder :
      IsSimpleOrder (Submodule (Matrix (Fin n) (Fin n) R) (Fin n → M)) := by
    refine { eq_bot_or_eq_top := fun N => ?_ }
    rcases eq_or_ne N ⊥ with hN | hN
    · exact Or.inl hN
    refine Or.inr ?_
    obtain ⟨v, hvN, hv0⟩ := (Submodule.ne_bot_iff N).mp hN
    obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv0
    have hspan : Submodule.span R {v j₀} = ⊤ :=
      (hsimple.toIsSimpleOrder.eq_bot_or_eq_top _).resolve_left (by
        simpa [Submodule.span_singleton_eq_bot] using hj₀)
    have hsingle : ∀ (i : Fin n) (m : M), Pi.single i m ∈ N := by
      intro i m
      have hm : m ∈ Submodule.span R {v j₀} := hspan ▸ Submodule.mem_top
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm
      have hmem := N.smul_mem (Matrix.single i j₀ r) hvN
      rwa [Matrix.Module.single_smul] at hmem
    ext w
    simp only [Submodule.mem_top, iff_true]
    rw [← Finset.univ_sum_single w]
    exact Submodule.sum_mem _ fun i _ => hsingle i (w i)
  have hFaithful : FaithfulSMul (Matrix (Fin n) (Fin n) R) (Fin n → M) := by
    refine ⟨fun {A B} hAB => ?_⟩
    ext i j
    refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
    have hij := congrFun (hAB (Pi.single j m)) i
    simpa [Matrix.Module.smul_apply, Pi.single_apply, Finset.sum_ite_eq'] using hij
  have := hSimpleOrder
  exact ⟨Fin n → M, inferInstance, inferInstance, ⟨⟩, hFaithful⟩

/-! ## The corner of a module: `eM` as an `eRe`-module

Mathlib's `IsIdempotentElem.Corner` (`DartLean/Slop/Matrix/Corner.lean`) only builds the corner *ring*
`eRe`; the corresponding "corner module" for a general `R`-module `M` is
built here, local to this file (the construction is generic in `M`, so it could be
pulled into `Corner.lean` if another property needs it). -/

namespace P74Corner

variable {R : Type u} [Ring R] {e : R} {M : Type u} [AddCommGroup M] [Module R M]

/-- The additive subgroup `eM = {e • m : m : M}` of `M`. -/
def eRange (_idem : IsIdempotentElem e) : AddSubgroup M where
  carrier := {m | ∃ m', e • m' = m}
  add_mem' := fun {a b} ⟨a', ha'⟩ ⟨b', hb'⟩ => ⟨a' + b', by rw [smul_add, ha', hb']⟩
  zero_mem' := ⟨0, smul_zero e⟩
  neg_mem' := fun {a} ⟨a', ha'⟩ => ⟨-a', by rw [smul_neg, ha']⟩

theorem smul_mem_eRange (idem : IsIdempotentElem e) (m : M) : e • m ∈ eRange (M := M) idem :=
  ⟨m, rfl⟩

/-- Every element of `eM` is fixed by `e`. -/
theorem eRange_fix (idem : IsIdempotentElem e) {m : M} (hm : m ∈ eRange (M := M) idem) :
    e • m = m := by
  obtain ⟨m', rfl⟩ := hm
  rw [← mul_smul, idem.eq]

/-- The natural `eRe`-action on `eM`: `q • m := q.1 • m`, landing back in `eM` since
`q.1 = e * q.1`. Bundled directly as a `Module` instance (not a separate `SMul` first) so the
`smul` field is shared by every other field's proof. -/
instance instModule (idem : IsIdempotentElem e) : Module idem.Corner (eRange (M := M) idem) where
  smul q m := ⟨q.val • (m : M), ⟨q.val • (m : M), by rw [← mul_smul, Corner.mul_val idem q]⟩⟩
  one_smul m := Subtype.ext (eRange_fix idem m.property)
  mul_smul q₁ q₂ m := Subtype.ext (by change (q₁.val * q₂.val) • (m : M) = q₁.val • (q₂.val • (m : M)); rw [mul_smul])
  smul_zero q := Subtype.ext (by change q.val • (0 : M) = 0; rw [smul_zero])
  smul_add q m₁ m₂ := Subtype.ext (by
    change q.val • ((m₁ : M) + (m₂ : M)) = q.val • (m₁ : M) + q.val • (m₂ : M)
    rw [smul_add])
  add_smul q₁ q₂ m := Subtype.ext (by
    change (q₁.val + q₂.val) • (m : M) = q₁.val • (m : M) + q₂.val • (m : M)
    rw [add_smul])
  zero_smul m := Subtype.ext (by change (0 : R) • (m : M) = 0; rw [zero_smul])

@[simp] theorem smul_val (idem : IsIdempotentElem e) (q : idem.Corner)
    (m : (eRange (M := M) idem)) : ((q • m : eRange (M := M) idem) : M) = q.val • (m : M) := rfl

end P74Corner

open P74Corner in
/-- **The full-idempotent corner.** Lam's Exercise 11.3 (see the module docstring above), formalized
via the `eM` construction above:
* `eM ≠ 0` from `e ≠ 0` (itself forced by fullness, as in `P_2`/`P_54`'s `MP_8`) and faithfulness.
* `eM` is a simple `eRe`-module: given a nonzero `eRe`-submodule `N ≤ eM`, the `R`-submodule of `M`
  spanned by (the image of) `N` is nonzero, hence all of `M` (simplicity of `M`); an induction over
  `Submodule.span_induction` — strengthened to the predicate `∀ s, e • (s • m) ∈ N` exactly as
  `Corner.proj_mem_of_mem_toIdeal` strengthens its own predicate with an extra universally
  quantified multiplier — shows `eM ⊆ N`, so `N = eM`.
* `eM` is faithful over `eRe`: `q.1 • m = q.1 • (e • m)` for *any* `m : M` (since `q.1 * e = q.1`),
  so agreement of two corner elements on all of `eM` forces agreement on all of `M`, hence equality
  by faithfulness of `M` over `R`. -/
@[dart_metaproperty]
theorem MP_8_P_74 : MP_8 P_74 := by
  dsimp [MP_8, P_74, RingProperty.left]
  intro R _ e idem hfull h
  obtain ⟨M, _, _, hsimple, hfaithful⟩ := h
  -- `R` is nontrivial: `M` is (`IsSimpleModule.nontrivial`), and a trivial `R` (`0 = 1`) forces
  -- every module over it to be trivial too.
  have hRnontrivial : Nontrivial R := by
    have := hsimple.nontrivial
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    obtain ⟨a, b, hab⟩ := exists_pair_ne M
    have h01 : (0 : R) = 1 := Subsingleton.elim 0 1
    exact hab (by
      calc a = (1 : R) • a := (one_smul R a).symm
        _ = (0 : R) • a := by rw [h01]
        _ = 0 := zero_smul R a
        _ = (0 : R) • b := (zero_smul R b).symm
        _ = (1 : R) • b := by rw [h01]
        _ = b := one_smul R b)
  -- `e ≠ 0`, from fullness.
  have he0 : e ≠ 0 := by
    intro he0
    have hspan_zero : TwoSidedIdeal.span ({0} : Set R) = ⊥ :=
      le_antisymm (TwoSidedIdeal.span_le.mpr (by simp)) bot_le
    have hbot_ne_top : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
      obtain ⟨x, hx⟩ := exists_ne (0 : R)
      intro heq
      exact hx (by simpa using (heq ▸ TwoSidedIdeal.mem_top R : x ∈ (⊥ : TwoSidedIdeal R)))
    rw [he0, hspan_zero] at hfull
    exact hbot_ne_top hfull
  -- `eM ≠ 0`, from `e ≠ 0` and faithfulness of `M`.
  obtain ⟨m₀, hm₀⟩ : ∃ m : M, e • m ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have he0' : e = 0 := FaithfulSMul.eq_of_smul_eq_smul (α := M) (fun m => by rw [hcon m, zero_smul])
    exact he0 he0'
  have hntrivial : Nontrivial (P74Corner.eRange (M := M) idem) :=
    ⟨⟨e • m₀, P74Corner.smul_mem_eRange idem m₀⟩, 0,
      fun heq => hm₀ (by simpa using congrArg Subtype.val heq)⟩
  -- Simplicity of `eM` over `eRe`.
  have hSimpleOrder : IsSimpleOrder (Submodule idem.Corner (P74Corner.eRange (M := M) idem)) := by
    refine { eq_bot_or_eq_top := fun N => ?_ }
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · refine Or.inr ?_
      obtain ⟨n₀, hn₀mem, hn₀ne⟩ := (Submodule.ne_bot_iff N).mp hN
      set NM : Set M := (fun x : P74Corner.eRange (M := M) idem => (x : M)) '' (N : Set _) with hNM
      set spanN : Submodule R M := Submodule.span R NM with hspanN
      have hspan_ne : spanN ≠ ⊥ := by
        intro hbot
        apply hn₀ne
        have hmem : (n₀ : M) ∈ spanN := Submodule.subset_span ⟨n₀, hn₀mem, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      have hspan_top : spanN = ⊤ := (hsimple.toIsSimpleOrder.eq_bot_or_eq_top spanN).resolve_left hspan_ne
      -- The strengthened predicate: `∀ s, e • (s • m)` is (the value of) some element of `N`.
      -- Strengthening with the extra universally quantified `s` mirrors
      -- `Corner.proj_mem_of_mem_toIdeal`'s own induction in `DartLean/Slop/Matrix/Corner.lean`.
      have hkey : ∀ m : M, ∀ s : R, ∃ q ∈ N, (q : M) = e • (s • m) := by
        have hmem_top : ∀ m : M, m ∈ spanN := fun m => hspan_top ▸ Submodule.mem_top
        intro m
        have hm := hmem_top m
        rw [hspanN] at hm
        induction hm using Submodule.span_induction with
        | mem x hx =>
            obtain ⟨n, hnmem, rfl⟩ := hx
            intro s
            have hnfix : e • (n : M) = (n : M) := P74Corner.eRange_fix idem n.property
            have heq : e • (s • (n : M)) = (Corner.proj idem s).val • (n : M) := by
              rw [Corner.proj_val]
              calc e • (s • (n : M)) = (e * s) • (n : M) := (mul_smul e s (n : M)).symm
                _ = (e * s) • (e • (n : M)) := congrArg (fun x => (e * s) • x) hnfix.symm
                _ = (e * s * e) • (n : M) := (mul_smul (e * s) e (n : M)).symm
            exact ⟨(Corner.proj idem s) • n, N.smul_mem _ hnmem,
              (P74Corner.smul_val idem (Corner.proj idem s) n).trans heq.symm⟩
        | zero => intro s; exact ⟨0, N.zero_mem, by simp⟩
        | add x y _ _ hx hy =>
            intro s
            obtain ⟨qx, hqxN, hqxeq⟩ := hx s
            obtain ⟨qy, hqyN, hqyeq⟩ := hy s
            refine ⟨qx + qy, N.add_mem hqxN hqyN, ?_⟩
            change (qx : M) + (qy : M) = e • (s • (x + y))
            rw [hqxeq, hqyeq, ← smul_add, ← smul_add]
        | smul a x _ hx =>
            intro s
            have hxa := hx (s * a)
            rwa [mul_smul] at hxa
      -- specialize at `s := 1`.
      ext x
      simp only [Submodule.mem_top, iff_true]
      obtain ⟨q, hqN, hqeq⟩ := hkey (x : M) 1
      rw [one_smul] at hqeq
      have hqx : q = x := Subtype.ext (hqeq.trans (P74Corner.eRange_fix idem x.property))
      rwa [hqx] at hqN
  -- Faithfulness of `eM` over `eRe`.
  have hFaithful : FaithfulSMul idem.Corner (P74Corner.eRange (M := M) idem) := by
    refine ⟨fun {q₁ q₂} hq => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := M) (fun m => ?_))⟩
    have h1 : q₁.val • m = q₁.val • (e • m) := by
      rw [← mul_smul, Corner.val_mul idem q₁]
    have h2 : q₂.val • m = q₂.val • (e • m) := by
      rw [← mul_smul, Corner.val_mul idem q₂]
    have hspec := hq (⟨e • m, P74Corner.smul_mem_eRange idem m⟩ : P74Corner.eRange (M := M) idem)
    have hspec' : q₁.val • (e • m) = q₂.val • (e • m) := by
      have hspecval := congrArg Subtype.val hspec
      rwa [P74Corner.smul_val, P74Corner.smul_val] at hspecval
    rw [h1, h2]
    exact hspec'
  have := hSimpleOrder
  have hIsSimpleModule : IsSimpleModule idem.Corner (P74Corner.eRange (M := M) idem) := ⟨⟩
  exact ⟨P74Corner.eRange (M := M) idem, inferInstance, inferInstance, hIsSimpleModule, hFaithful⟩

/-- **Morita invariance.** Free from `MP_2_P_74`/`MP_8_P_74` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_74 : MP_1 P_74 := MP_1_of_MP_2_and_MP_8 MP_2_P_74 MP_8_P_74

theorem P_74_qWitness : P_74.left QWitness.{u} := by
  dsimp [P_74]
  exact ⟨QWitness.{u}, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000074`).

The "commutative shadow" test: `MP_9` only ever evaluates a property on *commutative*
rings, and a commutative left primitive ring is a **field** — this repo's own `T_168`
(`LOG_000168`, Jacobson's density theorem specialized: a faithful simple module over a
commutative ring makes it a division ring).  A localization of a field with
`Nontrivial (Localization S)` is the field itself (`0 ∉ S`, so `S` consists of units and
`IsLocalization.atUnits` gives a ring isomorphism), and `P_74.well_defined` transports the
property across it.

As in `MP_9_P_2`/`MP_9_P_3`/`MP_9_P_17`, **`MP_9_of_isField` is inapplicable**: its hypothesis
`P → IsField` quantifies over *all* rings, and `M₂(k)` is left primitive without being a field.
Lam, *A First Course in Noncommutative Rings*, GTM **131**, §11. -/
@[dart_metaproperty]
theorem MP_9_P_74 : MP_9 P_74 := by
  dsimp [MP_9, P_74, RingProperty.left]
  intro R _ S _ h
  have hcomm : P_1 R := ⟨⟨fun a b => mul_comm a b⟩⟩
  have hdr : IsDivisionRing R := T_168 ⟨hcomm, Or.inl h⟩
  have hnt : Nontrivial R := hdr.nontrivial
  have hfield : IsField R := by
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    obtain ⟨u, hu⟩ := hdr.forall_isUnit a ha
    exact ⟨(↑u⁻¹ : R), by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  exact P_74.well_defined
    (IsLocalization.atUnits R S (S := Localization S)
      (le_isUnit_submonoid_of_isField hfield S)).toRingEquiv h

end DartLean
