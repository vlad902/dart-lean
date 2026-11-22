module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank
public import DartLean.Slop.Rings.R_119.Subsets
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.Rings.R_119.Dual
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_119.LeftIdeals
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Rings.R_119.P_163
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_119.Shift

@[expose] public section

/-! # `R_119`: ring-property facts

Proofs of `P_m` facts about `R_119` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000041` (Dedekind finite) as **false** for `RING_000119`: `x·y = 1` but
`y·x ≠ 1` (the shift representation `R_119.rep` sends `y·x` to an operator killing `e₀`).
This is Jacobson's original example. -/
@[dart_ring_property]
theorem not_P_41_R_119 : ¬ P_41 R_119 := by
  dsimp [P_41]
  intro h
  exact R_119.y_mul_x_ne_one (h.mul_eq_one_symm R_119.x_mul_y)

end

section

/-- DART records `PROP_000044` (invariant basis number) as **true** for `RING_000119`, with reason
*"It admits a map to `k[x,x⁻¹]`, which has IBN, therefore it has IBN"*.

`invariantBasisNumber_of_ringHom` is exactly that argument (and needs no surjectivity), so any
ring hom to a ring with IBN will do; we use the dual-number quotient `R_119 → ℚ[ε]`, a nontrivial
commutative ring. -/
@[dart_ring_property]
theorem P_44_R_119 : P_44 R_119 :=
  invariantBasisNumber_of_ringHom (R_119.toDual : R_119 →+* DualNumber ℚ)

end

section

/-! ### `PROP_000067` (Bézout) for `RING_000119`, both sides

Cf. Abrams–Mantese–Tonolo (Leavitt path algebras are Bézout) and Gerritzen.  The
proof here is elementary (`R_119/LeftIdeals.lean`).  For `a, b`, `exists_generator` applied to
`R a + R b` gives `d` in it with `k₁ = a − g d ∈ FM`, `k₂ = b − h d ∈ FM`, so
`R a + R b = R d + R k₁ + R k₂`.  And for `k ∈ FM` with `xᴺ k = 0`,
`R c + R k = R (yᴺ c + k)`: `xᴺ (yᴺ c + k) = c` and `(1 − yᴺ xᴺ)(yᴺ c + k) = k`.
The right-hand cell follows from the involution `x ↔ y` (`PROP_000163`). -/

namespace R_119

open R_119

theorem span_pair_principal (a b : R_119) :
    ∃ c : R_119, Ideal.span {a} ⊔ Ideal.span {b} = Ideal.span {c} := by
  set I := Ideal.span {a} ⊔ Ideal.span {b}
  have haI : a ∈ I := Submodule.mem_sup_left (Ideal.mem_span_singleton_self a)
  have hbI : b ∈ I := Submodule.mem_sup_right (Ideal.mem_span_singleton_self b)
  obtain ⟨d, hdI, hgen, -⟩ := exists_generator I
  obtain ⟨g, hg⟩ := hgen a haI
  obtain ⟨h, hh⟩ := hgen b hbI
  obtain ⟨c₁, hc₁⟩ := span_sup_span_eq_of_mem_FM d hg
  obtain ⟨c₂, hc₂⟩ := span_sup_span_eq_of_mem_FM c₁ hh
  refine ⟨c₂, ?_⟩
  rw [← hc₂, ← hc₁]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have := Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Ideal.mem_span_singleton_self (a - g * d)))) (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Ideal.mul_mem_left _ g (Ideal.mem_span_singleton_self d))) :
          g * d ∈ Ideal.span {d} ⊔ Ideal.span {a - g * d} ⊔ Ideal.span {b - h * d})
      rwa [sub_add_cancel] at this
    · rw [Ideal.span_singleton_le_iff_mem]
      have := Submodule.add_mem _ (Submodule.mem_sup_right
        (Ideal.mem_span_singleton_self (b - h * d))) (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Ideal.mul_mem_left _ h (Ideal.mem_span_singleton_self d))) :
          h * d ∈ Ideal.span {d} ⊔ Ideal.span {a - g * d} ⊔ Ideal.span {b - h * d})
      rwa [sub_add_cancel] at this
  · refine sup_le (sup_le ?_ ?_) ?_ <;> rw [Ideal.span_singleton_le_iff_mem]
    · exact hdI
    · exact I.sub_mem haI (I.mul_mem_left _ hdI)
    · exact I.sub_mem hbI (I.mul_mem_left _ hdI)

end R_119

/-- **`RING_000119` is left Bézout** (`PROP_000067`, `has_on_left`). -/
@[dart_ring_property]
theorem P_67_left_R_119 : P_67.left R_119 where
  isPrincipal_of_FG I hI := by
    refine Submodule.fg_induction (motive := fun J _ => (J : Ideal R_119).IsPrincipal)
      (fun x => ⟨⟨x, rfl⟩⟩) ?_ I hI
    rintro _ _ _ _ ⟨⟨a, rfl⟩⟩ ⟨⟨b, rfl⟩⟩
    obtain ⟨c, hc⟩ := R_119.span_pair_principal a b
    exact ⟨⟨c, hc⟩⟩

attribute [local instance] R_119.instStarRing119 in
/-- **`RING_000119` is right Bézout** (`PROP_000067`, right): the left-hand cell transported
along the involution `x ↔ y`. -/
@[dart_ring_property]
theorem P_67_right_R_119 : P_67.right R_119 :=
  P_67.well_defined (starRingEquiv : R_119 ≃+* R_119ᵐᵒᵖ) P_67_left_R_119

end

section

/-! ### `PROP_000070` (hereditary) for `RING_000119`, both sides

Cf. Ara–Moreno–Pardo (`gl.dim L_K(E) ≤ 1` for Leavitt path algebras of finite
graphs, via Bergman's coproduct theorem).  This proof is elementary instead
(`R_119/LeftIdeals.lean`): a left ideal `I` of `R = ℚ⟨x, y⟩/(xy − 1)` is `R d + (I ∩ FM)` with
`FM` the socle and either `d ∈ FM` (then `I ⊆ FM` is semisimple and a sum of minimal left ideals
`R f`, `f² = f`) or `d` right regular.  In the second case take a complement `K` of
`R d ∩ FM` inside the semisimple module `I ∩ FM`; then `I = R d ⊕ K ≅ R × K`.  The right-hand
cell follows from the involution `x ↔ y` (`PROP_000163`). -/

namespace R_119

open R_119

end R_119

open R_119 R_119 in
/-- **`RING_000119` is left hereditary** (`PROP_000070`, left). -/
@[dart_ring_property]
theorem P_70_left_R_119 : P_70.left R_119 := by
  intro I
  obtain ⟨d, hdI, hgen, hd⟩ := exists_generator I
  rcases hd with hdFM | hreg
  · refine projective_of_le_FM fun z hz => ?_
    obtain ⟨r, hr⟩ := hgen z hz
    have := FM.add_mem hr (FM.mul_mem_left r hdFM)
    rwa [sub_add_cancel] at this
  · set I₀ : Ideal R_119 := I ⊓ FM
    have : IsSemisimpleModule R_119 I₀ := isSemisimpleModule_of_le_FM inf_le_right
    set A : Submodule R_119 I₀ := Submodule.comap (Submodule.subtype I₀) (Ideal.span {d} ⊓ FM)
    obtain ⟨B, hAB⟩ := exists_isCompl A
    set K : Ideal R_119 := Submodule.map (Submodule.subtype I₀) B
    have hKI₀ : K ≤ I₀ := Submodule.map_subtype_le _ _
    have hdisj : ∀ w ∈ Ideal.span {d}, w ∈ K → w = 0 := by
      rintro w hw ⟨k, hkB, rfl⟩
      have hkA : k ∈ A := Submodule.mem_comap.mpr ⟨hw, (hKI₀ ⟨k, hkB, rfl⟩).2⟩
      have : k ∈ A ⊓ B := ⟨hkA, hkB⟩
      rw [hAB.inf_eq_bot] at this
      rw [(Submodule.mem_bot _).mp this]
      rfl
    have hsplit : ∀ w ∈ I₀, ∃ r : R_119, ∃ k ∈ K, w = r * d + k := by
      intro w hw
      have : (⟨w, hw⟩ : I₀) ∈ A ⊔ B := hAB.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp this
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_comap.mp ha).1
      refine ⟨r, b, ⟨b, hb, rfl⟩, ?_⟩
      have h2 : (a : R_119) + b = w := congrArg Subtype.val hab
      rw [← h2, hr]
      rfl
    have hKI : K ≤ I := hKI₀.trans inf_le_left
    have hmem : ∀ p : R_119 × K, p.1 * d + (p.2 : R_119) ∈ I := fun p =>
      I.add_mem (I.mul_mem_left _ hdI) (hKI p.2.property)
    let g : (R_119 × K) →ₗ[R_119] I :=
      LinearMap.codRestrict I ((LinearMap.toSpanSingleton R_119 R_119 d).coprod K.subtype)
        (fun p => by simpa using hmem p)
    have hg : ∀ p, (g p : R_119) = p.1 * d + p.2 := fun p => by simp [g]
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨r, k⟩ hp
      have h0 : r * d + k = 0 := by
        have := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
        rwa [hg] at this
      have hk : (k : R_119) = -(r * d) := eq_neg_of_add_eq_zero_right h0
      have hneg : -(r * d) ∈ K := hk ▸ k.property
      have hrd : r * d = 0 := by
        have := hdisj _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self d))
          (by simpa using K.neg_mem hneg)
        exact this
      have hr : r = 0 := hreg r hrd
      have hk0 : k = 0 := Subtype.ext (by rw [hk, hrd, neg_zero]; rfl)
      rw [hr, hk0]
      rfl
    have hsurj : Function.Surjective g := by
      rintro ⟨z, hz⟩
      obtain ⟨r, hr⟩ := hgen z hz
      obtain ⟨r', k, hk, hw⟩ := hsplit _ ⟨I.sub_mem hz (I.mul_mem_left _ hdI), hr⟩
      refine ⟨(r + r', ⟨k, hk⟩), Subtype.ext ?_⟩
      rw [hg, add_mul, add_assoc, ← hw, add_sub_cancel]
    have := projective_of_le_FM (hKI₀.trans inf_le_right)
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)

attribute [local instance] R_119.instStarRing119 in
/-- **`RING_000119` is right hereditary** (`PROP_000070`, `has_on_right`): the left-hand cell
transported along the involution `x ↔ y`. -/
@[dart_ring_property]
theorem P_70_right_R_119 : P_70.right R_119 :=
  P_70.well_defined (starRingEquiv : R_119 ≃+* R_119ᵐᵒᵖ) P_70_left_R_119

end

section

/-- The Toeplitz module `V = ℕ →₀ ℚ` as an `R_119`-module, via `R_119.rep`.

Deliberately a `def` and not an `instance`: `ℕ →₀ ℚ` already carries plenty of module structures
and there is no reason to let this one participate in unrelated instance search. -/
@[instance_reducible]
noncomputable def R_119ToeplitzModule : Module R_119 (ℕ →₀ ℚ) :=
  Module.compHom _ (R_119.rep : R_119 →+* Module.End ℚ (ℕ →₀ ℚ))

/-- DART records `PROP_000074` (primitive) as **true** for `RING_000119` on the left, with a
citation (`CITE_000394` — Lam, *A First Course in Noncommutative Rings*, §11), the right side
being deduced from it.

Per this repo's left-handed convention `P_74 R` is "there is a faithful simple *left* module".
The witness is the Toeplitz module `V = ℕ →₀ ℚ` of `R_119.rep`:

* **simple**, because the action is transitive on `V \ {0}` (`R_119.NF.exists_rep_eq`: `xᵐ`
  collapses a nonzero vector to a multiple of `e₀` and `∑ₖ vₖ yᵏ` expands `e₀` to anything);
* **faithful**, because `R_119.rep` is injective (`R_119.NF.rep_injective`), which is what the
  normal form `yⁱxʲ` in `DartLean/Slop/Rings/R_119/NormalForm.lean` is for. -/
@[dart_ring_property]
theorem P_74_left_R_119 : P_74.left R_119 := by
  let inst : Module R_119 (ℕ →₀ ℚ) := R_119ToeplitzModule
  have hnt : Nontrivial (Submodule R_119 (ℕ →₀ ℚ)) := by
    refine ⟨⊥, ⊤, fun hbt => ?_⟩
    have hmem : (Finsupp.single (0 : ℕ) (1 : ℚ)) ∈ (⊥ : Submodule R_119 (ℕ →₀ ℚ)) := by
      rw [hbt]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) hmem
  have hso : IsSimpleOrder (Submodule R_119 (ℕ →₀ ℚ)) := by
    refine { eq_bot_or_eq_top := fun p => ?_ }
    by_cases hp : p = ⊥
    · exact Or.inl hp
    · right
      obtain ⟨w, hwp, hw0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hp)
      rw [Submodule.mem_bot] at hw0
      refine eq_top_iff.mpr fun v _ => ?_
      obtain ⟨a, ha⟩ := R_119.NF.exists_rep_eq w v hw0
      have hav : a • w = v := ha
      exact hav ▸ p.smul_mem a hwp
  have hsimple : IsSimpleModule R_119 (ℕ →₀ ℚ) := ⟨⟩
  have hfaithful : FaithfulSMul R_119 (ℕ →₀ ℚ) :=
    ⟨fun {_ _} h => R_119.NF.rep_injective (LinearMap.ext fun v => h v)⟩
  exact ⟨ℕ →₀ ℚ, inferInstance, inst, hsimple, hfaithful⟩

/-- The right-handed half of DART's `PROP_000074` for `RING_000119`, which DART deduces from the
left one.  Here it is transported along the involution `x ↔ y` (`P_163_R_119`), which gives a
ring isomorphism `R_119 ≃+* R_119ᵐᵒᵖ`. -/
theorem P_74_R_119_right : P_74.right R_119 := by
  obtain ⟨sr⟩ := P_163_R_119
  let := sr
  exact P_74.well_defined (starRingEquiv (R := R_119)) P_74_left_R_119

end

section

open R_119.NF R_119 R_119.Shift

/-! ### `RING_000119` is not an Ore ring (`PROP_000094`)

In the faithful Toeplitz representation on `V = ℚ^{(ℕ)}`, `s = 1 + y` acts as `1 + R`, injective,
and `1 + x = s*` as `1 + L`, injective, so `s` is regular.  The image of `1 + R` lies in the kernel
of `φ(v) = Σ (−1)ⁱ vᵢ`.  For `e = 1 − yx = E₀₀` and a regular `t`, `e t ≠ 0` has a nonzero column,
which is `c e₀` with `c ≠ 0`, so `φ` does not kill it; but every column of `s b` lies in `ker φ`.
Hence `e t ≠ s b`: `R_119` is not right Ore.  Mathlib's `OreSet` is the left condition; applying
the involution `x ↔ y` (`star`, fixing `e`) to `t' e = b (1 + x)` gives the right-hand
failure. -/

namespace R_119

attribute [local instance] R_119.instStarRing119

theorem rep_one_add_y (b : R_119) (w : ℕ →₀ ℚ) :
    R_119.rep ((1 + R_119.y) * b) w = R_119.rep b w + R_119.shiftR (R_119.rep b w) := by
  simp [map_mul, map_add, R_119.rep_y, mul_apply_eq_comp]

theorem rep_one_add_x (b : R_119) (w : ℕ →₀ ℚ) :
    R_119.rep ((1 + R_119.x) * b) w = R_119.rep b w + R_119.shiftL (R_119.rep b w) := by
  simp [map_mul, map_add, R_119.rep_x, mul_apply_eq_comp]

theorem eq_zero_of_rep_apply {z : R_119} (h : ∀ w, R_119.rep z w = 0) : z = 0 :=
  rep_injective (by rw [map_zero]; exact LinearMap.ext h)

theorem star_mem_nonZeroDivisors {t : R_119} (ht : t ∈ nonZeroDivisors R_119) :
    star t ∈ nonZeroDivisors R_119 := by
  rw [mem_nonZeroDivisors_iff] at ht ⊢
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have := ht.2 (star z) (by rw [← star_star t, ← star_mul, hz, star_zero])
    rw [← star_star z, this, star_zero]
  · have := ht.1 (star z) (by rw [← star_star t, ← star_mul, hz, star_zero])
    rw [← star_star z, this, star_zero]

theorem star_one_add_y : star (1 + R_119.y) = 1 + R_119.x := by
  rw [star_add, star_one, star_y_119]

theorem one_add_y_mem : (1 + R_119.y) ∈ nonZeroDivisors R_119 := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz => eq_zero_of_rep_apply fun w => ?_, fun z hz => ?_⟩
  · exact one_add_shiftR_injective (by rw [← rep_one_add_y, hz, map_zero, LinearMap.zero_apply])
  · have h2 : (1 + R_119.x) * star z = 0 := by
      rw [← star_one_add_y, ← star_mul, hz, star_zero]
    have : star z = 0 := eq_zero_of_rep_apply fun w =>
      one_add_shiftL_injective (by rw [← rep_one_add_x, h2, map_zero, LinearMap.zero_apply])
    rw [← star_star z, this, star_zero]

/-- **The right Ore condition fails** for `e = 1 − yx` and `s = 1 + y`. -/
theorem e_mul_ne {t b : R_119} (ht : t ∈ nonZeroDivisors R_119) :
    e * t ≠ (1 + R_119.y) * b := by
  intro h
  have hne : e * t ≠ 0 := fun h0 => by
    have := (mem_nonZeroDivisors_iff.mp ht).2 e h0
    exact E_ne_zero 0 0 (by rw [E_zero_zero]; exact this)
  have hrep : R_119.rep (e * t) ≠ 0 := fun h0 => hne (rep_injective (by rw [h0, map_zero]))
  obtain ⟨j, hj⟩ := ScalarFR.exists_col_ne hrep
  have hcol : R_119.rep (e * t) (Finsupp.single j 1)
      = Finsupp.single 0 (R_119.rep t (Finsupp.single j 1) 0) := by
    rw [map_mul, mul_apply_eq_comp, ← E_zero_zero, rep_E_diag_apply]
  have hφ : φ (R_119.rep (e * t) (Finsupp.single j 1)) ≠ 0 := by
    rw [hcol, φ_single, pow_zero, mul_one]
    intro h0
    rw [hcol, h0, Finsupp.single_zero] at hj
    exact hj rfl
  rw [h, rep_one_add_y, φ_one_add_shiftR] at hφ
  exact hφ rfl

end R_119

attribute [local instance] R_119.instStarRing119

/-- **`RING_000119` is not (left) Ore** (`PROP_000094`). -/
@[dart_ring_property]
theorem not_P_94_left_R_119 : ¬ P_94.left R_119 := by
  rintro ⟨inst⟩
  have hs : (1 + R_119.x) ∈ nonZeroDivisors R_119 := by
    rw [← R_119.star_one_add_y]
    exact R_119.star_mem_nonZeroDivisors R_119.one_add_y_mem
  set s0 : nonZeroDivisors R_119 := ⟨1 + R_119.x, hs⟩
  have key : (inst.oreDenom e s0 : R_119) * e = inst.oreNum e s0 * (1 + R_119.x) :=
    inst.ore_eq e s0
  have h2 := congrArg star key
  rw [star_mul, star_mul, star_e_119, star_add, star_one, star_x_119] at h2
  exact R_119.e_mul_ne (R_119.star_mem_nonZeroDivisors (inst.oreDenom e s0).property) h2

end

section

open R_119.NF R_119 EndFinsupp

/-! ### `RING_000119` is compressible (`PROP_000144`)

The rank-one argument: the Toeplitz representation `R_119 → End_ℚ(ℚ^{(ℕ)})` is faithful
(`R_119.NF.rep_injective`) and its image contains every rank-one column map `v ↦ v_i w`: it is
`Σ_k w_k E_{k i}` with the matrix units `E_{k i} = yᵏ(1 − yx)xⁱ`.  `ScalarFR.p144` applies. -/

namespace R_119

theorem rankOne_add (i : ℕ) (w w' : ℕ →₀ ℚ) : rankOne i (w + w') = rankOne i w + rankOne i w' := by
  ext v; simp [smul_add]

theorem rankOne_zero (i : ℕ) : rankOne i (0 : ℕ →₀ ℚ) = 0 := by
  ext v; simp

theorem exists_rankOne (i : ℕ) (w : ℕ →₀ ℚ) : ∃ a : R_119, R_119.rep a = rankOne i w := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, rankOne_zero]⟩
  | add w w' hw hw' =>
    obtain ⟨a, ha⟩ := hw
    obtain ⟨b, hb⟩ := hw'
    exact ⟨a + b, by rw [map_add, ha, hb, rankOne_add]⟩
  | single k c =>
    refine ⟨c • E k i, Finsupp.lhom_ext fun n d => ?_⟩
    rw [map_smul, LinearMap.smul_apply, rep_E_single, rankOne_apply]
    by_cases h : n = i
    · subst h; simp [Finsupp.smul_single, mul_comm]
    · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]

end R_119

/-- **`RING_000119` is compressible** (`PROP_000144`). -/
@[dart_ring_property]
theorem P_144_R_119 : P_144 R_119 :=
  ScalarFR.p144 R_119.rep rep_injective R_119.exists_rankOne

end

section

open R_119.NF R_119 EndFinsupp

/-! ### `RING_000119` is not left simple-injective (`PROP_000107`)

In the Toeplitz representation the socle `FM = span{E_ij}` consists of operators with finitely many
nonzero columns (`col_finite`).  `f : FM → R`, `f(s) = Σ_j s E_{j0}` is the element acting as the
rank-one map `v ↦ v₀ · u(s)` with `u(s) = Σ_j s(e_j)` (a finite sum); it is left `R`-linear, its image
is the minimal left ideal `R E₀₀`, and `f(E_jj) = E_j0`.  An extension `r ↦ r c` would give
`E_jj c = E_j0` for every `j`, i.e. the vector `c(e₀)` has every coordinate equal to `1` — impossible
in `ℚ^{(ℕ)}`. -/

namespace R_119

/-- The columns of an element of the socle are eventually zero. -/
theorem col_finite {s : R_119} (hs : s ∈ FM) :
    (Function.support fun j : ℕ => R_119.rep s (Finsupp.single j 1)).Finite := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    refine (Set.finite_singleton j).subset fun n hn => ?_
    by_contra h
    exact hn (by simp only [rep_E_single]; exact ite_eq_right h)
  | zero => simp
  | add x y _ _ hx hy =>
    refine (hx.union hy).subset fun n hn => ?_
    simp only [map_add, LinearMap.add_apply] at hn
    exact Function.support_add _ _ hn
  | smul a x _ hx =>
    refine hx.subset fun n hn => ?_
    simp only [smul_eq_mul, map_mul, mul_apply_eq_comp] at hn
    intro h
    exact hn (by simp only at h ⊢; rw [h, map_zero])

/-- `u(s) = Σ_j s(e_j)`. -/
noncomputable def u (s : R_119) : ℕ →₀ ℚ := ∑ᶠ j, R_119.rep s (Finsupp.single j 1)

/-- The element acting as `v ↦ v₀ · w`. -/
noncomputable def g (w : ℕ →₀ ℚ) : R_119 := w.sum fun k c => c • E k 0

theorem g_add (w w' : ℕ →₀ ℚ) : g (w + w') = g w + g w' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem rep_g (w : ℕ →₀ ℚ) : R_119.rep (g w) = rankOne 0 w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [g, Finsupp.sum_zero_index, map_zero, R_119.rankOne_zero]
  | add w w' hw hw' => rw [g_add, map_add, hw, hw', R_119.rankOne_add]
  | single k c =>
    rw [g, Finsupp.sum_single_index (by simp)]
    refine Finsupp.lhom_ext fun n d => ?_
    rw [map_smul, LinearMap.smul_apply, rep_E_single, rankOne_apply]
    by_cases h : n = 0
    · subst h; simp [Finsupp.smul_single, mul_comm]
    · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]

theorem g_single (j : ℕ) : g (Finsupp.single j 1) = E j 0 := by
  rw [g, Finsupp.sum_single_index (by simp), one_smul]

theorem u_add {s t : R_119} (hs : s ∈ FM) (ht : t ∈ FM) : u (s + t) = u s + u t := by
  simp only [u, map_add, LinearMap.add_apply]
  exact finsum_add_distrib (col_finite hs) (col_finite ht)

theorem u_mul (r : R_119) {s : R_119} (hs : s ∈ FM) : u (r * s) = R_119.rep r (u s) := by
  simp only [u, map_mul, mul_apply_eq_comp]
  exact (map_finsum (R_119.rep r).toAddMonoidHom (col_finite hs)).symm

/-- `f : FM → R`, `f(s) = Σ_j s E_{j0}`. -/
noncomputable def f : FM →ₗ[R_119] R_119 where
  toFun s := g (u s)
  map_add' s t := by
    change g (u (s + t : R_119)) = _
    rw [u_add s.property t.property, g_add]
  map_smul' r s := by
    change g (u (r * s : R_119)) = r * g (u s)
    refine rep_injective ?_
    rw [u_mul r s.property, rep_g, map_mul, rep_g, mul_rankOne]

theorem f_apply (s : FM) : f s = g (u s) := rfl

theorem u_E (j : ℕ) : u (E j j) = Finsupp.single j 1 := by
  rw [u, finsum_eq_single _ j fun n hn => by rw [rep_E_single, ite_eq_right hn], rep_E_single, ite_eq_left rfl]

theorem range_f : LinearMap.range f = Ideal.span {E 0 0} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    refine Ideal.mem_span_singleton'.mpr ⟨g (u s), rep_injective ?_⟩
    rw [map_mul, rep_g, ← g_single, rep_g, rankOne_mul, f_apply, rep_g]
    simp
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨⟨E 0 0, E_mem_FM 0 0⟩, by rw [f_apply, u_E, g_single]⟩

end R_119

/-- **`RING_000119` is not left simple-injective** (`PROP_000107`). -/
@[dart_ring_property]
theorem not_P_107_left_R_119 : ¬ P_107.left R_119 := by
  intro h
  have hsimple : IsSimpleModule R_119 (LinearMap.range R_119.f) := by
    rw [R_119.range_f]
    exact isSimpleModule_iff_isAtom.mpr (isAtom_span_E 0)
  obtain ⟨G, hG⟩ := h FM R_119.f hsimple
  set c := G 1
  have hGx : ∀ x, G x = x * c := fun x => by
    have := G.map_smul x 1
    simpa only [smul_eq_mul, mul_one] using this
  set v := R_119.rep c (Finsupp.single 0 1)
  have hv : ∀ j, v j = 1 := by
    intro j
    have h1 : E j j * c = E j 0 := by
      rw [← hGx, hG _ (E_mem_FM j j), R_119.f_apply, R_119.u_E, R_119.g_single]
    have h2 := congrArg (fun z => R_119.rep z (Finsupp.single 0 1)) h1
    simp only [map_mul, mul_apply_eq_comp, rep_E_diag_apply, rep_E_single] at h2
    have := congrArg (fun w => w j) h2
    simpa using this
  have hj := hv (v.support.sup id + 1)
  have hm : v.support.sup id + 1 ∈ v.support := Finsupp.mem_support_iff.mpr (by rw [hj]; exact one_ne_zero)
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)

end

section

/-- `ℚ⟨x, y⟩` is countable (words in two letters with rational coefficients). -/
theorem countable_R_119Free : Countable R_119Free := by
  have h1 : Countable (FreeMonoid (Fin 2)) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

/-- DART records `PROP_000149` (countable) as **true** for `RING_000119`: it is a quotient of
the countable ring `ℚ⟨x, y⟩`. -/
@[dart_ring_property]
theorem P_149_R_119 : P_149 R_119 := by
  dsimp [P_149]
  have := countable_R_119Free
  exact R_119.mk_surjective.countable

end

end DartLean
