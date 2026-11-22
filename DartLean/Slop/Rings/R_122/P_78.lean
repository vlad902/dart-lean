module

public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.Modules.PruferPadicModule
public import DartLean.Slop.Rings.R_122.Def
public import DartLean.Slop.Injectivity.PruferPadicDuality

@[expose] public section

namespace DartLean

open _root_.TrivSqZeroExt

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_122` (definitionally `R_122`). -/
local notation "T122" => TrivSqZeroExt ℤ_[2] Zpinf

/-! ## `RING_000122` is pseudo-Frobenius (`PROP_000078`, recorded `true` on the left)

`R = T(ℤ₂, ℚ₂/ℤ₂) = ℤ_[2] ⋉ ℤ(2^∞)`, and `P_78 = P_80.left ∧ P_103.left`
(self-injective + finitely cogenerated).  Both halves come from the same two facts about
`E = ℤ(2^∞)` as a `ℤ_[2]`-module: it is **divisible** and its socle `E[2] = ⟨1/2⟩` is **simple and
essential**.

**Finitely cogenerated.**  Every nonzero ideal of `R` contains `(0, 1/2)`: an element `(b, e)`
with `b ≠ 0` generates `(0, b·E) = (0, E)` by divisibility, and an element `(0, e)` with `e ≠ 0`
generates `(0, ℤ₂·e) ∋ (0, 1/2)`.  So a family of ideals with zero intersection must contain the
zero ideal, and a one-element subfamily already works.

**Self-injective**, by Baer's criterion.  The ideals split into two kinds.

* `I ⊄ 0 ⋉ E`: then, `ℤ_[2]` being a DVR, the image of `I` in `ℤ_[2]` is `(2^n)`, `I` contains
  `0 ⋉ E` (divisibility again), and therefore `I = R·(2^n, 0)` is **principal**.  A map
  `g : I → R` is determined by `c = g(2^n, 0)`, and `(0, e)·(2^n, 0) = (0, 2^n e) = 0` for
  `e ∈ E[2^n]` forces `c.fst ∈ (2^n)`; divisibility then solves `(2^n, 0)·d = c`.
* `I ⊆ 0 ⋉ E`: then `I = 0 ⋉ X` for a `ℤ_[2]`-submodule `X ≤ E`, and `g` is `(0,e) ↦ (0, μ e)`
  for a `ℤ_[2]`-linear `μ : X → E` (the first coordinate dies because `E` is a faithful
  `ℤ_[2]`-module).  `E` is **injective** over the DVR `ℤ_[2]` (divisible + Baer, `DartLean.Zpinf.baer_padic`),
  so `μ` extends to an endomorphism of `E`, and *every* endomorphism of `ℤ(2^∞)` is multiplication
  by a `2`-adic integer `β` (`Zpinf.end_eq_smul`, the one place `2`-adic completeness enters).
  Then `d = (β, 0)` works.

This is the classical Matlis picture: `E` is the injective hull of `ℤ₂/2`, and `B ⋉ E(B/𝔪)` is
pseudo-Frobenius; it fails to be quasi-Frobenius exactly because `E` is not finitely generated. -/

namespace R_122

/-! ### Elementwise arithmetic in `T(ℤ₂, ℤ(2^∞))` -/

theorem snd_mul₂ (x y : T122) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]

theorem mul_inr (x : T122) (m : Zpinf) : x * inr m = inr (x.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero, TrivSqZeroExt.fst_inr]
  · rw [snd_mul₂, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, zero_smul, add_zero,
      TrivSqZeroExt.snd_inr]

theorem inr_mul (m : Zpinf) (x : T122) : inr m * x = inr (x.fst • m) := by
  rw [mul_comm, mul_inr]

theorem eq_inr_of_fst_eq_zero {x : T122} (h : x.fst = 0) : x = inr x.snd := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [h, TrivSqZeroExt.fst_inr]
  · rw [TrivSqZeroExt.snd_inr]

theorem inr_eq_zero_iff {m : Zpinf} : (inr m : T122) = 0 ↔ m = 0 := by
  constructor
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    rwa [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at this
  · rintro rfl
    exact TrivSqZeroExt.inr_zero _

/-! ### The simple essential socle -/

/-- The generator of the socle of `R_122`: `(0, 1/2)`. -/
noncomputable def soc : T122 := inr (Zpinf.gen 1)

theorem soc_ne_zero : (soc : T122) ≠ 0 := by
  rw [soc, Ne, inr_eq_zero_iff]
  exact Zpinf.gen_one_ne_zero

/-- **Every nonzero ideal of `R_122` contains `(0, 1/2)`.** -/
theorem soc_mem_of_ne_bot {I : Ideal T122} (hI : I ≠ ⊥) : (soc : T122) ∈ I := by
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
  by_cases hf : x.fst = 0
  · -- `x = (0, e)` with `e ≠ 0`
    have he : x.snd ≠ 0 := by
      intro h
      exact hx0 (by rw [eq_inr_of_fst_eq_zero hf, h, TrivSqZeroExt.inr_zero])
    obtain ⟨β, hβ⟩ := Zpinf.exists_smul_eq_gen_one he
    have : (soc : T122) = (inl β : T122) * x := by
      rw [soc, eq_inr_of_fst_eq_zero hf, mul_inr, TrivSqZeroExt.fst_inl, hβ]
    rw [this]
    exact I.mul_mem_left _ hxI
  · -- `x = (b, e)` with `b ≠ 0`
    obtain ⟨m, hm⟩ := Zpinf.exists_smul_eq hf (Zpinf.gen 1)
    have : (soc : T122) = (inr m : T122) * x := by
      rw [soc, inr_mul, hm]
    rw [this]
    exact I.mul_mem_left _ hxI

/-- **`R_122` is finitely cogenerated** (`PROP_000103`): a family of ideals with zero
intersection must already contain the zero ideal. -/
theorem P_103_left : P_103.{0}.left T122 := by
  intro ι N hN
  by_cases hall : ∀ i, N i ≠ ⊥
  · exfalso
    refine soc_ne_zero ?_
    have : (soc : T122) ∈ ⨅ i, N i := Submodule.mem_iInf _ |>.mpr fun i =>
      soc_mem_of_ne_bot (hall i)
    rw [hN] at this
    simpa using this
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine ⟨{i₀}, le_bot_iff.mp ?_⟩
    calc (⨅ i ∈ ({i₀} : Finset ι), N i) ≤ N i₀ :=
          iInf₂_le i₀ (Finset.mem_singleton_self i₀)
      _ ≤ ⊥ := le_of_eq hi₀

/-! ### `ℤ(2^∞)` is an injective `ℤ_[2]`-module -/

theorem injective_zpinf : Module.Injective ℤ_[2] Zpinf := Module.Baer.injective DartLean.Zpinf.baer_padic

/-- Every `ℤ_[2]`-linear map from a submodule of `ℤ(2^∞)` into `ℤ(2^∞)` is the restriction of a
scalar multiplication. -/
theorem exists_smul_eq_of_submodule_hom (X : Submodule ℤ_[2] Zpinf)
    (μ : X →ₗ[ℤ_[2]] Zpinf) : ∃ β : ℤ_[2], ∀ e : X, μ e = β • (e : Zpinf) := by
  obtain ⟨h, hh⟩ := injective_zpinf.out X.subtype Subtype.val_injective μ
  obtain ⟨β, hβ⟩ := Zpinf.end_eq_smul h
  exact ⟨β, fun e => by rw [← hh e, hβ]; rfl⟩

/-! ### Baer's criterion for `R_122` -/

theorem baer_R_122 : Module.Baer T122 T122 := by
  intro I g
  by_cases hI : ∀ x ∈ I, TrivSqZeroExt.fst x = 0
  · -- **Case A**: `I ⊆ 0 ⋉ E`
    -- The first coordinate of `g` vanishes, because `E` is a faithful `ℤ_[2]`-module.
    have hfst : ∀ (e : Zpinf) (he : (inr e : T122) ∈ I),
        (g ⟨inr e, he⟩).fst = 0 := by
      intro e he
      refine Zpinf.eq_zero_of_forall_smul_eq_zero fun m => ?_
      have hzero : (inr m : T122) * (inr e : T122) = 0 := by
        rw [inr_mul, TrivSqZeroExt.fst_inr, zero_smul, TrivSqZeroExt.inr_zero]
      have hg : (inr m : T122) • g ⟨inr e, he⟩ = 0 := by
        rw [← map_smul]
        have hz2 : ((inr m : T122) • ⟨inr e, he⟩ : ↥I) = 0 :=
          Subtype.ext (show (inr m : T122) * (inr e : T122) = 0 from hzero)
        rw [hz2, map_zero]
      rw [smul_eq_mul, inr_mul, inr_eq_zero_iff] at hg
      exact hg
    -- the submodule `X ≤ E` cut out by `I`
    set X : Submodule ℤ_[2] Zpinf :=
      { carrier := {e : Zpinf | (inr e : T122) ∈ I}
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inr_zero]
          exact I.zero_mem
        add_mem' := fun {e e'} he he' => by
          simp only [Set.mem_ofPred_eq, TrivSqZeroExt.inr_add] at *
          exact I.add_mem he he'
        smul_mem' := fun b e he => by
          simp only [Set.mem_ofPred_eq] at *
          have : (inr (b • e) : T122) = (inl b : T122) * inr e := by
            rw [mul_inr, TrivSqZeroExt.fst_inl]
          rw [this]
          exact I.mul_mem_left _ he } with hXdef
    set μ : X →ₗ[ℤ_[2]] Zpinf :=
      { toFun := fun e => (g ⟨inr (e : Zpinf), e.property⟩).snd
        map_add' := by
          intro e e'
          have hEq : (⟨inr ((e + e' : X) : Zpinf), (e + e').property⟩ : ↥I)
              = ⟨inr (e : Zpinf), e.property⟩ + ⟨inr (e' : Zpinf), e'.property⟩ :=
            Subtype.ext (show (inr ((e + e' : X) : Zpinf) : T122)
                = (inr (e : Zpinf) : T122) + (inr (e' : Zpinf) : T122) by
              rw [Submodule.coe_add, TrivSqZeroExt.inr_add])
          change (g _).snd = _
          rw [hEq, map_add, TrivSqZeroExt.snd_add]
        map_smul' := by
          intro b e
          have hEq : (⟨inr ((b • e : X) : Zpinf), (b • e).property⟩ : ↥I)
              = (inl b : T122) • ⟨inr (e : Zpinf), e.property⟩ :=
            Subtype.ext (show (inr ((b • e : X) : Zpinf) : T122)
                = (inl b : T122) * (inr (e : Zpinf) : T122) by
              rw [mul_inr, TrivSqZeroExt.fst_inl, SetLike.val_smul])
          change (g _).snd = _
          rw [hEq, map_smul, smul_eq_mul, snd_mul₂, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.fst_inl, smul_zero, add_zero]
          rfl } with hμdef
    obtain ⟨β, hβ⟩ := exists_smul_eq_of_submodule_hom X μ
    refine ⟨LinearMap.toSpanSingleton T122 T122 (inl β), fun x hx => ?_⟩
    have hxf : x.fst = 0 := hI x hx
    have hxX : x.snd ∈ X := by
      change (inr x.snd : T122) ∈ I
      rw [← eq_inr_of_fst_eq_zero hxf]
      exact hx
    have hgx : g ⟨x, hx⟩ = inr (β • x.snd) := by
      have hEq : (⟨x, hx⟩ : ↥I) = ⟨inr (x.snd : Zpinf), hxX⟩ :=
        Subtype.ext (eq_inr_of_fst_eq_zero hxf)
      rw [hEq]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [hfst, TrivSqZeroExt.fst_inr]
      · rw [TrivSqZeroExt.snd_inr]
        exact hβ ⟨x.snd, hxX⟩
    have hmul : x * (inl β : T122) = inr (β • x.snd) := by
      have hcomm : x * (inl β : T122) = (inl β : T122) * (inr x.snd : T122) := by
        rw [mul_comm, ← eq_inr_of_fst_eq_zero hxf]
      rw [hcomm, mul_inr, TrivSqZeroExt.fst_inl]
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, hgx, hmul]
  · -- **Case B**: `I` contains an element with nonzero first coordinate
    push Not at hI
    obtain ⟨x₀, hx₀I, hx₀⟩ := hI
    -- the image of `I` in `ℤ_[2]`
    set φ := _root_.DartLean.TrivSqZeroExt.fstRingHom ℤ_[2] Zpinf with hφ
    set S : Ideal ℤ_[2] := Ideal.map φ I with hS
    have hmemS : ∀ y ∈ I, TrivSqZeroExt.fst y ∈ S := fun y hy => Ideal.mem_map_of_mem φ hy
    have hSne : S ≠ ⊥ := by
      intro h
      refine hx₀ ?_
      have hx₀S := hmemS x₀ hx₀I
      rw [h, Submodule.mem_bot] at hx₀S
      exact hx₀S
    obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p (p := 2) hSne
    rw [show ((2 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) by norm_cast] at hn
    have hsurj : Function.Surjective φ := fun b => ⟨inl b, rfl⟩
    obtain ⟨x₁, hx₁I, hx₁⟩ : ∃ x₁ ∈ I, TrivSqZeroExt.fst x₁ = (2 : ℤ_[2]) ^ n := by
      have : ((2 : ℤ_[2]) ^ n) ∈ S := by rw [hn]; exact Ideal.mem_span_singleton_self _
      obtain ⟨y, hy, hy'⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp this
      exact ⟨y, hy, hy'⟩
    -- `I` contains the whole off-diagonal, by divisibility
    have hpow : ((2 : ℤ_[2]) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hoff : ∀ m : Zpinf, (inr m : T122) ∈ I := by
      intro m
      obtain ⟨m', hm'⟩ := Zpinf.exists_smul_eq hpow m
      have : (inr m : T122) = (inr m' : T122) * x₁ := by rw [inr_mul, hx₁, hm']
      rw [this]
      exact I.mul_mem_left _ hx₁I
    -- so `u = (2^n, 0) ∈ I`, and `I = R·u`
    set u : T122 := inl ((2 : ℤ_[2]) ^ n) with hu
    have huI : u ∈ I := by
      have : u = x₁ - inr x₁.snd := by
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [hu, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inr,
            sub_zero, ← hx₁]
        · rw [hu, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inr, sub_self]
      rw [this]
      exact I.sub_mem hx₁I (hoff _)
    have hIu : ∀ y ∈ I, ∃ r : T122, y = r * u := by
      intro y hy
      have hyS : y.fst ∈ S := hmemS y hy
      rw [hn, Ideal.mem_span_singleton] at hyS
      obtain ⟨c, hc⟩ := hyS
      have hz : (y - inl c * u).fst = 0 := by
        rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hu,
          TrivSqZeroExt.fst_inl, hc, mul_comm, sub_self]
      obtain ⟨m', hm'⟩ := Zpinf.exists_smul_eq hpow (y - inl c * u).snd
      refine ⟨inl c + inr m', ?_⟩
      rw [add_mul, mul_comm (inr m' : T122) u, hu, mul_inr, TrivSqZeroExt.fst_inl, hm', ← hu]
      rw [← eq_inr_of_fst_eq_zero hz]
      ring
    -- the value of `g` at the generator
    set c : T122 := g ⟨u, huI⟩ with hc
    have hcfst : (c : T122).fst ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
      rw [← Zpinf.smul_gen_eq_zero_iff]
      have hzero : (inr (Zpinf.gen n) : T122) * u = 0 := by
        rw [hu, inr_mul, TrivSqZeroExt.fst_inl, Zpinf.two_pow_smul_gen, TrivSqZeroExt.inr_zero]
      have hg : (inr (Zpinf.gen n) : T122) • c = 0 := by
        rw [hc, ← map_smul]
        have hz2 : ((inr (Zpinf.gen n) : T122) • ⟨u, huI⟩ : ↥I) = 0 :=
          Subtype.ext (show (inr (Zpinf.gen n) : T122) * u = 0 from hzero)
        rw [hz2, map_zero]
      rw [smul_eq_mul, inr_mul, inr_eq_zero_iff] at hg
      exact hg
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hcfst
    obtain ⟨ν, hν⟩ := Zpinf.exists_smul_eq hpow (c : T122).snd
    set d : T122 := inl γ + inr ν with hd
    have hud : u * d = c := by
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_mul, hu, TrivSqZeroExt.fst_inl, hd, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, ← hγ]
      · rw [snd_mul₂, hu, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero,
          hd, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, hν]
    refine ⟨LinearMap.toSpanSingleton T122 T122 d, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := hIu x hx
    have hEq : (⟨x, hx⟩ : ↥I) = r • ⟨u, huI⟩ :=
      Subtype.ext (show x = r * u from hr)
    rw [LinearMap.toSpanSingleton_apply, hEq, map_smul, smul_eq_mul, smul_eq_mul, ← hc, ← hud,
      hr, mul_assoc]

/-- **`R_122` is self-injective** (`PROP_000080`). -/
theorem P_80_left : P_80.{0}.left T122 := Module.Baer.injective baer_R_122

/-- **DART's `PROP_000078` for `RING_000122`**: pseudo-Frobenius. -/
@[dart_ring_property]
theorem P_78_left_R_122 : P_78.{0}.left R_122 := ⟨P_80_left, P_103_left⟩

end R_122

end DartLean
