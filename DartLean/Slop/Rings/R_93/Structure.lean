module

public import DartLean.Slop.QuasiFrobenius.DualRightBaer
public import DartLean.Slop.Rings.R_93.MatrixUnits
public import DartLean.Slop.Rings.R_93.RankOne

@[expose] public section

namespace DartLean

open MatrixUnits EndFinsupp

namespace R_93

/-! # Structure theory of `RING_000093` on the right

`R_93 = ℚ·1 ⊕ S` with `S = Soc(R_15)` the finite-rank endomorphisms of `V = ℕ →₀ ℚ`.  This file
collects the facts about *right* `R_93`-modules that the V-ring cell `PROP_000075` needs, and
that `RING_000142 = R_93 ⊗_ℚ R_93` / `RING_000143` will need too:

* `exists_mul_eq_self_of_socle` — the socle is **right** idempotent elementwise: `z ∈ S` implies
  `z = z * p` for some `p ∈ S` (a generalized inverse of a finite-rank map);
* `toQ_eq_zero_iff` — `S` is exactly the kernel of `R_93 ↠ ℚ`;
* the two right `R_93`-modules `ℚ` and `V* = Dual ℚ V` (as left `R_93ᵐᵒᵖ`-modules), their
  simplicity, and **Baer's criterion** for both;
* `exists_isIdempotentElem_rankOne_notMem` — every maximal right ideal missing `S` misses a
  rank-one idempotent, whence `R_93 / J ≅ V*`.
-/

/-! ## The socle absorbs on the right -/

/-- A finite-rank endomorphism `f` of a vector space satisfies `f = f ∘ p` for some finite-rank
`p` (take `p = s ∘ f` for `s` a section of the corestriction of `f` onto its range). -/
theorem exists_comp_eq_self_of_fg {f : Module.End ℚ (ℕ →₀ ℚ)}
    (hf : (LinearMap.range f).FG) :
    ∃ p : Module.End ℚ (ℕ →₀ ℚ), (LinearMap.range p).FG ∧ f * p = f := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨s ∘ₗ f.rangeRestrict, ?_, ?_⟩
  · refine Submodule.FG.of_le (Submodule.FG.map s ((Submodule.fg_top _).mpr hf)) ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨f.rangeRestrict v, Submodule.mem_top, rfl⟩
  · refine LinearMap.ext fun v => ?_
    have h1 : f.rangeRestrict (s (f.rangeRestrict v)) = f.rangeRestrict v :=
      congrArg (fun t : ↥(LinearMap.range f) →ₗ[ℚ] ↥(LinearMap.range f) =>
        t (f.rangeRestrict v)) hs
    have h2 := congrArg (fun t : ↥(LinearMap.range f) => (t : ℕ →₀ ℚ)) h1
    change f (s (f.rangeRestrict v)) = f v
    simpa using h2

/-- **The socle of `R_93` absorbs on the right, elementwise**: if `z` has finite rank then
`z = z * p` for some finite-rank `p`.  This is the "flatness" input that makes `ℚ = R_93 / S` an
injective right `R_93`-module. -/
theorem exists_mul_eq_self_of_socle {z : R_93} (hz : R_93.toEnd z ∈ R_58S) :
    ∃ p : R_93, R_93.toEnd p ∈ R_58S ∧ z * p = z := by
  obtain ⟨p, hp, hzp⟩ := exists_comp_eq_self_of_fg (mem_R_58S.mp hz)
  have hmem : p ∈ R_93Sub := R_58S_le_R_93Sub (mem_R_58S.mpr hp)
  refine ⟨⟨p, hmem⟩, mem_R_58S.mpr hp, R_93.toEnd_injective ?_⟩
  rw [map_mul]
  exact hzp

/-- `S` is exactly the kernel of the quotient map `R_93 ↠ ℚ`. -/
theorem toQ_eq_zero_iff {x : R_93} : R_93.toQ x = 0 ↔ R_93.toEnd x ∈ R_58S := by
  refine ⟨fun h => ?_, R_93.toQ_eq_zero_of_mem⟩
  have := R_93.sub_scalarPart_mem x
  rwa [show R_93.scalarPart x = 0 from h, map_zero, sub_zero] at this

/-! ## The two candidate simple right modules

Michler & Villamayor, Remark 4.5: *"it is well known that (up to isomorphism) `V*` and `K` are the
only simple right `R` modules"*.  Both are `ℚ`-duals of cyclic left `R_93`-modules — `V` and
`ℚ = R_93/S` — so `DartLean.baer_dual_of_cyclic` applies to both. -/

/-- `ℚ = R_93 / S` as a **left** `R_93`-module.

This is a *type synonym* for `ℚ` on purpose: declaring `Module R_93 ℚ` outright would make
`Finsupp.module` produce a second, pointwise `Module R_93 (ℕ →₀ ℚ)` instance competing with the
tautological one `R_93.moduleV`. -/
def QuotSoc : Type := ℚ

noncomputable instance : AddCommGroup QuotSoc := inferInstanceAs (AddCommGroup ℚ)

noncomputable instance : Module ℚ QuotSoc := inferInstanceAs (Module ℚ ℚ)

noncomputable instance : Module R_93 QuotSoc := Module.compHom QuotSoc R_93.toQ.toRingHom

/-- The identification `QuotSoc = ℚ`. -/
def QuotSoc.val (q : QuotSoc) : ℚ := q

/-- The identification `ℚ = QuotSoc`. -/
def QuotSoc.mk (q : ℚ) : QuotSoc := q

@[simp] theorem QuotSoc.val_mk (q : ℚ) : (QuotSoc.mk q).val = q := rfl

theorem QuotSoc.ext {p q : QuotSoc} (h : p.val = q.val) : p = q := h

@[simp] theorem QuotSoc.smul_val (a : R_93) (q : QuotSoc) :
    (a • q).val = R_93.toQ a * q.val := rfl

@[simp] theorem QuotSoc.smul_val_q (c : ℚ) (q : QuotSoc) : (c • q).val = c * q.val := rfl

@[simp] theorem QuotSoc.val_zero : (0 : QuotSoc).val = 0 := rfl

/-- The element `1 ∈ ℚ = R_93 / S`; it generates `QuotSoc` as an `R_93`-module. -/
def QuotSoc.one : QuotSoc := QuotSoc.mk 1

@[simp] theorem QuotSoc.val_one : QuotSoc.one.val = 1 := rfl

instance : IsScalarTower ℚ R_93 QuotSoc :=
  ⟨fun c a q => by
    refine QuotSoc.ext ?_
    simp only [QuotSoc.smul_val, QuotSoc.smul_val_q]
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring⟩

instance : SMulCommClass R_93 ℚ QuotSoc :=
  ⟨fun a c q => by
    refine QuotSoc.ext ?_
    simp only [QuotSoc.smul_val, QuotSoc.smul_val_q]
    ring⟩

instance : IsScalarTower ℚ R_93 (ℕ →₀ ℚ) :=
  ⟨fun c a v => by
    rw [R_93.smul_def, R_93.smul_def, Algebra.smul_def, map_mul, R_93.toEnd_algebraMap]
    simp [mul_apply_eq_comp]⟩

instance : SMulCommClass R_93 ℚ (ℕ →₀ ℚ) :=
  ⟨fun a c v => by
    rw [R_93.smul_def, R_93.smul_def, map_smul]⟩

/-- `V* = Dual ℚ V` as a right `R_93`-module, i.e. a left `R_93ᵐᵒᵖ`-module. -/
noncomputable instance moduleDualV : Module R_93ᵐᵒᵖ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :=
  Module.compHom _ (dualRightHom ℚ R_93 (ℕ →₀ ℚ))

theorem smul_dualV_apply (x : R_93ᵐᵒᵖ) (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (v : ℕ →₀ ℚ) :
    (x • φ) v = φ (R_93.toEnd x.unop v) := rfl

/-- The `ℚ`-dual of `QuotSoc`, as a right `R_93`-module. -/
noncomputable instance moduleDualQ : Module R_93ᵐᵒᵖ (QuotSoc →ₗ[ℚ] ℚ) :=
  Module.compHom _ (dualRightHom ℚ R_93 QuotSoc)

theorem smul_dualQ_apply (x : R_93ᵐᵒᵖ) (φ : QuotSoc →ₗ[ℚ] ℚ) (q : QuotSoc) :
    (x • φ) q = φ (x.unop • q) := rfl

/-! ## Baer's criterion for both -/

/-- **`V*` is an injective right `R_93`-module.** -/
theorem baer_dualV : Module.Baer R_93ᵐᵒᵖ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) := by
  refine baer_dual_of_cyclic (fun a φ v => rfl) (Finsupp.single 0 (1 : ℚ)) ?_ ?_
  · intro m
    exact R_93.exists_smul_eq (by simp) m
  · intro a ha
    rw [R_93.smul_def] at ha
    refine ⟨1 - R_93.e00, ?_, ?_⟩
    · have hae : a * R_93.e00 = 0 := by
        refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
        rw [map_mul, map_zero]
        change R_93.toEnd a (mu 0 0 v) = 0
        rw [mu, rankOne_apply, map_smul, ha, smul_zero]
      rw [mul_sub, mul_one, hae, sub_zero]
    · rw [R_93.smul_def, map_sub, map_one]
      change (Finsupp.single 0 (1 : ℚ)) - mu 0 0 (Finsupp.single 0 (1 : ℚ)) = 0
      rw [mu, rankOne_single_self]
      simp

/-- **`ℚ = R_93 / S` is an injective right `R_93`-module.** -/
theorem baer_dualQ : Module.Baer R_93ᵐᵒᵖ (QuotSoc →ₗ[ℚ] ℚ) := by
  refine baer_dual_of_cyclic (fun a φ q => rfl) QuotSoc.one ?_ ?_
  · intro q
    refine ⟨algebraMap ℚ R_93 q.val, QuotSoc.ext ?_⟩
    simp only [QuotSoc.smul_val, QuotSoc.val_one, AlgHom.commutes]
    simp
  · intro a ha
    have ha' : R_93.toQ a = 0 := by
      have h := congrArg QuotSoc.val ha
      simpa using h
    obtain ⟨p, hp, hap⟩ := exists_mul_eq_self_of_socle (toQ_eq_zero_iff.mp ha')
    refine ⟨p, hap, QuotSoc.ext ?_⟩
    simp [R_93.toQ_eq_zero_of_mem hp]

/-! ## Both are simple right modules -/

/-- `V*` is a **simple** right `R_93`-module: from any `φ ≠ 0` one reaches any `ρ` through the
rank-one element `(φ v₀)⁻¹ρ ⊗ v₀`. -/
instance isSimpleModule_dualV : IsSimpleModule R_93ᵐᵒᵖ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) := by
  have hnt : Nontrivial (Submodule R_93ᵐᵒᵖ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have h1 : (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0 : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) ∈
        (⊥ : Submodule R_93ᵐᵒᵖ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) := by rw [h]; trivial
    rw [Submodule.mem_bot] at h1
    have := congrArg (fun t : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ => t (Finsupp.single 0 (1 : ℚ))) h1
    simp at this
  refine { toIsSimpleOrder := { toNontrivial := hnt, eq_bot_or_eq_top := fun N => ?_ } }
  by_cases hN : N = ⊥
  · exact Or.inl hN
  refine Or.inr (eq_top_iff.mpr fun ρ _ => ?_)
  obtain ⟨φ, hφN, hφ0⟩ : ∃ φ ∈ N, φ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hN (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot _).mpr (hc y hy))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, φ v₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hφ0 (LinearMap.ext hc)
  have hx : (MulOpposite.op (rankOneElt ((φ v₀)⁻¹ • ρ) v₀)) • φ = ρ := by
    refine LinearMap.ext fun v => ?_
    rw [smul_dualV_apply, MulOpposite.unop_op, toEnd_rankOneElt]
    change φ ((((φ v₀)⁻¹ • ρ) v) • v₀) = ρ v
    rw [map_smul]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp
  exact hx ▸ N.smul_mem _ hφN

/-- `QuotSoc* ≅ ℚ` is a **simple** right `R_93`-module: it is one-dimensional over `ℚ`, and the
`ℚ`-action is induced by the central copy of `ℚ` in `R_93`. -/
instance isSimpleModule_dualQ : IsSimpleModule R_93ᵐᵒᵖ (QuotSoc →ₗ[ℚ] ℚ) := by
  have hone : ∀ q : QuotSoc, q = q.val • QuotSoc.one := fun q => QuotSoc.ext (by simp)
  set ι : QuotSoc →ₗ[ℚ] ℚ := ⟨⟨QuotSoc.val, fun a b => rfl⟩, fun c a => rfl⟩ with hι
  have hι1 : ι QuotSoc.one = 1 := rfl
  have hnt : Nontrivial (Submodule R_93ᵐᵒᵖ (QuotSoc →ₗ[ℚ] ℚ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have h1 : ι ∈ (⊥ : Submodule R_93ᵐᵒᵖ (QuotSoc →ₗ[ℚ] ℚ)) := by rw [h]; trivial
    rw [Submodule.mem_bot] at h1
    have := congrArg (fun t : QuotSoc →ₗ[ℚ] ℚ => t QuotSoc.one) h1
    rw [hι1] at this
    simp at this
  refine { toIsSimpleOrder := { toNontrivial := hnt, eq_bot_or_eq_top := fun N => ?_ } }
  by_cases hN : N = ⊥
  · exact Or.inl hN
  refine Or.inr (eq_top_iff.mpr fun ρ _ => ?_)
  obtain ⟨φ, hφN, hφ0⟩ : ∃ φ ∈ N, φ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hN (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot _).mpr (hc y hy))
  have hv₀ : φ QuotSoc.one ≠ 0 := by
    intro h
    refine hφ0 (LinearMap.ext fun q => ?_)
    rw [hone q, map_smul, h, smul_zero, LinearMap.zero_apply]
  set c : ℚ := ρ QuotSoc.one * (φ QuotSoc.one)⁻¹ with hc
  have hx : (MulOpposite.op (algebraMap ℚ R_93 c)) • φ = ρ := by
    refine LinearMap.ext fun q => ?_
    rw [smul_dualQ_apply, MulOpposite.unop_op]
    have hsm : (algebraMap ℚ R_93 c) • q = c • q := by
      refine QuotSoc.ext ?_
      simp
    rw [hsm, map_smul]
    conv_rhs => rw [hone q]
    rw [map_smul, smul_eq_mul, smul_eq_mul, hc]
    conv_lhs => rw [hone q, map_smul, smul_eq_mul]
    field_simp
  exact hx ▸ N.smul_mem _ hφN

/-! ## Every maximal right ideal gives one of the two simple modules

`R_93` has exactly two simple right modules, `ℚ = R_93/S` and `V*`; which one `R_93 / J` is
depends on whether `J ⊇ S`. -/

/-- The identification `QuotSoc = ℚ` as a `ℚ`-linear functional. -/
def QuotSoc.valMap : QuotSoc →ₗ[ℚ] ℚ := ⟨⟨QuotSoc.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem QuotSoc.valMap_apply (q : QuotSoc) : QuotSoc.valMap q = q.val := rfl

/-- `R_93ᵐᵒᵖ ↠ QuotSoc*`, the quotient of `R_93` by its socle, as a map of right modules. -/
noncomputable def piQ : R_93ᵐᵒᵖ →ₗ[R_93ᵐᵒᵖ] (QuotSoc →ₗ[ℚ] ℚ) :=
  LinearMap.toSpanSingleton R_93ᵐᵒᵖ _ QuotSoc.valMap

theorem piQ_apply (x : R_93ᵐᵒᵖ) (q : QuotSoc) : piQ x q = R_93.toQ x.unop * q.val := rfl

theorem piQ_surjective : Function.Surjective piQ := by
  intro ψ
  refine ⟨MulOpposite.op (algebraMap ℚ R_93 (ψ QuotSoc.one)), LinearMap.ext fun q => ?_⟩
  rw [piQ_apply, MulOpposite.unop_op, AlgHom.commutes]
  conv_rhs => rw [show q = q.val • QuotSoc.one from QuotSoc.ext (by simp)]
  rw [map_smul, smul_eq_mul]
  simp [mul_comm]

theorem mem_ker_piQ {x : R_93ᵐᵒᵖ} : x ∈ LinearMap.ker piQ ↔ R_93.toEnd x.unop ∈ R_58S := by
  rw [← toQ_eq_zero_iff, LinearMap.mem_ker]
  constructor
  · intro h
    have := congrArg (fun t : QuotSoc →ₗ[ℚ] ℚ => t QuotSoc.one) h
    simpa [piQ_apply] using this
  · intro h
    exact LinearMap.ext fun q => by rw [piQ_apply, h, zero_mul]; rfl

/-- **Case `S ⊆ J`**: then `J` is the socle and `R_93 / J ≅ ℚ`. -/
theorem nonempty_quotEquiv_dualQ {J : Ideal R_93ᵐᵒᵖ} (hJ : J.IsMaximal)
    (hle : ∀ z : R_93, R_93.toEnd z ∈ R_58S → MulOpposite.op z ∈ J) :
    Nonempty ((R_93ᵐᵒᵖ ⧸ J) ≃ₗ[R_93ᵐᵒᵖ] (QuotSoc →ₗ[ℚ] ℚ)) := by
  have hcoatom : IsCoatom (LinearMap.ker piQ) :=
    LinearMap.isCoatom_ker_of_surjective piQ_surjective
  have hkerle : LinearMap.ker piQ ≤ J := fun x hx => by
    have := hle x.unop (mem_ker_piQ.mp hx)
    rwa [MulOpposite.op_unop] at this
  have hker : LinearMap.ker piQ = J := by
    rcases eq_or_lt_of_le hkerle with h | h
    · exact h
    · exact absurd (hcoatom.2 J h) hJ.ne_top
  exact ⟨hker ▸ piQ.quotKerEquivOfSurjective piQ_surjective⟩

/-! ### Case `S ⊄ J`: a rank-one idempotent outside `J` -/

/-- If a maximal right ideal misses some rank-one element `ψ ⊗ w`, then it misses a rank-one
**idempotent** `χ ⊗ w` with the same `w`.

`J + ρR = R` gives `1 = j + ρb`, and `τ = ρb = χ ⊗ w` (with `χ = ψ ∘ b`) then satisfies
`τ² = χ(w)·τ`.  Expanding `τ = 1 - j` shows `1 - χ(w)·1 ∈ J`; a nonzero scalar is a unit, so
`χ(w) = 1`. -/
theorem exists_rankOne_idem_notMem {J : Ideal R_93ᵐᵒᵖ} (hJ : J.IsMaximal)
    {ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ} {w : ℕ →₀ ℚ}
    (hρ : MulOpposite.op (rankOneElt ψ w) ∉ J) :
    ∃ χ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ, χ w = 1 ∧ MulOpposite.op (rankOneElt χ w) ∉ J := by
  set ρ : R_93ᵐᵒᵖ := MulOpposite.op (rankOneElt ψ w) with hρdef
  have htop : J ⊔ Ideal.span ({ρ} : Set R_93ᵐᵒᵖ) = ⊤ := by
    refine hJ.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hρ ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have h1 : (1 : R_93ᵐᵒᵖ) ∈ J ⊔ Ideal.span ({ρ} : Set R_93ᵐᵒᵖ) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨j, hj, y, hy, hsum⟩ := h1
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hy
  set b : R_93 := x.unop with hb
  set χ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := ψ ∘ₗ R_93.toEnd b with hχ
  have hmulb : rankOneElt ψ w * b = rankOneElt χ w := by
    refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
    rw [map_mul, toEnd_rankOneElt, toEnd_rankOneElt]
    rfl
  have hy' : y = MulOpposite.op (rankOneElt χ w) := by
    rw [← hx, ← hmulb, hρdef, smul_eq_mul, MulOpposite.op_mul, hb, MulOpposite.op_unop]
  set τ : R_93ᵐᵒᵖ := MulOpposite.op (rankOneElt χ w) with hτ
  have hτj : τ = 1 - j := by rw [← hy', ← hsum]; noncomm_ring
  have hτnot : τ ∉ J := by
    rw [hτj]
    intro hmem
    exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J (by simpa using J.add_mem hmem hj) isUnit_one)
  set c : ℚ := χ w with hc
  set u : R_93ᵐᵒᵖ := MulOpposite.op (algebraMap ℚ R_93 c) with hu
  have hsq : τ * τ = u * τ := by
    rw [hτ, hu, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
    congr 1
    refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
    rw [map_mul, map_mul, toEnd_rankOneElt, R_93.toEnd_algebraMap]
    simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, Module.algebraMap_end_apply,
      map_smul, smul_smul, ← hc, mul_comm]
  -- `1 - u = (τ + 1 - u) * j ∈ J`
  have hju : (1 : R_93ᵐᵒᵖ) - u = (τ + 1 - u) * j := by
    have hj1 : j = 1 - τ := by rw [hτj]; noncomm_ring
    have hexp : (τ + 1 - u) * (1 - τ) = 1 - u - τ * τ + u * τ := by noncomm_ring
    rw [hj1, hexp, hsq]
    abel
  have hmemJ : (1 : R_93ᵐᵒᵖ) - u ∈ J := hju ▸ J.mul_mem_left _ hj
  have hc1 : c = 1 := by
    by_contra hne
    have hne' : (1 : ℚ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hval : (1 : R_93ᵐᵒᵖ) - u = MulOpposite.op (algebraMap ℚ R_93 (1 - c)) := by
      rw [hu, ← MulOpposite.op_one, ← MulOpposite.op_sub, map_sub, map_one]
    refine hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hmemJ ?_)
    rw [hval]
    refine ⟨⟨MulOpposite.op (algebraMap ℚ R_93 (1 - c)),
      MulOpposite.op (algebraMap ℚ R_93 (1 - c)⁻¹), ?_, ?_⟩, rfl⟩
    · rw [← MulOpposite.op_mul, ← map_mul, inv_mul_cancel₀ hne', map_one, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, ← map_mul, mul_inv_cancel₀ hne', map_one, MulOpposite.op_one]
  exact ⟨χ, hc1, hτnot⟩

/-- For a rank-one **idempotent** `e = χ ⊗ w` (i.e. `χ w = 1`), the right ideal `eR` is isomorphic
to `V*` as a right `R_93`-module, via `y ↦ χ ∘ y`. -/
theorem nonempty_span_equiv_dualV {χ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ} {w : ℕ →₀ ℚ} (hχ : χ w = 1) :
    Nonempty (↥(Ideal.span ({MulOpposite.op (rankOneElt χ w)} : Set R_93ᵐᵒᵖ))
      ≃ₗ[R_93ᵐᵒᵖ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) := by
  set e : R_93 := rankOneElt χ w with he
  set Ne : Ideal R_93ᵐᵒᵖ := Ideal.span ({MulOpposite.op e} : Set R_93ᵐᵒᵖ) with hNe
  set f : ↥Ne →ₗ[R_93ᵐᵒᵖ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :=
    (LinearMap.toSpanSingleton R_93ᵐᵒᵖ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) χ).comp Ne.subtype with hf
  have hfapp : ∀ (y : ↥Ne) (v : ℕ →₀ ℚ), f y v = χ (R_93.toEnd (y : R_93ᵐᵒᵖ).unop v) :=
    fun _ _ => rfl
  -- the key computation `χ ∘ e = χ`
  have hχe : ∀ v : ℕ →₀ ℚ, χ (R_93.toEnd e v) = χ v := by
    intro v
    rw [he, toEnd_rankOneElt]
    change χ (χ v • w) = χ v
    rw [map_smul, smul_eq_mul, hχ, mul_one]
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ hker
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_eq_mul] at hx
    have hunop : y.unop = e * x.unop := by rw [← hx]; rfl
    have hzero : ∀ v, χ (R_93.toEnd x.unop v) = 0 := by
      intro v
      have h0 := congrArg (fun t : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ => t v) (LinearMap.mem_ker.mp hker)
      rw [hfapp ⟨y, hy⟩ v] at h0
      have : R_93.toEnd y.unop v = R_93.toEnd e (R_93.toEnd x.unop v) := by
        rw [hunop, map_mul]; rfl
      rw [this, hχe] at h0
      simpa using h0
    refine Subtype.ext ?_
    refine MulOpposite.unop_injective (R_93.toEnd_injective (LinearMap.ext fun v => ?_))
    rw [hunop, map_mul]
    change R_93.toEnd e (R_93.toEnd x.unop v) = 0
    rw [he, toEnd_rankOneElt]
    change χ (R_93.toEnd x.unop v) • w = 0
    rw [hzero v, zero_smul]
  · intro ρ
    have hmem : MulOpposite.op (rankOneElt ρ w) ∈ Ne := by
      refine Submodule.mem_span_singleton.mpr ⟨MulOpposite.op (rankOneElt ρ w), ?_⟩
      rw [smul_eq_mul, ← MulOpposite.op_mul]
      congr 1
      refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
      rw [map_mul, he, toEnd_rankOneElt, toEnd_rankOneElt]
      change χ (ρ v • w) • w = ρ v • w
      rw [map_smul, smul_eq_mul, hχ, mul_one]
    refine ⟨⟨MulOpposite.op (rankOneElt ρ w), hmem⟩, LinearMap.ext fun v => ?_⟩
    rw [hfapp]
    change χ (R_93.toEnd (rankOneElt ρ w) v) = ρ v
    rw [toEnd_rankOneElt]
    change χ (ρ v • w) = ρ v
    rw [map_smul, smul_eq_mul, hχ, mul_one]

/-- **Case `S ⊄ J`**: then `R_93 / J ≅ V*`. -/
theorem nonempty_quotEquiv_dualV {J : Ideal R_93ᵐᵒᵖ} (hJ : J.IsMaximal)
    {z : R_93} (hz : R_93.toEnd z ∈ R_58S) (hzJ : MulOpposite.op z ∉ J) :
    Nonempty ((R_93ᵐᵒᵖ ⧸ J) ≃ₗ[R_93ᵐᵒᵖ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) := by
  obtain ⟨n, ψ, ws, hsum⟩ := exists_sum_rankOneElt hz
  obtain ⟨i, hi⟩ : ∃ i, MulOpposite.op (rankOneElt (ψ i) (ws i)) ∉ J := by
    by_contra hc
    push Not at hc
    refine hzJ ?_
    rw [hsum, show MulOpposite.op (∑ i, rankOneElt (ψ i) (ws i))
      = ∑ i, MulOpposite.op (rankOneElt (ψ i) (ws i)) from
      map_sum (MulOpposite.opAddEquiv : R_93 ≃+ R_93ᵐᵒᵖ) _ _]
    exact sum_mem fun i _ => hc i
  obtain ⟨χ, hχ, hχJ⟩ := exists_rankOne_idem_notMem hJ hi
  obtain ⟨eq1⟩ := nonempty_span_equiv_dualV hχ
  set Ne : Ideal R_93ᵐᵒᵖ := Ideal.span ({MulOpposite.op (rankOneElt χ (ws i))} : Set R_93ᵐᵒᵖ)
    with hNe
  have heNe : MulOpposite.op (rankOneElt χ (ws i)) ∈ Ne := Ideal.subset_span rfl
  have hsimple : IsSimpleModule R_93ᵐᵒᵖ ↥Ne := IsSimpleModule.congr eq1
  have hatom : IsAtom Ne := isSimpleModule_iff_isAtom.mp hsimple
  have hdisj : J ⊓ Ne = ⊥ := by
    refine hatom.2 _ (lt_of_le_of_ne inf_le_right fun h => hχJ ?_)
    have : MulOpposite.op (rankOneElt χ (ws i)) ∈ J ⊓ Ne := by rw [h]; exact heNe
    exact (Submodule.mem_inf.mp this).1
  have hcodisj : J ⊔ Ne = ⊤ := by
    refine hJ.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hχJ ?_)
    rw [h]
    exact Ideal.mem_sup_right heNe
  exact ⟨(Submodule.quotientEquivOfIsCompl J Ne
    ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hcodisj⟩).trans eq1⟩

/-- **Every simple right `R_93`-module satisfies Baer's criterion.**  This is the content of
Michler–Villamayor's *"every simple right `R` module is injective"* for their example. -/
theorem baer_quotient_maximal (J : Ideal R_93ᵐᵒᵖ) (hJ : J.IsMaximal) :
    Module.Baer R_93ᵐᵒᵖ (R_93ᵐᵒᵖ ⧸ J) := by
  by_cases hcase : ∀ z : R_93, R_93.toEnd z ∈ R_58S → MulOpposite.op z ∈ J
  · obtain ⟨e⟩ := nonempty_quotEquiv_dualQ hJ hcase
    exact Module.Baer.of_equiv e.symm baer_dualQ
  · push Not at hcase
    obtain ⟨z, hz, hzJ⟩ := hcase
    obtain ⟨e⟩ := nonempty_quotEquiv_dualV hJ hz hzJ
    exact Module.Baer.of_equiv e.symm baer_dualV

end R_93

end DartLean
