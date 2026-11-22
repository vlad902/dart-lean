module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.FPF.PageSemiperfectFPF
public import DartLean.Slop.ChainConditions.Goldie

@[expose] public section

universe u

namespace DartLean

/-! # `T_100528` — a semiperfect right FPF ring is left Ore

**Citation** (`T_100528/CITE.yaml`): T. G. Faticoni, *Localization in finite dimensional FPF
rings*, Pacific J. Math. 134 (1988) 79–99, Proposition 4.9 (for a semiperfect right FPF ring the
classical left quotient ring exists and equals `Qʳ_max(R)`).

**Proof** (left-handed core `P_94_right_of_P_25_of_P_79_left`: semiperfect + left FPF ⟹ right
Ore).  No quotient *ring* is built; everything happens in an injective hull `ι : R ↪ E` of `_R R`.

* **Page's Theorem 2.1** (S. S. Page, *Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401;
  `PageFPF.exists_eq_span_singleton`): every f.g. `N` with `ι R ⊆ N ⊆ E` is `R d` with `x ↦ x d`
  injective.  Consequence: `E` has no regular torsion — if `s` is left regular and `s y = 0`,
  write `ι R + R y = R d`, `y = c d`; then `s c = 0`, so `y = 0`.
* Call `m ∈ E` *Lambek* if every `θ ∈ End(E)` killing `ι R` kills `m`.
* For `s ∈ R⁰`, the extension `φ` of `ι x ↦ ι(x s)` is an automorphism of `E` (its kernel misses
  `ι R`, and its range is an injective summand containing the essential `ι(R s)`, Goldie's
  `isEssential_range_mulRight` with finite uniform dimension from Faith–Page 2.1A).  So
  `u = φ⁻¹(ι 1)` satisfies `s u = ι 1`, and `u` is Lambek (`s θ(u) = θ(ι 1) = 0`, no torsion).
* Given `r`, extend `ι x ↦ ι(x r)` to `ψ`, and put `q = ψ(u)`, a Lambek element with
  `s q = ι r`.  Page gives `ι R + R q = R d`; write `ι 1 = a d`, `q = b d`.  Then
  `(r a - s b) d = 0`, so `r a = s b`.  `a` is right regular since `x a d = ι x`; it is left regular
  because `δ : ι x ↦ x d` extends to an automorphism `δ` of `E` with `δ(ι (x a)) = ι x`, so for
  `a y = 0` the extension `Y` of `ι x ↦ ι(x y)` makes `Y δ⁻¹` kill `ι R`, hence kill the Lambek
  element `d`, giving `ι y = Y(ι 1) = Y(δ⁻¹ d) = 0`.
-/

namespace T100528

open PageFPF MulOpposite

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}

/-- An endomorphism of an injective hull that is injective on `ι R` and whose range contains an
essential submodule is bijective. -/
theorem bijective_of (hhull : IsInjectiveHull ι) (φ : E →ₗ[R] E)
    (h1 : ∀ x, φ (ι x) = 0 → x = 0) {N : Submodule R E} (hN : IsEssential N)
    (hNle : N ≤ LinearMap.range φ) : Function.Bijective φ := by
  have hkerbot : LinearMap.ker φ = ⊥ := by
    by_contra hne
    obtain ⟨y, ⟨⟨x, rfl⟩, hyk⟩, hy0⟩ :=
      (Submodule.ne_bot_iff _).mp (hhull.essential_range _ hne)
    exact hy0 (by rw [h1 x hyk, map_zero])
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hkerbot
  have hrangeinj : Module.Injective R (LinearMap.range φ) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective φ hinj) hhull.injective_module
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hrangeinj
  exact ⟨hinj, LinearMap.range_eq_top.mp (eq_top_of_isCompl_of_isEssential hC (hN.mono hNle))⟩

/-- The image under `ι` of an essential left ideal is essential in the hull. -/
theorem isEssential_map (hhull : IsInjectiveHull ι) {L : Submodule R R} (hL : IsEssential L) :
    IsEssential (L.map ι) := by
  have := (isEssentialIn_top_iff.mpr hL).map hhull.injective_map
  rw [Submodule.map_top] at this
  exact isEssentialIn_top_iff.mp (this.trans (isEssentialIn_top_iff.mpr hhull.essential_range))

end T100528

open T100528 PageFPF MulOpposite in
/-- **Left-handed core of T_100528**: a semiperfect left FPF ring is right Ore.  (Faticoni 1988,
Prop. 4.9, mirrored; via Page 1983, Thm 2.1.) -/
theorem P_94_right_of_P_25_of_P_79_left {R : Type u} [Ring R] (h25 : P_25 R)
    (h79 : P_79.{u}.left R) : P_94.right R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have hι := hhull.injective_map
  have hess := hhull.essential_range
  have hdim : HasFiniteUniformDimension R R :=
    InjectivityRules.P_85_left_of_semiperfect_fpf h25 h79
  have ext : ∀ f : R →ₗ[R] E, ∃ F : E →ₗ[R] E, ∀ x, F (ι x) = f x :=
    fun f => hhull.injective_module.out ι hι f
  have hfgι : (LinearMap.range ι).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := R)).map ι
  -- Page's theorem for `ι R + R y`
  have page : ∀ y : E, ∃ d : E, LinearMap.range ι ⊔ Submodule.span R {y} = Submodule.span R {d} ∧
      ∀ x : R, x • d = 0 → x = 0 := by
    intro y
    obtain ⟨d, -, hd, hann⟩ := exists_eq_span_singleton h25 h79 hι hess
      (N := LinearMap.range ι ⊔ Submodule.span R {y}) (hfgι.sup (Submodule.fg_span_singleton y))
      le_sup_left
    exact ⟨d, hd, hann⟩
  -- no regular torsion in `E`
  have htf : ∀ (y : E) (s : R), (∀ c, s * c = 0 → c = 0) → s • y = 0 → y = 0 := by
    intro y s hs hsy
    obtain ⟨d, hd, hann⟩ := page y
    have hy : y ∈ Submodule.span R {d} :=
      hd ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_smul] at hsy
    rw [hs c (hann _ hsy), zero_smul]
  let Lam : E → Prop := fun m => ∀ θ : E →ₗ[R] E, (∀ x, θ (ι x) = 0) → θ m = 0
  have hι1 : ∀ x : R, x • ι 1 = ι x := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  -- the elementwise right Ore condition
  have hore : ∀ (r s : R), s ∈ nonZeroDivisors R →
      ∃ a ∈ nonZeroDivisors R, ∃ b, r * a = s * b := by
    intro r s hs
    have hsR : ∀ x : R, x * s = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hs).2 x hx
    have hsL : ∀ x : R, s * x = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hs).1 x hx
    -- `s` acts invertibly on `E`
    obtain ⟨φ, hφ⟩ := ext (ι ∘ₗ LinearMap.mulRight R s)
    have hφbij : Function.Bijective φ := by
      refine bijective_of hhull φ (fun x hx => hsR x (hι ?_))
        (isEssential_map hhull (Goldie.isEssential_range_mulRight hdim hsR)) ?_
      · rw [hφ x] at hx; simpa using hx
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨ι x, by simp [hφ x]⟩
    obtain ⟨u, hu⟩ := hφbij.2 (ι 1)
    have hsu : s • u = ι 1 := hφbij.1 (by rw [map_smul, hu, hφ 1, hι1]; simp)
    have hLu : Lam u := by
      intro θ hθ
      refine htf _ s hsL ?_
      rw [← map_smul, hsu, hθ 1]
    -- `q = ψ(u)`
    obtain ⟨ψ, hψ⟩ := ext (ι ∘ₗ LinearMap.mulRight R r)
    set q := ψ u with hqdef
    have hsq : s • q = ι r := by
      rw [hqdef, ← map_smul, hsu, hψ 1]; simp
    have hLq : Lam q := by
      intro θ hθ
      exact hLu (θ ∘ₗ ψ) (fun x => by simp [hψ x, hθ])
    obtain ⟨d, hd, hann⟩ := page q
    have hLd : Lam d := by
      intro θ hθ
      have hdmem : d ∈ LinearMap.range ι ⊔ Submodule.span R {q} :=
        hd ▸ Submodule.mem_span_singleton_self d
      obtain ⟨_, ⟨z, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hdmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_add, map_smul, hθ z, hLq θ hθ, smul_zero, add_zero]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (hd ▸ Submodule.mem_sup_left (⟨1, rfl⟩ : ι 1 ∈ LinearMap.range ι))
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
      (hd ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
    have hrasb : r * a = s * b := by
      rw [← sub_eq_zero]
      refine hann _ ?_
      rw [sub_smul, ← smul_smul, ← smul_smul, ha, hb, hsq, hι1, sub_self]
    have haR : ∀ x : R, x * a = 0 → x = 0 := by
      intro x hx
      apply hι
      rw [← hι1, ← ha, smul_smul, hx, zero_smul, map_zero]
    have haL : ∀ y : R, a * y = 0 → y = 0 := by
      intro y hy
      obtain ⟨δ, hδ⟩ := ext (LinearMap.toSpanSingleton R E d)
      have hδbij : Function.Bijective δ := by
        refine bijective_of hhull δ (fun x hx => hann x (by simpa [hδ x] using hx)) hess ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨ι (x * a), by rw [hδ, LinearMap.toSpanSingleton_apply, ← smul_smul, ha, hι1]⟩
      set α := (LinearEquiv.ofBijective δ hδbij).symm
      have hαι : ∀ x : R, α (ι x) = ι (x * a) := by
        intro x
        apply (LinearEquiv.ofBijective δ hδbij).injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply, hδ,
          LinearMap.toSpanSingleton_apply, ← smul_smul, ha, hι1]
      have hαd : α d = ι 1 := by
        apply (LinearEquiv.ofBijective δ hδbij).injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply, hδ,
          LinearMap.toSpanSingleton_apply, one_smul]
      obtain ⟨Yt, hYt⟩ := ext (ι ∘ₗ LinearMap.mulRight R y)
      have h0 := hLd (Yt ∘ₗ (α : E →ₗ[R] E)) (fun x => by
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hαι, hYt,
          LinearMap.mulRight_apply, mul_assoc, hy, mul_zero, map_zero])
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hαd, hYt,
        LinearMap.mulRight_apply, one_mul] at h0
      exact hι (by rw [h0, map_zero])
    exact ⟨a, mem_nonZeroDivisors_iff.mpr ⟨haL, haR⟩, b, hrasb⟩
  -- package as `P_94.right R = P_94 Rᵐᵒᵖ`
  have hop : ∀ {x : Rᵐᵒᵖ}, x ∈ nonZeroDivisors Rᵐᵒᵖ ↔ x.unop ∈ nonZeroDivisors R := by
    intro x
    simp only [mem_nonZeroDivisors_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => op_injective (h2 (op y) (unop_injective (by simpa using hy))),
        fun y hy => op_injective (h1 (op y) (unop_injective (by simpa using hy)))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => unop_injective (h2 y.unop (op_injective (by simpa using hy))),
        fun y hy => unop_injective (h1 y.unop (op_injective (by simpa using hy)))⟩
  choose a ha b hab using hore
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : Rᵐᵒᵖ) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ op (b r.unop s.val.unop (hop.mp s.property))
    oreDenom := fun r s ↦ ⟨op (a r.unop s.val.unop (hop.mp s.property)),
      hop.mpr (ha r.unop s.val.unop (hop.mp s.property))⟩
    ore_eq := fun r s ↦ by
      apply unop_injective
      simp only [unop_mul, unop_op]
      exact hab r.unop s.val.unop (hop.mp s.property) }⟩

variable {R : Type u} [Ring R]

/-- **T_100528**: semiperfect ∧ right FPF ⟹ left Ore. -/
@[dart_ring_theorem]
theorem T_100528 : P_25 R ∧ P_79.{u}.right R → P_94.left R := fun ⟨h25, h79⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (P_94_right_of_P_25_of_P_79_left (R := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_25).mp h25) h79)

/-- Mirror of **T_100528**: semiperfect ∧ left FPF ⟹ right Ore. -/
theorem T_100528_right : P_25 R ∧ P_79.{u}.left R → P_94.right R := fun ⟨h25, h79⟩ =>
  P_94_right_of_P_25_of_P_79_left h25 h79

end DartLean
