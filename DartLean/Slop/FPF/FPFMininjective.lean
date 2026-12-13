module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Socle.ModuleSocle
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

universe u

namespace DartLean

/-! # Left FPF rings with simple right socle are right mininjective (`T_101910`)

This project's own argument (lemma "FPF-MIN"); no published source is known.

Let `R` be left finitely pseudo-Frobenius, `S = Soc(R_R)` simple, `kR` a minimal right ideal and
`y ∈ R` with `r(k) ⊆ r(y)`.  Then `kR = S` and `y ∈ S`; `Δ = End(S_R)` is a division ring (Schur)
containing the left multiplications `λ_c` (`S` is a two-sided ideal), and `x ↦ y x` factors
through `kR` as some `δ ∈ Δ` with `δ k = y`.  Pick a `Δ`-complement `W` of `Δ k` in `S` and put
`K = R k + W` (a left ideal, since `λ_r ∈ Δ` preserves `W`).

* If `y ∉ R k`, the cyclic left module `R / K` is faithful: a nonzero `r` with `r R ⊆ K` lies in
  `S`, so `r R = S ∋ y`, i.e. `y = c k + w`, and `w = (δ - λ_c) k ∈ Δ k ∩ W = 0`.
* `K z = 0` forces `S z = 0`: write `s = δ' k + w`; then `(δ' k) z = δ'(k z) = 0` and `w z = 0`.

Left FPF makes `R / K` a generator, so `1 = Σ sᵢ zᵢ` with `K zᵢ = 0`; then
`k = Σ (k sᵢ) zᵢ = 0` (as `k sᵢ ∈ S`), a contradiction.  Hence `y ∈ R k`, which is right
mininjectivity by Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 2.1. -/

namespace FPFMin

open MulOpposite

variable {R : Type u} [Ring R]

/-- An elementwise minimal right ideal `kR` is an atom of the right ideal lattice. -/
theorem isAtom_span_op {k : R} (hk0 : k ≠ 0) (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k) :
    IsAtom (Ideal.span {op k} : Ideal Rᵐᵒᵖ) := by
  refine ⟨fun h => hk0 (op_injective (by simpa using Ideal.span_singleton_eq_bot.mp h)),
    fun J hJ => ?_⟩
  by_contra hne
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le ha)
  have hb : b * op k = op (k * b.unop) := by simp
  have hx : k * b.unop ≠ 0 := fun h => ha0 (by rw [hb, h, op_zero])
  obtain ⟨z, hz⟩ := hmin _ hx
  have hkJ : op k ∈ J := by
    have := J.smul_mem (op z) ha
    rwa [smul_eq_mul, hb, ← op_mul, hz] at this
  exact hJ.2 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hkJ))

/-- **FPF-MIN, elementwise** (simple right socle form). -/
theorem exists_eq_mul (hsoc : P_98.right R) (hfpf : P_79.left R) {k y : R} (hk0 : k ≠ 0)
    (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k)
    (hy : ∀ m : R, k * m = 0 → y * m = 0) : ∃ c, y = c * k := by
  have hS : IsSimpleModule Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) := hsoc
  set N : Ideal Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ with hN
  have hkN : op k ∈ N := TauCeti.le_socle
    (isSimpleModule_iff_isAtom.mpr (isAtom_span_op hk0 hmin)) (Ideal.mem_span_singleton_self _)
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  have hminy : ∀ x : R, y * x ≠ 0 → ∃ z, y * x * z = y := by
    intro x hx
    obtain ⟨z, hz⟩ := hmin x (fun h => hx (hy x h))
    refine ⟨z, ?_⟩
    have := hy (x * z - 1) (by rw [mul_sub, mul_one, ← mul_assoc, hz, sub_self])
    rwa [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at this
  have hyN : op y ∈ N := TauCeti.le_socle
    (isSimpleModule_iff_isAtom.mpr (isAtom_span_op hy0 hminy)) (Ideal.mem_span_singleton_self _)
  have htwo : N.IsTwoSided := socle_isTwoSided _
  let k' : N := ⟨op k, hkN⟩
  let y' : N := ⟨op y, hyN⟩
  have hk'0 : k' ≠ 0 := fun h => hk0 (op_injective (congrArg Subtype.val h))
  -- left multiplications as elements of `Δ = End(S_R)`
  let lam : R → Module.End Rᵐᵒᵖ N := fun c =>
    { toFun := fun n => ⟨(n : Rᵐᵒᵖ) * op c, htwo.mul_mem_of_left _ n.property⟩
      map_add' := fun a b => Subtype.ext (add_mul _ _ _)
      map_smul' := fun a n => Subtype.ext (by simp [mul_assoc]) }
  have hlam : ∀ c (n : N), ((lam c n : N) : Rᵐᵒᵖ) = (n : Rᵐᵒᵖ) * op c := fun _ _ => rfl
  -- the map `k x ↦ y x` as an element of `Δ`
  obtain ⟨δ, hδ⟩ : ∃ δ : Module.End Rᵐᵒᵖ N, δ k' = y' := by
    let gk : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] N := LinearMap.toSpanSingleton Rᵐᵒᵖ N k'
    let gy : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] N := LinearMap.toSpanSingleton Rᵐᵒᵖ N y'
    have hsurj : Function.Surjective gk :=
      (isSimpleModule_iff_toSpanSingleton_surjective.mp hS).2 k' hk'0
    have hker : LinearMap.ker gk ≤ LinearMap.ker gy := by
      intro a ha
      rw [LinearMap.mem_ker] at ha ⊢
      have h1 : op (k * a.unop) = 0 := by
        have := congrArg Subtype.val ha
        simpa [gk, k'] using this
      have h2 := hy a.unop (op_injective (by simpa using h1))
      apply Subtype.ext
      simpa [gy, y'] using congrArg op h2
    let e := gk.quotKerEquivOfSurjective hsurj
    refine ⟨(LinearMap.ker gk).liftQ gy hker ∘ₗ e.symm.toLinearMap, ?_⟩
    have he : e.symm k' = Submodule.Quotient.mk 1 := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      simp [e, gk]
    simp [he, gy]
  obtain ⟨W, hW⟩ := @Submodule.exists_isCompl (Module.End Rᵐᵒᵖ N) N _ _ _
    (Submodule.span (Module.End Rᵐᵒᵖ N) {k'})
  -- the left ideal `K = R k + W`
  let K : Ideal R :=
    { carrier := {r | ∃ c : R, ∃ w ∈ W, r = c * k + (w : Rᵐᵒᵖ).unop}
      add_mem' := by
        rintro _ _ ⟨c₁, w₁, hw₁, rfl⟩ ⟨c₂, w₂, hw₂, rfl⟩
        refine ⟨c₁ + c₂, w₁ + w₂, W.add_mem hw₁ hw₂, ?_⟩
        simp only [Submodule.coe_add, unop_add, add_mul]
        abel
      zero_mem' := ⟨0, 0, W.zero_mem, by simp⟩
      smul_mem' := by
        rintro r _ ⟨c, w, hw, rfl⟩
        refine ⟨r * c, lam r w, W.smul_mem (lam r) hw, ?_⟩
        simp [hlam, mul_add, mul_assoc] }
  have hKN : ∀ x ∈ K, op x ∈ N := by
    rintro _ ⟨c, w, -, rfl⟩
    rw [op_add, op_mul, op_unop]
    exact N.add_mem (htwo.mul_mem_of_left _ hkN) w.property
  have hkK : k ∈ K := ⟨1, 0, W.zero_mem, by simp⟩
  -- elements of `S` kill what `K` kills
  have hkill : ∀ z : R, (∀ l ∈ K, l * z = 0) → ∀ n : N, (n : Rᵐᵒᵖ).unop * z = 0 := by
    intro z hz n
    have hn : n ∈ Submodule.span (Module.End Rᵐᵒᵖ N) {k'} ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hn
    obtain ⟨δ', rfl⟩ := Submodule.mem_span_singleton.mp ha
    have h1 : op z • k' = 0 := Subtype.ext (by
      change op z * op k = 0
      rw [← op_mul, hz k hkK, op_zero])
    have h2 : (δ' • k' : N) = δ' k' := rfl
    have h3 : ((δ' k' : N) : Rᵐᵒᵖ).unop * z = ((δ' (op z • k') : N) : Rᵐᵒᵖ).unop := by
      rw [LinearMap.map_smul]; simp
    have h4 : (w : Rᵐᵒᵖ).unop * z = 0 := hz _ ⟨0, w, hw, by simp⟩
    rw [Submodule.coe_add, unop_add, add_mul, h2, h3, h1, map_zero, h4]
    simp
  by_contra hc
  -- `R / K` is faithful
  have hfaith : ∀ r : R, (∀ s, r * s ∈ K) → r = 0 := by
    intro r hr
    by_contra hr0
    have hrN : op r ∈ N := by simpa using hKN _ (hr 1)
    let r' : N := ⟨op r, hrN⟩
    have hr'0 : r' ≠ 0 := fun h => hr0 (op_injective (congrArg Subtype.val h))
    obtain ⟨a, ha⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp hS).2 r' hr'0 y'
    have hya : y = r * a.unop := by
      have := congrArg (fun n : N => ((n : Rᵐᵒᵖ)).unop) ha
      simpa [r', y'] using this.symm
    obtain ⟨c, w, hw, hcw⟩ := hya ▸ hr a.unop
    apply hc
    refine ⟨c, ?_⟩
    have hwc : w = (δ - lam c) • k' := by
      apply Subtype.ext
      apply unop_injective
      change (w : Rᵐᵒᵖ).unop = ((δ k' - lam c k' : N) : Rᵐᵒᵖ).unop
      rw [hδ, Submodule.coe_sub, hlam, unop_sub]
      simp [y', k', hcw]
    have hw0 : w = 0 := by
      refine (Submodule.disjoint_def.mp hW.disjoint) w ?_ hw
      rw [hwc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    simpa [hw0] using hcw
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf K K (fun r h _ => hfaith r h)
  have hks : ∀ s : R, op (k * s) ∈ N := fun s => by
    rw [op_mul]; exact N.smul_mem (op s) hkN
  apply hk0
  have := congrArg (k * ·) hsum
  simp only [mul_one, Finset.mul_sum, mul_add] at this
  rw [← this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  have e₁ := hkill _ (hz₁ i) ⟨_, hks (s₁ i)⟩
  have e₂ := hkill _ (hz₂ i) ⟨_, hks (s₂ i)⟩
  simp only [unop_op] at e₁ e₂
  rw [e₁, e₂, add_zero]

end FPFMin

end DartLean
