module

public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import Mathlib.LinearAlgebra.Dimension.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Dimension form of `MaxRingIND.exists_injective_set_of_baer`

The `K`-linear form of the interpolation argument.  Let `R` be a `K`-algebra (`K` a field), `E` an injective
left `R`-module and `π : E ↠ S`.  For orthogonal idempotents `(eᵢ)` the Baer criterion
interpolates: every family `vᵢ ∈ S` has some `w ∈ S` with `eᵢ w = eᵢ vᵢ` for all `i`
(`MaxRingIND.exists_interpolate_of_baer`).  If `eᵢ mᵢ ≠ 0`, the `K`-linear map
`w ↦ (eᵢ w)ᵢ : S → Sᶦ` therefore has the copy `c ↦ (cᵢ eᵢ mᵢ)ᵢ` of `Kᶦ` in its range, so
`dim_K Kᶦ ≤ dim_K S`.  With `S` a simple quotient of an injective hull in a left max ring and every
`eᵢ` full (`a eᵢ b = 1`), `S` is cyclic and `dim_K Kᶦ ≤ dim_K R`
(`MaxRingIND.rank_fun_le_of_P_148_left`). -/

namespace MaxRingIND

variable {R : Type u} [Ring R]

/-- **Interpolation through an injective module.** -/
theorem exists_interpolate_of_baer {E S : Type*} [AddCommGroup E] [Module R E]
    [AddCommGroup S] [Module R S] (hE : Module.Baer R E) (π : E →ₗ[R] S)
    (hπ : Function.Surjective π) {ι : Type*} {e : ι → R} (he : OrthogonalIdempotents e)
    (v : ι → S) : ∃ w : S, ∀ i, e i • w = e i • v i := by
  classical
  let f : ι → Submodule R R := fun i => Submodule.span R {e i}
  have hind : iSupIndep f := iSupIndep_span_of_orthogonalIdempotents he
  choose n hn using fun i => hπ (v i)
  let φ : ∀ i, f i →ₗ[R] E := fun i => (LinearMap.toSpanSingleton R E (n i)).comp (f i).subtype
  let L := DFinsupp.lsum ℕ fun i => (f i).subtype
  let E₀ := LinearEquiv.ofInjective L hind.dfinsupp_lsum_injective
  have hrange : LinearMap.range L = ⨆ i, f i := (Submodule.iSup_eq_range_dfinsupp_lsum f).symm
  let E' : (Π₀ i, f i) ≃ₗ[R] ↥(⨆ i, f i) := E₀.trans (LinearEquiv.ofEq _ _ hrange)
  let g : ↥(⨆ i, f i) →ₗ[R] E := (DFinsupp.lsum ℕ φ).comp E'.symm.toLinearMap
  have hy : ∀ i, e i ∈ f i := fun i => Submodule.mem_span_singleton_self _
  have hyI : ∀ i, e i ∈ ⨆ k, f k := fun i => Submodule.mem_iSup_of_mem i (hy i)
  have hE' : ∀ i, E'.symm ⟨e i, hyI i⟩ = DFinsupp.single i ⟨e i, hy i⟩ := by
    intro i
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change e i = L (DFinsupp.single i ⟨e i, hy i⟩)
    simp [L]
  obtain ⟨G, hG⟩ := hE (⨆ i, f i) g
  refine ⟨π (G 1), fun i => ?_⟩
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, hG (e i) (hyI i)]
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hE', DFinsupp.lsum_single]
  simp [φ, hn]

/-- **Dimension form.** -/
theorem rank_fun_le_of_P_148_left {K : Type u} [Field K] [Algebra K R] [Nontrivial R]
    (h : P_148.left R) {ι : Type u} {e : ι → R} (he : OrthogonalIdempotents e)
    (hfull : ∀ i, ∃ a b : R, a * e i * b = 1) : Module.rank K (ι → K) ≤ Module.rank K R := by
  have h' : ∀ (M : Type u) [AddCommGroup M] [Module R M], Nontrivial M →
      ∃ N : Submodule R M, IsCoatom N := h
  obtain ⟨E, _, _, j, hj, hEinj⟩ := exists_injective_embedding (R := R) R
  have : Nontrivial E := hj.nontrivial
  obtain ⟨N, hN⟩ := h' E inferInstance
  have : IsSimpleModule R (E ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have : Nontrivial (E ⧸ N) := IsSimpleModule.nontrivial R _
  have hm : ∀ i, ∃ m : E ⧸ N, e i • m ≠ 0 := fun i => by
    obtain ⟨a, b, hab⟩ := hfull i
    exact exists_smul_ne_zero_of_mul_mul_eq_one hab
  choose m hm using hm
  let _ : Module K (E ⧸ N) := Module.compHom (E ⧸ N) (algebraMap K R)
  have hsmul : ∀ (k : K) (z : E ⧸ N), k • z = algebraMap K R k • z := fun _ _ => rfl
  have hcomm : ∀ (r : R) (k : K) (z : E ⧸ N), r • (k • z) = k • (r • z) := by
    intro r k z
    rw [hsmul, hsmul, smul_smul, smul_smul, Algebra.commutes]
  let Φ : (E ⧸ N) →ₗ[K] (ι → E ⧸ N) :=
    { toFun := fun w i => e i • w
      map_add' := fun a b => by funext i; simp [smul_add]
      map_smul' := fun k w => by funext i; simp [hcomm] }
  let Ψ : (ι → K) →ₗ[K] (ι → E ⧸ N) :=
    { toFun := fun c i => c i • (e i • m i)
      map_add' := fun a b => by funext i; simp [add_smul]
      map_smul' := fun k c => by funext i; simp [mul_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    have hi : c i • (e i • m i) = 0 := congrFun hc i
    by_contra hci
    apply hm i
    rw [← one_smul K (e i • m i), ← inv_mul_cancel₀ hci, mul_smul, hi, smul_zero]
  have hle : LinearMap.range Ψ ≤ LinearMap.range Φ := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨w, hw⟩ := exists_interpolate_of_baer (Module.Baer.of_injective hEinj) N.mkQ
      N.mkQ_surjective he fun i => c i • m i
    exact ⟨w, funext fun i => by
      change e i • w = c i • (e i • m i)
      rw [hw i, hcomm]⟩
  -- `E ⧸ N` is cyclic
  obtain ⟨s, hs⟩ := exists_ne (0 : E ⧸ N)
  have htop : Submodule.span R {s} = ⊤ :=
    (eq_bot_or_eq_top (Submodule.span R {s})).resolve_left (by simpa using hs)
  let σ : R →ₗ[K] (E ⧸ N) :=
    { toFun := fun r => r • s
      map_add' := fun a b => add_smul a b s
      map_smul' := fun k r => by
        change (k • r) • s = algebraMap K R k • (r • s)
        rw [Algebra.smul_def, mul_smul] }
  have hσ : Function.Surjective σ := fun z => by
    have : z ∈ Submodule.span R {s} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨r, hr⟩
  calc Module.rank K (ι → K) = Module.rank K (LinearMap.range Ψ) :=
        (rank_range_of_injective Ψ hΨ).symm
    _ ≤ Module.rank K (LinearMap.range Φ) := Submodule.rank_mono hle
    _ ≤ Module.rank K (E ⧸ N) := rank_range_le Φ
    _ ≤ Module.rank K R := LinearMap.rank_le_of_surjective σ hσ

/-- Right-handed mirror of `rank_fun_le_of_P_148_left`. -/
theorem rank_fun_le_of_P_148_right {K : Type u} [Field K] [Algebra K R] [Nontrivial R]
    (h : P_148.right R) {ι : Type u} {e : ι → R} (he : OrthogonalIdempotents e)
    (hfull : ∀ i, ∃ a b : R, a * e i * b = 1) : Module.rank K (ι → K) ≤ Module.rank K R := by
  have := rank_fun_le_of_P_148_left (R := Rᵐᵒᵖ) (K := K) h (orthogonalIdempotents_op he)
    (fun i => by
      obtain ⟨a, b, hab⟩ := hfull i
      exact ⟨MulOpposite.op b, MulOpposite.op a, by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hab, MulOpposite.op_one]⟩)
  rwa [(MulOpposite.opLinearEquiv K : R ≃ₗ[K] Rᵐᵒᵖ).rank_eq.symm] at this

end MaxRingIND

end DartLean
