module

public import DartLean.Slop.Rings.R_151.Ultra
public import DartLean.Slop.Rings.R_151.Properties
public import DartLean.Slop.FPF.PiPIDFPF
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_79.Meta

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-! # `RING_000151` (`𝔸_ℚ`) is finitely pseudo-Frobenius (`PROP_000079`)

`𝔸_ℚ = 𝔸_∞ × 𝔸_f`, and FPF passes to finite products (`MP_5_P_79`).

* `𝔸_∞ = ∏_{v|∞} ℚ_v` is a product of fields, hence FPF (`PiPIDFPF.P_79_left_pi`).
* `𝔸_f` is the localization of `B = ∏_v 𝒪_v` (a product of PIDs, FPF by `PiPIDFPF`) at the nonzero
  integers: every finite adele has an integer denominator (`hden`; finitely many bad places, each
  cleared by `adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers`).  Given a f.g.
  faithful `𝔸_f`-module `M` with generators `G`, the `B`-span `M₀` of `G` is a f.g. faithful
  `B`-module, so `B` surjects from `M₀ⁿ`; each component form extends to `M`
  (`R_151.exists_extension`), giving an `𝔸_f`-linear `Mⁿ → 𝔸_f` hitting `1`.

This is a direct proof in place of the write-up's Faith–Page criterion (reduced + semihereditary +
`Q_c` injective).  `𝔸_ℚ` is commutative, so the right-hand cell DART asks for follows. -/

section

/-! ### Extending linear forms along an "integer-denominator" ring map

Let `ι : B → A` be a ring map such that every `a ∈ A` has an integer denominator
(`(s : A)·a ∈ ι(B)` for some nonzero `s ∈ ℤ`) and nonzero integers are units of `A`
(e.g. `B = ∏_p ℤ_p → A = 𝔸_f`).  Let `N` be an `A`-module, viewed as a `B`-module through `ι`, and
`N₀ ⊆ N` a `B`-submodule such that every element of `N` has an integer multiple in `N₀`.  Then
every `B`-linear form `g : N₀ → B` extends to an `A`-linear form `φ : N → A`,
`φ n = s⁻¹·ι(g(s·n))` (`exists_extension`). -/

namespace R_151

variable {B A N : Type*} [CommRing B] [CommRing A] (ι : B →+* A)
  [AddCommGroup N] [Module A N] [Module B N] (hcomp : ∀ (b : B) (n : N), b • n = ι b • n)

include hcomp

theorem intCast_smul (t : ℤ) (n : N) : (t : B) • n = (t : A) • n := by
  rw [hcomp, map_intCast]

/-- `g` commutes with integer scalars, read in `A`. -/
theorem g_int (N₀ : Submodule B N) (g : N₀ →ₗ[B] B) (t : ℤ) {m : N} (hm : m ∈ N₀)
    (htm : (t : A) • m ∈ N₀) : ι (g ⟨(t : A) • m, htm⟩) = (t : A) * ι (g ⟨m, hm⟩) := by
  have : (⟨(t : A) • m, htm⟩ : N₀) = (t : B) • ⟨m, hm⟩ := by
    apply Subtype.ext
    change (t : A) • m = (t : B) • m
    rw [intCast_smul ι hcomp]
  rw [this, g.map_smul, smul_eq_mul, map_mul, map_intCast]

theorem exists_extension (hunit : ∀ s : ℤ, s ≠ 0 → IsUnit (s : A))
    (hden : ∀ a : A, ∃ s : ℤ, s ≠ 0 ∧ ∃ b : B, (s : A) * a = ι b)
    (N₀ : Submodule B N) (hN₀ : ∀ n : N, ∃ s : ℤ, s ≠ 0 ∧ (s : A) • n ∈ N₀)
    (g : N₀ →ₗ[B] B) :
    ∃ φ : N →ₗ[A] A, ∀ (n : N) (hn : n ∈ N₀), φ n = ι (g ⟨n, hn⟩) := by
  classical
  choose s hs hsN using hN₀
  let φ0 : N → A := fun n => ↑(hunit (s n) (hs n)).unit⁻¹ * ι (g ⟨(s n : A) • n, hsN n⟩)
  -- characterization: `t·φ0 n = ι(g(t·n))` for every admissible integer `t`
  have key : ∀ (n : N) (t : ℤ) (ht : (t : A) • n ∈ N₀),
      (t : A) * φ0 n = ι (g ⟨(t : A) • n, ht⟩) := by
    intro n t ht
    have h1 : (s n : A) * ι (g ⟨(t : A) • n, ht⟩) = (t : A) * ι (g ⟨(s n : A) • n, hsN n⟩) := by
      have e1 : (s n : A) • (t : A) • n ∈ N₀ := by
        have := N₀.smul_mem (s n : B) ht; rwa [intCast_smul ι hcomp] at this
      have e2 : (t : A) • (s n : A) • n ∈ N₀ := by
        have := N₀.smul_mem (t : B) (hsN n); rwa [intCast_smul ι hcomp] at this
      rw [← g_int ι hcomp N₀ g (s n) ht e1, ← g_int ι hcomp N₀ g t (hsN n) e2]
      congr 2
      exact Subtype.ext (smul_comm _ _ _)
    have hu := hunit (s n) (hs n)
    calc (t : A) * φ0 n = ↑hu.unit⁻¹ * ((t : A) * ι (g ⟨(s n : A) • n, hsN n⟩)) := by
          simp only [φ0]; ring
      _ = ↑hu.unit⁻¹ * ((s n : A) * ι (g ⟨(t : A) • n, ht⟩)) := by rw [h1]
      _ = ι (g ⟨(t : A) • n, ht⟩) := by
          rw [← mul_assoc, hu.val_inv_mul, one_mul]
  have cancel : ∀ (t : ℤ), t ≠ 0 → ∀ x y : A, (t : A) * x = (t : A) * y → x = y :=
    fun t ht x y h => (hunit t ht).mul_left_cancel h
  refine ⟨{ toFun := φ0, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    set t : ℤ := s x * s y
    have ht0 : t ≠ 0 := mul_ne_zero (hs x) (hs y)
    have hx : (t : A) • x ∈ N₀ := by
      have := N₀.smul_mem (s y : B) (hsN x)
      rwa [intCast_smul ι hcomp, smul_smul, mul_comm, ← Int.cast_mul] at this
    have hy : (t : A) • y ∈ N₀ := by
      have := N₀.smul_mem (s x : B) (hsN y)
      rwa [intCast_smul ι hcomp, smul_smul, ← Int.cast_mul] at this
    have hxy : (t : A) • (x + y) ∈ N₀ := by rw [smul_add]; exact N₀.add_mem hx hy
    refine cancel t ht0 _ _ ?_
    rw [mul_add, key _ t hxy, key _ t hx, key _ t hy, ← map_add, ← g.map_add]
    congr 2
    exact Subtype.ext (smul_add _ _ _)
  · intro a x
    obtain ⟨u, hu0, b, hb⟩ := hden a
    set t : ℤ := u * s x
    have ht0 : t ≠ 0 := mul_ne_zero hu0 (hs x)
    have hax : (t : A) • (a • x) = b • ((s x : A) • x) := by
      rw [hcomp, ← hb, smul_smul, smul_smul]
      congr 1
      simp only [t, Int.cast_mul]
      ring
    have hmem : (t : A) • (a • x) ∈ N₀ := by rw [hax]; exact N₀.smul_mem b (hsN x)
    refine cancel t ht0 _ _ ?_
    change (t : A) * φ0 (a • x) = (t : A) * (a • φ0 x)
    rw [key _ t hmem]
    have : (⟨(t : A) • (a • x), hmem⟩ : N₀) = b • ⟨(s x : A) • x, hsN x⟩ :=
      Subtype.ext hax
    rw [this, g.map_smul, smul_eq_mul, map_mul, smul_eq_mul, ← hb]
    simp only [φ0, t, Int.cast_mul]
    have hu := hunit (s x) (hs x)
    calc (u : A) * a * ι (g ⟨(s x : A) • x, hsN x⟩)
        = (u : A) * a * ((s x : A) * (↑hu.unit⁻¹ * ι (g ⟨(s x : A) • x, hsN x⟩))) := by
          rw [← mul_assoc (s x : A), hu.mul_val_inv, one_mul]
      _ = _ := by ring
  · intro n hn
    change φ0 n = _
    have := key n 1 (by simpa using hn)
    simp only [Int.cast_one, one_mul] at this
    rw [this]
    congr 2
    exact Subtype.ext (one_smul _ _)

end R_151

end

namespace R_151

open R_151

/-- `B = ∏_v 𝒪_v`. -/
abbrev B := ∀ v : Pl, O v

/-- `B ↪ 𝔸_f`. -/
noncomputable def ι : B →+* FiniteAdeleRing ℤ ℚ where
  toFun := ofInt
  map_one' := FiniteAdeleRing.ext ℚ fun _ => rfl
  map_mul' _ _ := FiniteAdeleRing.ext ℚ fun _ => rfl
  map_zero' := FiniteAdeleRing.ext ℚ fun _ => rfl
  map_add' _ _ := FiniteAdeleRing.ext ℚ fun _ => rfl

theorem ι_apply (b : B) (v : Pl) : ι b v = (b v : v.adicCompletion ℚ) := rfl

theorem ι_injective : Function.Injective ι := fun a b h =>
  funext fun v => Subtype.ext (by
    have := congrArg (fun x : FiniteAdeleRing ℤ ℚ => x v) h
    simpa [ι_apply] using this)

theorem intCast_apply (s : ℤ) (v : Pl) : (s : FiniteAdeleRing ℤ ℚ) v = (s : v.adicCompletion ℚ) := by
  have := congrArg (fun x : FiniteAdeleRing ℤ ℚ => x v) (map_intCast ι s)
  rw [← this, ι_apply, Pi.intCast_apply]
  exact SubringClass.coe_intCast (OS v) s

theorem hunit (s : ℤ) (hs : s ≠ 0) : IsUnit (s : FiniteAdeleRing ℤ ℚ) := by
  have h : IsUnit ((s : ℚ)) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hs)
  have := h.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
  rwa [map_intCast] at this

theorem intCast_mem_OS (s : ℤ) (v : Pl) : (s : v.adicCompletion ℚ) ∈ OS v :=
  _root_.intCast_mem (OS v) s

theorem hden (a : FiniteAdeleRing ℤ ℚ) :
    ∃ s : ℤ, s ≠ 0 ∧ ∃ b : B, (s : FiniteAdeleRing ℤ ℚ) * a = ι b := by
  classical
  have hfin : {v : Pl | a v ∉ OS v}.Finite := a.cofinite_mem_adicCompletionIntegers
  choose c hc hca using fun v : Pl =>
    HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers (K := ℚ) v (a v)
  set s : ℤ := ∏ v ∈ hfin.toFinset, c v with hs
  have hs0 : s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => nonZeroDivisors.ne_zero (hc v)
  have hmem : ∀ v : Pl, (s : v.adicCompletion ℚ) * a v ∈ OS v := by
    intro v
    by_cases hv : v ∈ hfin.toFinset
    · rw [hs, ← Finset.mul_prod_erase _ _ hv, Int.cast_mul, mul_comm (c v : v.adicCompletion ℚ),
        mul_assoc]
      refine mul_mem (intCast_mem_OS _ v) ?_
      have := hca v
      rw [mul_comm] at this
      convert this using 2
      exact (map_intCast (algebraMap ℤ (v.adicCompletion ℚ)) (c v)).symm
    · have : a v ∈ OS v := by simpa using hv
      exact mul_mem (intCast_mem_OS _ v) this
  refine ⟨s, hs0, fun v => ⟨_, hmem v⟩, FiniteAdeleRing.ext ℚ fun v => ?_⟩
  rw [ι_apply]
  change (s : FiniteAdeleRing ℤ ℚ) v * a v = _
  rw [intCast_apply]

/-- **`𝔸_f` is FPF.** -/
theorem P_79_left_finiteAdeleRing : P_79.left (FiniteAdeleRing ℤ ℚ) := by
  classical
  intro M _ _ hfin hfaith
  let _ : Module B M := Module.compHom M ι
  have hcomp : ∀ (b : B) (m : M), b • m = ι b • m := fun _ _ => rfl
  obtain ⟨G, hG⟩ := hfin.fg_top
  set M₀ : Submodule B M := Submodule.span B (G : Set M)
  have hN₀ : ∀ m : M, ∃ s : ℤ, s ≠ 0 ∧ (s : FiniteAdeleRing ℤ ℚ) • m ∈ M₀ := by
    intro m
    have hm : m ∈ Submodule.span (FiniteAdeleRing ℤ ℚ) (G : Set M) := by
      rw [hG]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simpa using Submodule.subset_span hx⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨s, hs, hsx⟩ := hx
        obtain ⟨t, ht, hty⟩ := hy
        refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
        have h1 := M₀.smul_mem (t : B) hsx
        have h2 := M₀.smul_mem (s : B) hty
        rw [R_151.intCast_smul ι hcomp, smul_smul] at h1 h2
        rw [smul_add, Int.cast_mul]
        refine M₀.add_mem ?_ ?_
        · rwa [mul_comm] at h1
        · exact h2
    | smul a x _ hx =>
        obtain ⟨s, hs, hsx⟩ := hx
        obtain ⟨t, ht, b, hb⟩ := hden a
        refine ⟨t * s, mul_ne_zero ht hs, ?_⟩
        have h1 := M₀.smul_mem b hsx
        rw [hcomp, ← hb, smul_smul] at h1
        rw [smul_smul, Int.cast_mul]
        convert h1 using 2
        ring
  have hfinB : Module.Finite B M₀ := Module.Finite.span_of_finite B G.finite_toSet
  have hfaithB : FaithfulSMul B M₀ := by
    refine ⟨fun {b₁ b₂} h => ι_injective ?_⟩
    refine hfaith.eq_of_smul_eq_smul fun m => ?_
    have hgen : ∀ g ∈ (G : Set M), ι b₁ • g = ι b₂ • g := fun g hg =>
      congrArg Subtype.val (h ⟨g, Submodule.subset_span hg⟩)
    have hm : m ∈ Submodule.span (FiniteAdeleRing ℤ ℚ) (G : Set M) := by rw [hG]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
    | smul a x _ hx => rw [smul_comm, hx, smul_comm]
  obtain ⟨n, f, hf⟩ := PiPIDFPF.P_79_left_pi (A := O) M₀ hfinB hfaithB
  have hext : ∀ i : Fin n, ∃ φ : M →ₗ[FiniteAdeleRing ℤ ℚ] FiniteAdeleRing ℤ ℚ,
      ∀ (m : M) (hm : m ∈ M₀), φ m = ι ((f.comp (LinearMap.single B (fun _ => M₀) i)) ⟨m, hm⟩) :=
    fun i => R_151.exists_extension ι hcomp hunit hden M₀ hN₀ _
  choose φ hφ using hext
  let F : (Fin n → M) →ₗ[FiniteAdeleRing ℤ ℚ] FiniteAdeleRing ℤ ℚ :=
    ∑ i, (φ i).comp (LinearMap.proj i)
  obtain ⟨m₀, hm₀⟩ := hf 1
  have hF : F (fun i => (m₀ i : M)) = 1 := by
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have : ∑ i, (LinearMap.single B (fun _ => M₀) i) (m₀ i) = m₀ := by
      simpa using Finset.univ_sum_single m₀
    rw [Finset.sum_congr rfl fun i _ => hφ i (m₀ i) (m₀ i).property, ← map_sum]
    simp only [LinearMap.comp_apply, Subtype.coe_eta]
    rw [← map_sum f, this, hm₀, map_one]
  refine ⟨n, F, fun y => ⟨y • fun i => (m₀ i : M), ?_⟩⟩
  rw [map_smul, hF, smul_eq_mul, mul_one]

/-- **`𝔸_∞` is FPF**: a product of fields. -/
theorem P_79_left_infiniteAdeleRing : P_79.left (InfiniteAdeleRing ℚ) :=
  PiPIDFPF.P_79_left_pi (A := fun v : InfinitePlace ℚ => v.Completion)

end R_151

/-- **`𝔸_ℚ` is (left) FPF.** -/
@[dart_ring_property]
theorem P_79_left_R_151 : P_79.left R_151 :=
  P_79.well_defined R_151.equiv.symm
    (RingProperty.left_prod_of_MP_5 MP_5_P_79 R_151.P_79_left_infiniteAdeleRing
      R_151.P_79_left_finiteAdeleRing)

/-- **`𝔸_ℚ` is right FPF**, as DART's write-up records; it is commutative. -/
@[dart_ring_property]
theorem P_79_right_R_151 : P_79.right R_151 :=
  RingProperty.right_of_isMulCommutative P_1_R_151 P_79_left_R_151

end DartLean
