module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_156.Def


@[expose] public section

universe u

namespace DartLean

/-! # Square-free rings are McCoy; quasi-continuous rings with small Peirce corners are square free

* `exists_isMaximal_coeff_mem_of_smul`.  Let `S` be left quasi-duo, `M` a left
  `S`-module, `F ∈ S[X]` and `ν = (ν_j)` a finitely supported nonzero sequence in `M` with
  `∑_{i+j=n} F_i • ν_j = 0` for all `n`.  Then all coefficients of `F` lie in one maximal left
  ideal of `S`.  (Simple quotient `V` of the submodule spanned by the `ν_j`, `𝔪 = ann(v)` is
  two-sided, so `S ⧸ 𝔪` acts on `V` as a division ring; compare top coefficients.)  This is the
  module version of `LocalQuasiDuoMcCoy.exists_isMaximal_coeff_mem`.
* **`End_R(E)` is left quasi-duo** for an injective `NoShift` module `E` (e.g. the injective hull
  of a square-free module): endomorphisms with essential kernel lie in every maximal left ideal
  (`1 - q` is bijective), and modulo them the ring is strongly regular
  (`QCNonIBN.P_12_quot`, Lam, *Lectures on Modules and Rings*, 13.1 and Mohamed–Müller,
  *Continuous and Discrete Modules*, Lemma 3.4), hence duo.
* `P_156_left_of_sqFree`.  If `_R R` is square free then `R` is left McCoy.  Let
  `f g = 0`, `f ≠ 0`, and suppose the coefficients `b_t` of `g` have no common nonzero left
  annihilator.  In `E = E(_R R)` extend `y ↦ y b_t` to `β_t ∈ End(E)`; the map `x ↦ (β_t x)_t` is
  injective (its kernel misses `R`), so splits: `∑ γ_t β_t = 1`.  The polynomial `F = ∑ β_t X^t`
  kills `f` viewed in `E[X]`, so `exists_isMaximal_coeff_mem_of_smul` puts all `β_t` in one maximal
  left ideal, which then contains `1`.
* `sqFree_top_of_isQC`.  A left quasi-continuous ring in which every square-zero
  element lies in `J(R)` is square free: separate `U ≅ V` (`U ∩ V = 0`) into complementary
  summands `X ⊇ U`, `T ⊇ V` (Mohamed–Müller 2.8), extend `θ` and `θ⁻¹` across them
  (Mohamed–Müller 2.10): `x = x u w` on `U` with `u ∈ e R (1 - e)` square-zero, so `u w ∈ J`.
  Left quasi-duo, right quasi-duo and NI rings all put square-zero elements in `J`.
-/

namespace SquareFreeMcCoy

open Polynomial QuasiContIC QCTypes QCNonIBN

section LemmaT

variable {S : Type u} [Ring S] {M : Type*} [AddCommGroup M] [Module S M]

/-- **Module version.**  Over a left quasi-duo `S`, if `F ∈ S[X]` kills a finitely
supported nonzero sequence `ν` in a left `S`-module (`∑_{i+j=n} F_j • ν_i = 0`), then all
coefficients of `F` lie in one maximal left ideal. -/
theorem exists_isMaximal_coeff_mem_of_smul (h96 : P_96.left S) (F : S[X]) (ν : ℕ → M)
    {n₀ : ℕ} (hν0 : ν n₀ ≠ 0) {N : ℕ} (hνN : ∀ j, N < j → ν j = 0)
    (hcoef : ∀ n, ∑ x ∈ Finset.antidiagonal n, F.coeff x.2 • ν x.1 = 0) :
    ∃ 𝔪 : Ideal S, 𝔪.IsMaximal ∧ ∀ i, F.coeff i ∈ 𝔪 := by
  classical
  set C : Submodule S M := Submodule.span S (ν '' ((Finset.range (N + 1) : Finset ℕ) : Set ℕ))
    with hC
  have hmemC : ∀ j, ν j ∈ C := by
    intro j
    by_cases hj : j ≤ N
    · exact Submodule.subset_span ⟨j, by simp; omega, rfl⟩
    · rw [hνN j (by omega)]; exact C.zero_mem
  have hfin : Module.Finite S C :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span ((Finset.range (N + 1)).finite_toSet.image ν))
  set β : ℕ → C := fun j => ⟨ν j, hmemC j⟩ with hβ
  have hCnt : Nontrivial C := ⟨⟨β n₀, 0, fun h => hν0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : Submodule S C, IsCoatom K := by
    rcases IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule S C) with h | ⟨K, hK⟩
    · exact absurd h bot_ne_top
    · exact ⟨K, hK.1⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, β n₁ ∉ K := by
    by_contra hcon
    push Not at hcon
    apply hK.1
    rw [eq_top_iff]
    rintro c -
    have hle : C ≤ K.map C.subtype := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, -, rfl⟩
      exact ⟨β n, hcon n, rfl⟩
    obtain ⟨k, hk, hkc⟩ := hle c.property
    rwa [show k = c from Subtype.ext hkc] at hk
  set V := C ⧸ K with hV
  have hsimple : IsSimpleModule S V := (isSimpleModule_iff_isCoatom).mpr hK
  set bv : ℕ → V := fun j => Submodule.Quotient.mk (β j) with hbv
  set v : V := bv n₁ with hv
  have hv0 : v ≠ 0 := (Submodule.Quotient.mk_eq_zero K).not.mpr hn₁
  set φ : S →ₗ[S] V := LinearMap.toSpanSingleton S V v with hφ
  set 𝔪 : Ideal S := LinearMap.ker φ with h𝔪
  have hmem𝔪 : ∀ r : S, r ∈ 𝔪 ↔ r • v = 0 := fun r => by
    simp [h𝔪, hφ, LinearMap.toSpanSingleton_apply]
  have hrange : LinearMap.range φ = ⊤ := by
    have hne : LinearMap.range φ ≠ ⊥ := by
      intro hc
      have h1 : φ 1 ∈ LinearMap.range φ := ⟨1, rfl⟩
      rw [hc] at h1
      exact hv0 (by simpa [hφ, LinearMap.toSpanSingleton_apply] using h1)
    exact (hsimple.eq_bot_or_eq_top _).resolve_left hne
  have hspan : ∀ w : V, ∃ t : S, t • v = w := by
    intro w
    have hw : w ∈ LinearMap.range φ := hrange ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := hw
    exact ⟨t, by simpa [hφ, LinearMap.toSpanSingleton_apply] using ht⟩
  have hmax : 𝔪.IsMaximal := by
    obtain ⟨e⟩ : Nonempty ((S ⧸ 𝔪) ≃ₗ[S] V) :=
      ⟨(φ.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange |>.trans Submodule.topEquiv)⟩
    have hs : IsSimpleModule S (S ⧸ 𝔪) := IsSimpleModule.congr e
    exact Ideal.isMaximal_def.mpr ((isSimpleModule_iff_isCoatom).mp hs)
  have hkill : ∀ m ∈ 𝔪, ∀ w : V, m • w = 0 := by
    intro m hm w
    obtain ⟨t, rfl⟩ := hspan w
    rw [smul_smul]
    exact (hmem𝔪 _).mp (h96 𝔪 hmax m hm t)
  have hinj : ∀ a : S, a ∉ 𝔪 → ∀ w : V, a • w = 0 → w = 0 := by
    intro a ha w haw
    obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv ha
    calc w = (1 : S) • w := (one_smul _ _).symm
      _ = y • (a • w) + i • w := by rw [← hyi, add_smul, mul_smul]
      _ = 0 := by rw [haw, smul_zero, hkill i hi w, add_zero]
  have hcoefV : ∀ n, ∑ x ∈ Finset.antidiagonal n, F.coeff x.2 • bv x.1 = 0 := by
    intro n
    have hC0 : ∑ x ∈ Finset.antidiagonal n, F.coeff x.2 • β x.1 = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul, hβ, Submodule.coe_zero] using hcoef n
    have := congrArg K.mkQ hC0
    rw [map_sum, map_zero] at this
    simpa [hbv] using this
  have hbvN : ∀ j, N < j → bv j = 0 := by
    intro j hj
    rw [hbv]
    simp only
    rw [show β j = 0 from Subtype.ext (by simpa [hβ] using hνN j hj)]
    simp
  refine ⟨𝔪, hmax, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  set Sset := F.support.filter (fun i => F.coeff i ∉ 𝔪) with hSdef
  set Tset := (Finset.range (N + 1)).filter (fun j => bv j ≠ 0) with hTdef
  have hi₁S : i₁ ∈ Sset := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨mem_support_iff.mpr (fun h => hi₁ (by rw [h]; exact 𝔪.zero_mem)), hi₁⟩
  have hn₁T : n₁ ∈ Tset := by
    rw [hTdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hv0⟩
    by_contra hlt
    exact hv0 (hbvN n₁ (by omega))
  set i₀ := Sset.max' ⟨i₁, hi₁S⟩ with hi₀
  set j₀ := Tset.max' ⟨n₁, hn₁T⟩ with hj₀
  have hi₀S : i₀ ∈ Sset := Sset.max'_mem _
  have hj₀T : j₀ ∈ Tset := Tset.max'_mem _
  have hcS : ∀ i, i₀ < i → F.coeff i ∈ 𝔪 := by
    intro i hlt
    by_contra hne
    have hmem : i ∈ Sset := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨mem_support_iff.mpr (fun h => hne (by rw [h]; exact 𝔪.zero_mem)), hne⟩
    have := Sset.le_max' i hmem
    omega
  have hcT : ∀ j, j₀ < j → bv j = 0 := by
    intro j hlt
    by_cases hjN : N < j
    · exact hbvN j hjN
    by_contra hne
    have hmem : j ∈ Tset := by
      rw [hTdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hne⟩
    have := Tset.le_max' j hmem
    omega
  have hzero := hcoefV (j₀ + i₀)
  rw [Finset.sum_eq_single_of_mem ((j₀, i₀) : ℕ × ℕ) (Finset.mem_antidiagonal.mpr rfl)]
    at hzero
  · exact (Finset.mem_filter.mp hj₀T).2
      (hinj _ (Finset.mem_filter.mp hi₀S).2 _ hzero)
  · rintro ⟨j, i⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    simp only at hij ⊢
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hcT j (by omega), smul_zero]
    · exact absurd (Prod.ext (by simp only; omega) h) hne
    · exact hkill _ (hcS i h) _

end LemmaT

section Reduced

/-- In a reduced ring every idempotent is central. -/
theorem mul_comm_of_idempotent {A : Type*} [Ring A] [IsReduced A] {e : A} (he : e * e = e)
    (c : A) : e * c = c * e := by
  have hfe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have hef : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h1 : (e * c * (1 - e)) ^ 2 = 0 := by
    calc (e * c * (1 - e)) ^ 2 = e * c * ((1 - e) * e) * c * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hfe]; simp
  have h2 : ((1 - e) * c * e) ^ 2 = 0 := by
    calc ((1 - e) * c * e) ^ 2 = (1 - e) * c * (e * (1 - e)) * c * e := by noncomm_ring
      _ = 0 := by rw [hef]; simp
  have a1 := IsReduced.eq_zero _ ⟨2, h1⟩
  have a2 := IsReduced.eq_zero _ ⟨2, h2⟩
  have b1 : e * c = e * c * e := by
    rw [mul_sub, mul_one, sub_eq_zero] at a1; exact a1
  have b2 : c * e = e * c * e := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at a2; rw [a2, mul_assoc]
  rw [b1, b2]

/-- In a reduced ring, `a = a b a` gives `a c = a c b a` for every `c`. -/
theorem mul_eq_mul_mul_of_regular {A : Type*} [Ring A] [IsReduced A] {a b : A}
    (hab : a = a * b * a) (c : A) : a * c = a * c * b * a := by
  have he : (b * a) * (b * a) = b * a := by
    calc (b * a) * (b * a) = b * (a * b * a) := by noncomm_ring
      _ = b * a := by rw [← hab]
  calc a * c = a * b * a * c := by rw [← hab]
    _ = a * ((b * a) * c) := by noncomm_ring
    _ = a * (c * (b * a)) := by rw [mul_comm_of_idempotent he]
    _ = a * c * b * a := by noncomm_ring

end Reduced

section EndQD

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- Over an injective `E`, `1 - q` is invertible when `q` has essential kernel. -/
theorem isUnit_one_sub_of_mem_singularIdeal (hE : Module.Injective R E) {q : Module.End R E}
    (hq : q ∈ QCNonIBN.singularIdeal R E) : IsUnit (1 - q) := by
  rw [Module.End.isUnit_iff]
  have hinj : Function.Injective ((1 : Module.End R E) - q) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    apply hq _ hne
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    have h1 : q x = 0 := hx1
    have h2 : ((1 : Module.End R E) - q) x = 0 := hx2
    rw [LinearMap.sub_apply, h1, sub_zero] at h2
    exact (Submodule.mem_bot R).mpr h2
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]
  have hI : Module.Injective R (LinearMap.range ((1 : Module.End R E) - q)) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective _ hinj) hE
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hI
  have hle : LinearMap.ker q ≤ LinearMap.range ((1 : Module.End R E) - q) := fun x hx =>
    ⟨x, by rw [LinearMap.sub_apply, show q x = 0 from hx, sub_zero]; rfl⟩
  have hC0 : C = ⊥ := by
    by_contra hne
    apply hq C hne
    rw [eq_bot_iff]
    intro x hx
    exact hC.disjoint.le_bot ⟨hle hx.1, hx.2⟩
  rw [hC0] at hC
  exact eq_top_of_isCompl_bot hC

/-- Over an injective `E`, every maximal left ideal of `End(E)` contains the endomorphisms with
essential kernel. -/
theorem singularIdeal_le_of_isMaximal (hE : Module.Injective R E)
    {I : Ideal (Module.End R E)} (hI : I.IsMaximal) : QCNonIBN.singularIdeal R E ≤ I := by
  intro p hp
  by_contra hpI
  obtain ⟨y, i, hi, hyi⟩ := hI.exists_inv hpI
  have hu : IsUnit i := by
    have : i = 1 - y * p := by rw [← hyi]; abel
    rw [this]
    exact isUnit_one_sub_of_mem_singularIdeal hE ((QCNonIBN.singularIdeal R E).mul_mem_left y hp)
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu)

/-- **`End_R(E)` is left quasi-duo** for an injective `NoShift` module `E`. -/
theorem P_96_left_end (hE : Module.Injective R E) (hns : NoShift R E) :
    P_96.left (Module.End R E) := by
  intro I hI x hx r
  obtain ⟨hreg, hred⟩ := P_12_quot hE hns
  obtain ⟨y', hy'⟩ := hreg (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have key := mul_eq_mul_mul_of_regular hy' (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) r)
  simp only [← map_mul] at key
  have hd : x * r - x * r * y * x ∈ I :=
    singularIdeal_le_of_isMaximal hE hI (Ideal.Quotient.eq.mp key)
  have hx' : x * r * y * x ∈ I := I.mul_mem_left (x * r * y) hx
  simpa using I.add_mem hd hx'

end EndQD

section TheoremS

variable {R : Type u} [Ring R]

/-- If `_R R` is square free (no two disjoint nonzero isomorphic left ideals), then
`R` is left McCoy. -/
theorem P_156_left_of_sqFree (hsq : SqFree (⊤ : Submodule R R)) : P_156.left R := by
  classical
  intro f g hf hg hfg
  by_contra hcon
  push Not at hcon
  have hann : ∀ r : R, (∀ t, r * g.coeff t = 0) → r = 0 := by
    intro r hr
    by_contra hr0
    apply hcon r hr0
    ext t
    simp [Polynomial.coeff_C_mul, hr t]
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) (⊤ : Submodule R R)
  have hns : NoShift R E := noShift_of_hull hsq hι
  have hE := hι.injective_module
  set κ : R →ₗ[R] E := ι ∘ₗ (Submodule.topEquiv (R := R) (M := R)).symm.toLinearMap with hκdef
  have hκ : Function.Injective κ := hι.injective_map.comp (LinearEquiv.injective _)
  have hκess : IsEssential (LinearMap.range κ) := by
    have : LinearMap.range κ = LinearMap.range ι :=
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
    rw [this]; exact hι.essential_range
  have hext : ∀ b : R, ∃ φ : Module.End R E, ∀ y, φ (κ y) = κ (y * b) := fun b => by
    obtain ⟨φ, hφ⟩ := hE.out κ hκ (κ ∘ₗ LinearMap.toSpanSingleton R R b)
    exact ⟨φ, fun y => by simpa using hφ y⟩
  choose β hβ using hext
  set N := g.natDegree with hN
  set Φ : E →ₗ[R] (Fin (N + 1) → E) := LinearMap.pi fun t => β (g.coeff t) with hΦdef
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨z, ⟨⟨y, rfl⟩, hz⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hκess _ hne)
    apply hz0
    have hz' : Φ (κ y) = 0 := hz
    have : y = 0 := hann y fun t => by
      by_cases ht : t ≤ N
      · have h1 := congrFun hz' ⟨t, by omega⟩
        simp only [hΦdef, LinearMap.pi_apply, hβ, Pi.zero_apply] at h1
        exact hκ (by rw [h1, map_zero])
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    simp [this]
  obtain ⟨Ψ, hΨ⟩ := hE.out Φ hΦ LinearMap.id
  have hsum : ∑ t : Fin (N + 1), (Ψ ∘ₗ LinearMap.single R (fun _ => E) t) * β (g.coeff t) = 1 := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp only [mul_apply_eq_comp, LinearMap.coe_comp, Function.comp_apply, one_apply_eq_self]
    have hΦx : (∑ t : Fin (N + 1), LinearMap.single R (fun _ => E) t (β (g.coeff t) x)) = Φ x := by
      funext t
      simp [hΦdef, Finset.sum_apply, Pi.single_apply]
    rw [← map_sum, hΦx]
    exact hΨ x
  set F : Polynomial (Module.End R E) :=
    ∑ t ∈ Finset.range (N + 1), monomial t (β (g.coeff t)) with hFdef
  have hFcoeff : ∀ s, F.coeff s = if s < N + 1 then β (g.coeff s) else 0 := by
    intro s
    rw [hFdef, finsetSum_coeff]
    simp only [coeff_monomial]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp
  have hFκ : ∀ s y, F.coeff s (κ y) = κ (y * g.coeff s) := by
    intro s y
    rw [hFcoeff]
    split_ifs with hs
    · exact hβ _ y
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]
      rfl
  obtain ⟨𝔪, hmax, hmem⟩ := exists_isMaximal_coeff_mem_of_smul (P_96_left_end hE hns) F
    (fun i => κ (f.coeff i)) (n₀ := f.natDegree)
    (fun h => hf (leadingCoeff_eq_zero.mp (hκ (by rw [map_zero]; exact h))))
    (N := f.natDegree)
    (fun j hj => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero])
    (fun n => by
      simp only [Module.End.smul_def, hFκ]
      rw [← map_sum, ← coeff_mul, hfg, coeff_zero, map_zero])
  apply hmax.ne_top
  rw [Ideal.eq_top_iff_one, ← hsum]
  refine Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ ?_
  have := hmem t
  rw [hFcoeff] at this
  simpa [t.isLt] using this

end TheoremS

section LemmaQ

variable {R : Type u} [Ring R]

/-- A left quasi-continuous ring in which every square-zero element lies in the
Jacobson radical is square free as a left module over itself. -/
theorem sqFree_top_of_isQC (hQC : IsQC R R) (hJ : ∀ u : R, u * u = 0 → u ∈ Ring.jacobson R) :
    SqFree (⊤ : Submodule R R) := by
  rintro U V - - hUV ⟨θ⟩
  obtain ⟨X, hUX, hX⟩ := exists_maximal_disjoint_of_le hUV.symm
  have hXs : IsSummand X := isSummand_of_maximal hQC hX
  obtain ⟨T, hVT, hTX⟩ := exists_isCompl_of_disjoint hQC hXs hX.1.symm
  have hTs : IsSummand T := ⟨X, hTX⟩
  have hXT : RelInj X T := relInj_of_isSummand hQC hTs hTX.disjoint.symm
  have hTX' : RelInj T X := relInj_of_isSummand hQC hXs hTX.disjoint
  obtain ⟨θ1, hθ1⟩ := hXT U hUX ((Submodule.inclusion hVT) ∘ₗ θ.toLinearMap)
  obtain ⟨θ2, hθ2⟩ := hTX' V hVT ((Submodule.inclusion hUX) ∘ₗ θ.symm.toLinearMap)
  have h1 : (1 : R) ∈ X ⊔ T := by rw [hTX.symm.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, f', hf', hef⟩ := Submodule.mem_sup.mp h1
  have hxe : ∀ x ∈ X, x * e = x := by
    intro x hx
    have hxf : x * f' = x - x * e := by
      calc x * f' = (x * e + x * f') - x * e := by abel
        _ = x - x * e := by rw [← mul_add, hef, mul_one]
    have hX' : x * f' ∈ X := by rw [hxf]; exact X.sub_mem hx (X.smul_mem x he)
    have hT' : x * f' ∈ T := T.smul_mem x hf'
    have h0 : x * f' = 0 := (Submodule.mem_bot R).mp (hTX.disjoint.le_bot ⟨hT', hX'⟩)
    rw [hxf, sub_eq_zero] at h0
    exact h0.symm
  have hyf : ∀ y ∈ T, y * f' = y := by
    intro y hy
    have hye : y * e = y - y * f' := by
      calc y * e = (y * e + y * f') - y * f' := by abel
        _ = y - y * f' := by rw [← mul_add, hef, mul_one]
    have hT' : y * e ∈ T := by rw [hye]; exact T.sub_mem hy (T.smul_mem y hf')
    have hX' : y * e ∈ X := X.smul_mem y he
    have h0 : y * e = 0 := (Submodule.mem_bot R).mp (hTX.disjoint.le_bot ⟨hT', hX'⟩)
    rw [hye, sub_eq_zero] at h0
    exact h0.symm
  set u : R := (θ1 ⟨e, he⟩ : R) with hu
  set w : R := (θ2 ⟨f', hf'⟩ : R) with hw
  have hθ1x : ∀ x (hx : x ∈ X), (θ1 ⟨x, hx⟩ : R) = x * u := by
    intro x hx
    have : (⟨x, hx⟩ : X) = x • ⟨e, he⟩ := Subtype.ext (by simp [hxe x hx])
    rw [this, map_smul]; rfl
  have hθ2y : ∀ y (hy : y ∈ T), (θ2 ⟨y, hy⟩ : R) = y * w := by
    intro y hy
    have : (⟨y, hy⟩ : T) = y • ⟨f', hf'⟩ := Subtype.ext (by simp [hyf y hy])
    rw [this, map_smul]; rfl
  have heu : e * u = u := by rw [← hθ1x e he]
  have huf : u * f' = u := hyf u (θ1 ⟨e, he⟩).property
  have hfe : f' * e = 0 := by
    have hf'e : f' = 1 - e := by rw [← hef]; abel
    rw [hf'e, sub_mul, one_mul, hxe e he, sub_self]
  have huu : u * u = 0 := by
    calc u * u = (u * f') * (e * u) := by rw [huf, heu]
      _ = u * (f' * e) * u := by noncomm_ring
      _ = 0 := by rw [hfe]; simp
  have huw : u * w ∈ Ring.jacobson R := Ideal.mul_mem_right w _ (hJ u huu)
  have hunit : IsUnit (1 - u * w) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp huw (-1)
    simpa [sub_eq_add_neg] using this
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  rw [eq_bot_iff]
  intro x hx
  have hθx : x * u = (θ ⟨x, hx⟩ : R) := by
    rw [← hθ1x x (hUX hx)]
    exact congrArg Subtype.val (hθ1 ⟨x, hx⟩)
  have hback : (θ ⟨x, hx⟩ : R) * w = x := by
    rw [← hθ2y _ (hVT (θ ⟨x, hx⟩).property)]
    have := congrArg Subtype.val (hθ2 (θ ⟨x, hx⟩))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.coe_inclusion] at this
    exact this
  have hx0 : x * (1 - u * w) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hθx, hback, sub_self]
  have : x = 0 := by
    calc x = x * ((1 - u * w) * z) := by rw [hz, mul_one]
      _ = 0 := by rw [← mul_assoc, hx0, zero_mul]
  exact (Submodule.mem_bot R).mpr this

/-- Left quasi-duo puts square-zero elements in `J(R)` (Yu). -/
theorem mem_jacobson_of_P_96_left (h : P_96.left R) (u : R) (hu : u * u = 0) :
    u ∈ Ring.jacobson R :=
  YuQD.isNilpotent_mem_jacobson_of_P_96_left h ⟨2, by rw [pow_two]; exact hu⟩

/-- Right quasi-duo puts square-zero elements in `J(R)` (Yu, mirrored). -/
theorem mem_jacobson_of_P_96_right (h : P_96.right R) (u : R) (hu : u * u = 0) :
    u ∈ Ring.jacobson R := by
  rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
  exact YuQD.isNilpotent_mem_jacobson_of_P_96_left (R := Rᵐᵒᵖ) h
    ⟨2, by rw [pow_two, ← MulOpposite.op_mul, hu, MulOpposite.op_zero]⟩

/-- NI rings put nilpotent (in particular square-zero) elements in `J(R)`. -/
theorem mem_jacobson_of_P_33 (h : P_33 R) (u : R) (hu : u * u = 0) :
    u ∈ Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_
  exact (h.2.1 u y ⟨2, by rw [pow_two]; exact hu⟩).isUnit_one_add

/-- Left quasi-continuous and square-zero elements in `J(R)` ⟹ left McCoy (compose
`P_156_left_of_sqFree` with `sqFree_top_of_isQC`). -/
theorem P_156_left_of_P_109_left (h109 : P_109.left R)
    (hJ : ∀ u : R, u * u = 0 → u ∈ Ring.jacobson R) : P_156.left R :=
  P_156_left_of_sqFree (sqFree_top_of_isQC (isQC_of_P_109 h109) hJ)

end LemmaQ

end SquareFreeMcCoy

end DartLean
