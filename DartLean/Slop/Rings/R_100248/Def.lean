module

public import DartLean.Slop.Completion.PuiseuxAlgebra
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Framework.LocalFamilyProducts
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-! # A local ring with `𝔪 = 𝔪²` whose adic completion has a non-reduced completion

* `C = A_{𝔪₀}` is the Puiseux algebra `A = ℚ[x_k^{ℚ≥0} : k ∈ ℕ]` localized at its origin; its
  maximal ideal is idempotent.
* `R = C ⋉ 𝔪_C` (`TrivSqZeroExt`, the idealization of the maximal ideal).  Its maximal ideal
  `𝔪_C ⊕ 𝔪_C` is still idempotent, so `R̂ = R ⧸ 𝔪_R` is a field.
* `I_R = I ⊕ I` with `I = (x₀, x₁, …)`, and `S = lim R ⧸ I_Rⁿ`.  The Cauchy sequence
  `(0, ∑_{k<n} xₖ^{k+1})` defines `μ ∈ S` with `μ² = 0`, and `μ ∉ 𝔪_S²` by the de Smit–Lenstra
  derivative + Krull height argument (Stacks 05JA, `DerivativeKrull.not_mul_sum_pow_mem`) applied
  after clearing Puiseux denominators (`PuiseuxAlgebra.not_mul_Y_mem`).
* Hence the image of `μ` in the `𝔪_S`-adic completion `Ŝ` is a nonzero square-zero element: `Ŝ` is
  not reduced, so `S` is neither analytically unramified (`P_120`) nor analytically normal
  (`P_119`), while `R` is both. -/

namespace DartLean

namespace R_100248

open PuiseuxAlgebra IsLocalRing

/-! ### The local ring `C = A_{𝔪₀}` -/

/-- The Puiseux algebra localized at the origin. -/
def C : Type := Localization.AtPrime 𝔪₀

noncomputable instance : CommRing C := inferInstanceAs (CommRing (Localization.AtPrime 𝔪₀))

noncomputable instance : Algebra A C := inferInstanceAs (Algebra A (Localization.AtPrime 𝔪₀))

instance : IsLocalization.AtPrime C 𝔪₀ :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime 𝔪₀) 𝔪₀)

instance : IsLocalRing C := IsLocalization.AtPrime.isLocalRing C 𝔪₀

theorem maximalIdeal_C : maximalIdeal C = 𝔪₀.map (algebraMap A C) :=
  (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪₀ C).symm

theorem maximalIdeal_C_le_sq : maximalIdeal C ≤ maximalIdeal C ^ 2 := by
  rw [maximalIdeal_C, ← Ideal.map_pow]; exact Ideal.map_mono 𝔪₀_le_sq

/-- The ideal `(x₀, x₁, …)` of `C`. -/
noncomputable def I : Ideal C := I₀.map (algebraMap A C)

theorem algebraMap_mem_maximalIdeal {a : A} (ha : a ∈ 𝔪₀) : algebraMap A C a ∈ maximalIdeal C := by
  rw [maximalIdeal_C]; exact Ideal.mem_map_of_mem _ ha

theorem I_le : I ≤ maximalIdeal C := by
  rw [I, maximalIdeal_C]; exact Ideal.map_mono I₀_le_𝔪₀

theorem exists_mul_mem_of_mem_map {𝔟 : Ideal A} {z : A}
    (h : algebraMap A C z ∈ 𝔟.map (algebraMap A C)) : ∃ w ∉ 𝔪₀, w * z ∈ 𝔟 := by
  obtain ⟨⟨b, t⟩, hbt⟩ := (IsLocalization.mem_map_algebraMap_iff 𝔪₀.primeCompl C).mp h
  rw [← map_mul] at hbt
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists 𝔪₀.primeCompl C).mp hbt
  refine ⟨c * t, fun hmem => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
    · exact c.property h1
    · exact t.property h1
  · have : (c : A) * t * z = c * (z * t) := by ring
    rw [this, hc]
    exact 𝔟.mul_mem_left _ b.property

/-- **The obstruction in `C`**: `y_m = ∑_{k<m} xₖ^{k+1} ∉ (G)² + I^m` for finite `G ⊆ 𝔪_C` and
`m ≥ (|G| + 1)² + 2`. -/
theorem not_Y_mem (G : Finset C) (hG : ∀ g ∈ G, g ∈ maximalIdeal C) (m : ℕ)
    (hm : (G.card + 1) * (G.card + 1) + 2 ≤ m)
    (hmem : algebraMap A C (Y m) ∈ Ideal.span (G : Set C) ^ 2 ⊔ I ^ m) : False := by
  classical
  choose p hp using IsLocalization.mk'_surjective (S := C) 𝔪₀.primeCompl
  let a : C → A := fun g => (p g).1
  let s : C → 𝔪₀.primeCompl := fun g => (p g).2
  have hs : ∀ g, IsLocalization.mk' C (a g) (s g) = g := fun g => hp g
  set G₀ : Finset A := G.image a with hG₀
  have hspan : Ideal.span (G : Set C) = (Ideal.span (G₀ : Set A)).map (algebraMap A C) := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro g hg
      rw [← hs g, IsLocalization.mk'_eq_mul_mk'_one]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a g, ?_, rfl⟩)
      simp only [hG₀, Finset.coe_image]
      exact Set.mem_image_of_mem _ hg
    · rw [Ideal.span_le]
      rintro _ ⟨_, hb, rfl⟩
      simp only [hG₀, Finset.coe_image] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      rw [← IsLocalization.mk'_spec C (a g) (s g), hs g]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span hg)
  rw [hspan, I, ← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_sup] at hmem
  obtain ⟨w, hw, hwmem⟩ := exists_mul_mem_of_mem_map hmem
  refine not_mul_Y_mem G₀ ?_ w hw m ?_ hwmem
  · intro b hb
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
    have := hG g hg
    rw [← hs g] at this
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff C 𝔪₀ (a g) (s g)).mp this
  · have : G₀.card ≤ G.card := Finset.card_image_le
    nlinarith

/-! ### The idealization `R = C ⋉ 𝔪_C` -/

/-- The maximal ideal of `C`, as a `C`-module. -/
abbrev M : Type := ↥(maximalIdeal C)

/-- The idealization `C ⋉ 𝔪_C`. -/
abbrev R : Type := TrivSqZeroExt C M

open TrivSqZeroExt

/-- Cached ring structure on `R` (avoids re-deriving `TrivSqZeroExt.commRing`'s side conditions
at every use). -/
private noncomputable instance instCommRingRCached : CommRing R := inferInstance

theorem coe_snd_mul (r r' : R) :
    ((r * r').snd : C) = r.fst * (r'.snd : C) + r'.fst * (r.snd : C) := by
  rw [snd_mul, Submodule.coe_add, op_smul_eq_smul, Submodule.coe_smul, Submodule.coe_smul,
    smul_eq_mul, smul_eq_mul]

instance : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg fst h)⟩⟩

instance : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun r => ?_
  rcases isUnit_or_isUnit_one_sub_self r.fst with h | h
  · exact Or.inl (isUnit_iff_isUnit_fst.mpr h)
  · exact Or.inr (isUnit_iff_isUnit_fst.mpr (by simpa using h))

theorem mem_maximalIdeal_R {r : R} : r ∈ maximalIdeal R ↔ r.fst ∈ maximalIdeal C := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_iff_isUnit_fst]

/-- **The maximal ideal of `R` is idempotent.** -/
theorem maximalIdeal_R_mul_self : maximalIdeal R * maximalIdeal R = maximalIdeal R := by
  refine le_antisymm Ideal.mul_le_right fun r hr => ?_
  rw [← inl_fst_add_inr_snd_eq r]
  refine Ideal.add_mem _ ?_ ?_
  · have h1 : r.fst ∈ maximalIdeal C ^ 2 := maximalIdeal_C_le_sq (mem_maximalIdeal_R.mp hr)
    have hle : (maximalIdeal C).map (inlHom C M) ≤ maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      exact mem_maximalIdeal_R.mpr (by simpa [inlHom] using hc)
    have := Ideal.mem_map_of_mem (inlHom C M) h1
    rw [Ideal.map_pow, pow_two] at this
    exact Ideal.mul_mono hle hle this
  · obtain ⟨c, hc⟩ := r.snd
    have hc2 : c ∈ maximalIdeal C * maximalIdeal C := by
      rw [← pow_two]; exact maximalIdeal_C_le_sq hc
    have key : ∀ (c : C) (hc2 : c ∈ maximalIdeal C * maximalIdeal C),
        (inr ⟨c, Ideal.mul_le_left hc2⟩ : R) ∈ maximalIdeal R * maximalIdeal R := by
      intro c hc2
      induction hc2 using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        have : (inr ⟨a * b, Ideal.mul_le_left (Ideal.mul_mem_mul ha hb)⟩ : R) =
            inl a * inr ⟨b, hb⟩ := by
          rw [inl_mul_inr]; congr 1
        rw [this]
        exact Ideal.mul_mem_mul (mem_maximalIdeal_R.mpr ha) (mem_maximalIdeal_R.mpr (by simp))
      | add x hx y hy ihx ihy =>
        have : (inr ⟨x + y, Ideal.mul_le_left (Ideal.add_mem _ hx hy)⟩ : R) =
            inr ⟨x, Ideal.mul_le_left hx⟩ + inr ⟨y, Ideal.mul_le_left hy⟩ := by
          rw [← inr_add]; rfl
        rw [this]; exact Ideal.add_mem _ ihx ihy
    exact key c hc2

/-- **`R` is analytically normal**: its completion is its residue field. -/
theorem P_119_R : P_119.left R :=
  ⟨inferInstance, inferInstance, DartLean.IsNormalRing.of_ringEquiv'
    (adicCompletionEquivQuotientOfIdempotent _
      maximalIdeal_R_mul_self).symm isNormalRing_quotient_maximalIdeal⟩

theorem P_120_R : P_120.left R := P_120_of_P_119 P_119_R

/-! ### The ideal `I_R = I ⊕ I` and the element `μ` -/

/-- `I_R = {(a, b) : a ∈ I, b ∈ I}`. -/
noncomputable def IR : Ideal R where
  carrier := {r | r.fst ∈ I ∧ (r.snd : C) ∈ I}
  add_mem' {a b} ha hb := ⟨by simpa using I.add_mem ha.1 hb.1, by simpa using I.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c r hr := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, fst_mul]; exact I.mul_mem_left _ hr.1
    · rw [smul_eq_mul, coe_snd_mul]
      exact I.add_mem (I.mul_mem_left _ hr.2) (I.mul_mem_right _ hr.1)

theorem mem_IR {r : R} : r ∈ IR ↔ r.fst ∈ I ∧ (r.snd : C) ∈ I := Iff.rfl

theorem mem_IR_pow : ∀ (m : ℕ) {r : R}, r ∈ IR ^ m → r.fst ∈ I ^ m ∧ (r.snd : C) ∈ I ^ m
  | 0, _, _ => by simp
  | m + 1, r, hr => by
    rw [Submodule.pow_succ] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨ha1, ha2⟩ := mem_IR_pow m ha
      obtain ⟨hb1, hb2⟩ := mem_IR.mp hb
      rw [Submodule.pow_succ]
      refine ⟨by rw [fst_mul]; exact Ideal.mul_mem_mul ha1 hb1, ?_⟩
      rw [coe_snd_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul ha1 hb2) ?_
      rw [mul_comm (fst b)]; exact Ideal.mul_mem_mul ha2 hb1
    · exact ⟨by simpa using Ideal.add_mem _ ha.1 hb.1, by simpa using Ideal.add_mem _ ha.2 hb.2⟩

theorem IR_le_maximalIdeal : IR ≤ maximalIdeal R := fun _ hr =>
  mem_maximalIdeal_R.mpr (I_le hr.1)

theorem IR_ne_top : IR ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top
  (eq_top_iff.mpr (h ▸ IR_le_maximalIdeal))

/-- `xₖ` in `C`. -/
noncomputable def xC (k : ℕ) : C := algebraMap A C (x k)

theorem xC_mem_I (k : ℕ) : xC k ∈ I := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, rfl⟩)

theorem xC_mem (k : ℕ) : xC k ∈ maximalIdeal C := I_le (xC_mem_I k)

theorem x_pow (k : ℕ) :
    x k ^ (k + 1) = AddMonoidAlgebra.single (Finsupp.single k ((k + 1 : ℕ) : ℚ≥0)) 1 := by
  rw [x, AddMonoidAlgebra.single_pow, one_pow, Finsupp.smul_single, nsmul_eq_mul, mul_one]

/-- The summand `(0, xₖ^{k+1})` of `μ`. -/
noncomputable def z (k : ℕ) : R :=
  inr ⟨xC k ^ (k + 1), Ideal.pow_mem_of_mem _ (xC_mem k) _ (Nat.succ_pos k)⟩

theorem z_mem (k : ℕ) : z k ∈ IR ^ (k + 1) := by
  have : z k = inl (xC k) ^ k * inr ⟨xC k, xC_mem k⟩ := by
    rw [inl_pow, inl_mul_inr, z]; congr 1
  rw [this, Submodule.pow_succ]
  refine Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_IR.mpr ⟨by simpa using xC_mem_I k, by simp⟩) k) ?_
  exact mem_IR.mpr ⟨by simp, by simpa using xC_mem_I k⟩

/-- The partial sums `(0, ∑_{k<n} xₖ^{k+1})`. -/
noncomputable def ytil (n : ℕ) : R := ∑ k ∈ Finset.range n, z k

theorem ytil_mul_self (n : ℕ) : ytil n * ytil n = 0 := by
  rw [ytil, Finset.sum_mul_sum]
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [z, inr_mul_inr]

theorem coe_snd_ytil (n : ℕ) : ((ytil n).snd : C) = algebraMap A C (Y n) := by
  rw [ytil, snd_sum, Submodule.coe_sum, Y, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [z, snd_inr]
  change (algebraMap A C (x k)) ^ (k + 1) = _
  rw [← map_pow, x_pow]

theorem ytil_cauchy (n : ℕ) : ytil n ≡ ytil (n + 1) [SMOD (IR ^ n • ⊤ : Submodule R R)] := by
  rw [SModEq.sub_mem, ytil, ytil, Finset.sum_range_succ, sub_add_cancel_left, smul_eq_mul,
    Ideal.mul_top]
  exact (IR ^ n).neg_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (z_mem n))

/-- The completion `S = lim R ⧸ I_Rⁿ`. -/
abbrev S : Type := AdicCompletion IR R

/-- **The square-zero element** `μ = (0, ∑ₖ xₖ^{k+1}) ∈ S`. -/
noncomputable def μ : S := AdicCompletion.mk IR R (AdicCompletion.AdicCauchySequence.mk IR R ytil ytil_cauchy)

theorem evalₐ_μ (n : ℕ) : AdicCompletion.evalₐ IR n μ = Ideal.Quotient.mk _ (ytil n) := by
  rw [μ, AdicCompletion.evalₐ_mk]; rfl

theorem μ_mul_self : μ * μ = 0 := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_mul, evalₐ_μ, ← map_mul, ytil_mul_self, map_zero, map_zero]

/-! ### `μ ∉ 𝔪_S²` -/

/-- An element of `𝔞²` lies in `(F)²` for a finite `F ⊆ 𝔞`. -/
theorem exists_finset_of_mem_sq {B : Type*} [CommRing B] {𝔞 : Ideal B} {x : B}
    (hx : x ∈ 𝔞 ^ 2) : ∃ F : Finset B, (∀ f ∈ F, f ∈ 𝔞) ∧ x ∈ Ideal.span (F : Set B) ^ 2 := by
  classical
  open scoped Pointwise in
  have h𝔞 : 𝔞 ^ 2 = Ideal.span ((𝔞 : Set B) * (𝔞 : Set B)) := by
    rw [← Ideal.span_mul_span, Ideal.span_eq, pow_two]
  rw [h𝔞] at hx
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
  have : ∀ t ∈ T, ∃ a ∈ 𝔞, ∃ b ∈ 𝔞, a * b = t := fun t ht => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hT ht); exact ⟨a, ha, b, hb, rfl⟩
  choose! fa hfa fb hfb hab using this
  refine ⟨T.image fa ∪ T.image fb, fun f hf => ?_, ?_⟩
  · rcases Finset.mem_union.mp hf with h | h <;> obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exacts [hfa t ht, hfb t ht]
  · refine (Ideal.span_le.mpr fun t ht => ?_) hxT
    rw [SetLike.mem_coe, ← hab t ht, pow_two]
    exact Ideal.mul_mem_mul
      (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))))
      (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))))

/-- `S` is local: `R ⧸ I_R` is local, being a nontrivial quotient of the local ring `R`. -/
instance : IsLocalRing S := by
  have : Nontrivial (R ⧸ IR) := Ideal.Quotient.nontrivial_iff.mpr IR_ne_top
  have : IsLocalRing (R ⧸ IR) := .of_surjective' (Ideal.Quotient.mk IR) Ideal.Quotient.mk_surjective
  exact AdicCompletionEngines.isLocalRing IR

/-- **`μ ∉ 𝔪_S²`** (de Smit–Lenstra, Stacks 05JA). -/
@[stacks 05JA]
theorem μ_not_mem_sq : μ ∉ maximalIdeal S ^ 2 := by
  classical
  intro hμ
  obtain ⟨F, hF, hμF⟩ := exists_finset_of_mem_sq hμ
  set N := F.card
  set m := (2 * N + 1) * (2 * N + 1) + 2 with hm
  have hle : IR ^ m ≤ maximalIdeal R := (Ideal.pow_le_self (by omega)).trans IR_le_maximalIdeal
  let ψ : S →+* R ⧸ maximalIdeal R :=
    (Ideal.Quotient.factor hle).comp (AdicCompletion.evalₐ IR m).toRingHom
  have hψ : Function.Surjective ψ :=
    (Ideal.Quotient.factor_surjective hle).comp (AdicCompletion.surjective_evalₐ IR m)
  let _ := Ideal.Quotient.field (maximalIdeal R)
  have hker : RingHom.ker ψ = maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ψ hψ)
  choose L hL using fun f : S => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ IR m f)
  have hLmem : ∀ f ∈ F, L f ∈ maximalIdeal R := fun f hf => by
    have h0 : ψ f = 0 := by rw [← RingHom.mem_ker, hker]; exact hF f hf
    change Ideal.Quotient.factor hle (AdicCompletion.evalₐ IR m f) = 0 at h0
    rw [← hL f, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  set F'' := F.image L with hF''
  have hlift1 : ∀ a ∈ Ideal.span (F : Set S), ∃ a' ∈ Ideal.span (F'' : Set R),
      Ideal.Quotient.mk (IR ^ m) a' = AdicCompletion.evalₐ IR m a := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem f hf =>
      exact ⟨L f, Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem L hf)), hL f⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', ea⟩ := ha
      obtain ⟨b', hb', eb⟩ := hb
      exact ⟨a' + b', Ideal.add_mem _ ha' hb', by rw [map_add, map_add, ea, eb]⟩
    | smul c a _ ha =>
      obtain ⟨a', ha', ea⟩ := ha
      obtain ⟨c', ec⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ IR m c)
      exact ⟨c' * a', Ideal.mul_mem_left _ _ ha', by
        rw [smul_eq_mul, map_mul, map_mul, ea, ec]⟩
  have hlift2 : ∀ s ∈ Ideal.span (F : Set S) * Ideal.span (F : Set S),
      ∃ t ∈ Ideal.span (F'' : Set R) * Ideal.span (F'' : Set R),
        Ideal.Quotient.mk (IR ^ m) t = AdicCompletion.evalₐ IR m s := by
    intro s hs
    refine Submodule.mul_induction_on hs (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨a', ha', ea⟩ := hlift1 a ha
      obtain ⟨b', hb', eb⟩ := hlift1 b hb
      exact ⟨a' * b', Ideal.mul_mem_mul ha' hb', by rw [map_mul, map_mul, ea, eb]⟩
    · obtain ⟨a', ha', ea⟩ := ha
      obtain ⟨b', hb', eb⟩ := hb
      exact ⟨a' + b', Ideal.add_mem _ ha' hb', by rw [map_add, map_add, ea, eb]⟩
  rw [pow_two] at hμF
  obtain ⟨t, ht, hteq⟩ := hlift2 μ hμF
  rw [evalₐ_μ] at hteq
  have hdiff : ytil m - t ∈ IR ^ m := by rw [← Ideal.Quotient.eq]; exact hteq.symm
  set G : Finset C := F''.image (fun r => r.fst) ∪ F''.image (fun r => (r.snd : C)) with hG
  set J := Ideal.span (G : Set C) with hJ
  have hspan : ∀ r ∈ Ideal.span (F'' : Set R), r.fst ∈ J ∧ (r.snd : C) ∈ J := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      exact ⟨Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hr)))),
        Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun r : R => (r.snd : C)) (Finset.mem_coe.mp hr))))⟩
    | zero => simp
    | add a b _ _ ha hb =>
      exact ⟨by simpa using J.add_mem ha.1 hb.1, by simpa using J.add_mem ha.2 hb.2⟩
    | smul c r _ hr =>
      rw [smul_eq_mul]
      exact ⟨by rw [fst_mul]; exact J.mul_mem_left _ hr.1,
        by rw [coe_snd_mul]; exact J.add_mem (J.mul_mem_left _ hr.2) (J.mul_mem_right _ hr.1)⟩
  have hsq : ∀ r ∈ Ideal.span (F'' : Set R) * Ideal.span (F'' : Set R), (r.snd : C) ∈ J ^ 2 := by
    intro r hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [coe_snd_mul, pow_two]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (hspan a ha).1 (hspan b hb).2)
        (Ideal.mul_mem_mul (hspan b hb).1 (hspan a ha).2)
    · simpa using Ideal.add_mem _ ha hb
  have hmem : algebraMap A C (Y m) ∈ J ^ 2 ⊔ I ^ m := by
    rw [← coe_snd_ytil, show ytil m = t + (ytil m - t) by ring, snd_add, Submodule.coe_add]
    exact Submodule.add_mem_sup (hsq t ht) (mem_IR_pow m hdiff).2
  refine not_Y_mem G ?_ m ?_ hmem
  · intro g hg
    rcases Finset.mem_union.mp hg with h | h <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hr
      exact mem_maximalIdeal_R.mp (hLmem f hf)
    · exact (r.snd).property
  · have h2 : F''.card ≤ N := Finset.card_image_le
    have hG2 : G.card ≤ 2 * N := by
      calc G.card ≤ (F''.image fun r => r.fst).card + (F''.image fun r => (r.snd : C)).card :=
            Finset.card_union_le _ _
        _ ≤ F''.card + F''.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 * N := by omega
    nlinarith

/-! ### `S` is neither analytically unramified nor analytically normal -/

/-- **`S = lim R ⧸ I_Rⁿ` is not analytically unramified**: the image of `μ` in `Ŝ` is a nonzero
square-zero element. -/
theorem not_P_120_S : ¬ P_120.left S := by
  rintro ⟨_, hloc, hred⟩
  let ŷ := algebraMap S (AdicCompletion (maximalIdeal S) S) μ
  have h2 : ŷ * ŷ = 0 := by rw [← map_mul, μ_mul_self, map_zero]
  have hne : ŷ ≠ 0 := by
    intro h
    have := congrArg (AdicCompletion.evalₐ (maximalIdeal S) 2) h
    simp only [ŷ] at this
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    exact μ_not_mem_sq this
  exact hne (hred.eq_zero ŷ ⟨2, by rw [pow_two]; exact h2⟩)

/-- **`S` is not analytically normal** (a normal ring is reduced). -/
theorem not_P_119_S : ¬ P_119.left S := fun h => not_P_120_S (P_120_of_P_119 h)

end R_100248

end DartLean
