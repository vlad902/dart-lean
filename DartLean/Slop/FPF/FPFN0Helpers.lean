module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Products.PiCentralIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # FPF rings whose nonzero ideals all meet a fixed left ideal

Shared engine for the two socle results below.  Everything is stated
in this repo's left-handed convention: "FPF" is `P_79.left` (every f.g. faithful *left* module
is a generator).

## Main results

* `FPFN0.exists_embedding` — over a left FPF ring, if `X` is a left ideal meeting every nonzero
  two-sided ideal, a complement `K` of `X` has `R / K` faithful, so `R ↪ (R / K)ⁿ`; and `X`
  embeds in `R / K` with essential image.
* `FPFN0.isEssential_socle_of_embedding` — if `R ↪ Mⁿ` and `M` has an essential semisimple
  submodule, the left socle of `R` is essential.
* `FPFN0.isEssential_socle` — left FPF ∧ subdirectly irreducible ∧ nonzero left socle ⟹
  essential left socle.
* `FPFN0.exists_isSimpleModule_span` — core step: if `R` is semilocal,
  left FPF and subdirectly irreducible with heart `H`, and `H · J(R) = 0` (e.g. `H` lies in the
  right socle), then some `0 ≠ q ∈ H` generates a *simple* left ideal.  This is the usual absorption
  argument specialised to the heart: with matrix units `ēₐ_b` of the
  block of `R / J` that `q` lives in, the left ideal `L = Σ_b R q ēₐ_b` has right annihilator
  inside the maximal ideal of that block, so `R / L` is not a generator; FPF and subdirect
  irreducibility then force `H ⊆ L`, whence `H ēₐₐ ⊆ L ēₐₐ = R q`.
* `FPFN0.hasFiniteUniformDimension_and_isEssential_socle` —
  semilocal ∧ left FPF ∧ subdirectly irreducible ∧ nonzero right socle ⟹ finite left uniform
  dimension and essential left socle.
-/

namespace FPFN0

open Module

section Generic

variable {R : Type u} [Ring R]

/-- In a finite power `Mⁿ`, a nonzero element can be pushed coordinatewise into an essential
submodule `N` by a single scalar. -/
theorem exists_smul_forall_mem {M : Type*} [AddCommGroup M] [Module R M] {N : Submodule R M}
    (hN : IsEssential N) {n : ℕ} (y : Fin n → M) (hy : y ≠ 0) :
    ∃ r : R, r • y ≠ 0 ∧ ∀ j, (r • y) j ∈ N := by
  classical
  have key : ∀ s : Finset (Fin n), ∃ r : R, r • y ≠ 0 ∧ ∀ j ∈ s, (r • y) j ∈ N := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simpa using hy, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j s hjs ih =>
        obtain ⟨r, hr0, hrs⟩ := ih
        by_cases hz : (r • y) j = 0
        · refine ⟨r, hr0, fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hk
          · rw [hz]; exact N.zero_mem
          · exact hrs k hk
        · obtain ⟨t, ht0, htN⟩ :=
            exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hN) trivial hz
          refine ⟨t * r, ?_, fun k hk => ?_⟩
          · intro h0
            apply ht0
            have := congrFun h0 j
            simpa [mul_smul] using this
          · rw [mul_smul]
            rcases Finset.mem_insert.mp hk with rfl | hk
            · simpa using htN
            · simpa using N.smul_mem t (hrs k hk)
  obtain ⟨r, hr0, hr⟩ := key Finset.univ
  exact ⟨r, hr0, fun j => hr j (Finset.mem_univ j)⟩

/-- The power `Nⁿ ⊆ Mⁿ` of an essential submodule (as the range of `compLeft`) is essential. -/
theorem isEssential_range_compLeft {M : Type*} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (hN : IsEssential N) (n : ℕ) :
    IsEssential (LinearMap.range (N.subtype.compLeft (Fin n))) := by
  refine isEssential_of_forall_exists_smul fun y hy => ?_
  obtain ⟨r, hr0, hr⟩ := exists_smul_forall_mem hN y hy
  exact ⟨r, hr0, ⟨fun j => ⟨(r • y) j, hr j⟩, funext fun j => rfl⟩⟩

/-- **Essential socle from an embedding.**  If `R ↪ Mⁿ` (as left modules) and `M` has an
essential semisimple submodule, then the left socle of `R` is essential: the preimage `T` of
`Nⁿ` is an essential left ideal and is semisimple, so `T ≤ soc(R)`. -/
theorem isEssential_socle_of_embedding {M : Type*} [AddCommGroup M] [Module R M]
    {N : Submodule R M} [IsSemisimpleModule R N] (hN : IsEssential N) {n : ℕ}
    (s : R →ₗ[R] Fin n → M) (hs : Function.Injective s) : IsEssential (Ring.socle R) := by
  set P := LinearMap.range (N.subtype.compLeft (Fin n)) with hP
  have hPss : IsSemisimpleModule R P := IsSemisimpleModule.range _
  set T : Ideal R := P.comap s with hT
  have hTess : IsEssential T := essential_comap s (isEssential_range_compLeft hN n)
  let g : T →ₗ[R] P := (s.domRestrict T).codRestrict P fun x => x.property
  have hg : Function.Injective g := by
    intro x y hxy
    have : s x = s y := congrArg Subtype.val hxy
    exact Subtype.ext (hs this)
  have : IsSemisimpleModule R T := IsSemisimpleModule.of_injective g hg
  exact hTess.mono (le_socle_of_isSemisimpleModule T)

/-- The **core** of a left ideal `K` (the largest two-sided ideal inside it), as the set of `a`
with `a R ⊆ K`. -/
def core (K : Submodule R R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {a | ∀ r : R, a * r ∈ K} (fun r => by simp)
    (fun hx hy r => by simpa [add_mul] using K.add_mem (hx r) (hy r))
    (fun hx r => by simpa [neg_mul] using K.neg_mem (hx r))
    (fun {x y} hy r => by simpa [mul_assoc, smul_eq_mul] using K.smul_mem x (hy r))
    (fun {x y} hx r => by simpa [mul_assoc] using hx (y * r))

theorem mem_core {K : Submodule R R} {a : R} : a ∈ core K ↔ ∀ r : R, a * r ∈ K := by
  simp [core]

/-- Over a subdirectly irreducible ring with heart `H` (contained in every nonzero two-sided
ideal), a left ideal `L` with `H ⊄ L` has faithful quotient `R / L`: a nonzero annihilator would
span a nonzero two-sided ideal inside `L`, hence contain `H`. -/
theorem faithfulSMul_quotient_of_heart {H : TwoSidedIdeal R}
    (hH : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → H ≤ J) {L : Submodule R R} (hHL : ¬ (∀ h ∈ H, h ∈ L)) :
    FaithfulSMul R (R ⧸ L) := by
  refine ⟨fun {r₁ r₂} h => ?_⟩
  by_contra hne
  have hcore : r₁ - r₂ ∈ core L := mem_core.mpr fun r => by
    have := h (Submodule.Quotient.mk r)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq] at this
    simpa [smul_eq_mul, sub_mul] using this
  have hne' : core L ≠ ⊥ := fun h0 => hne (sub_eq_zero.mp (by
    have := hcore; rw [h0] at this; simpa using this))
  refine hHL fun x hx => ?_
  simpa using mem_core.mp (hH _ hne' hx) 1

/-- A left FPF ring: a faithful cyclic module `R / L` yields `1 = Σₖ aₖ xₖ` with `L xₖ = 0`. -/
theorem exists_sum_eq_one (hfpf : P_79.{u}.left R) (L : Submodule R R)
    [FaithfulSMul R (R ⧸ L)] :
    ∃ (n : ℕ) (a x : Fin n → R), (∀ k, ∀ l ∈ L, l * x k = 0) ∧ ∑ k, a k * x k = 1 := by
  classical
  obtain ⟨n, f, hf⟩ := hfpf (R ⧸ L) inferInstance inferInstance
  obtain ⟨v, hv⟩ := hf 1
  let x : Fin n → R := fun k => f (Pi.single k (Submodule.Quotient.mk 1))
  let a : Fin n → R := fun k => (Submodule.Quotient.mk_surjective L (v k)).choose
  have ha : ∀ k, Submodule.Quotient.mk (a k) = v k := fun k =>
    (Submodule.Quotient.mk_surjective L (v k)).choose_spec
  refine ⟨n, a, x, fun k l hl => ?_, ?_⟩
  · have : l • (Submodule.Quotient.mk (p := L) 1) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero L).mpr hl
    change l * f _ = 0
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, this, Pi.single_zero, map_zero]
  · rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change a k * f _ = _
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      mul_one, ha]

/-- **Complement embedding.**  Over a left FPF ring, let `X` be a left ideal such that every
left ideal `K` with `a R ⊆ K` for some `a ≠ 0` meets `X` (i.e. every nonzero two-sided ideal
meets `X`).  Then a complement `K` of `X` has: `R ↪ (R / K)ⁿ` for some `n`, and `X ↪ R / K`
with essential image. -/
theorem exists_embedding (hfpf : P_79.{u}.left R) (X : Submodule R R)
    (hX : ∀ K : Submodule R R, Disjoint X K → ∀ a : R, (∀ r : R, a * r ∈ K) → a = 0) :
    ∃ (K : Submodule R R) (n : ℕ) (s : R →ₗ[R] Fin n → R ⧸ K), Function.Injective s ∧
      Function.Injective (K.mkQ ∘ₗ X.subtype) ∧
      IsEssential (LinearMap.range (K.mkQ ∘ₗ X.subtype)) := by
  obtain ⟨K, hK⟩ := exists_maximal_disjoint X
  have hfaith : FaithfulSMul R (R ⧸ K) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp (hX K hK.1 _ fun r => ?_)⟩
    have := h (Submodule.Quotient.mk r)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq] at this
    simpa [smul_eq_mul, sub_mul] using this
  obtain ⟨n, f, hf⟩ := hfpf (R ⧸ K) inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨K, n, LinearMap.toSpanSingleton R _ v, fun r r' h => ?_, ?_, ?_⟩
  · have := congrArg f h
    simpa [map_smul, hv] using this
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxK : (x : R) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx
    exact Subtype.ext (hK.1.le_bot ⟨x.property, hxK⟩)
  · intro Y hY hcon
    set Y' := Y.comap K.mkQ
    have hdisj : Disjoint X Y' := by
      rw [disjoint_iff_inf_le]
      rintro x ⟨hxX, hxY⟩
      have hmem : K.mkQ x ∈ LinearMap.range (K.mkQ ∘ₗ X.subtype) ⊓ Y :=
        ⟨⟨⟨x, hxX⟩, rfl⟩, hxY⟩
      rw [hcon, Submodule.mem_bot] at hmem
      have hxK : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hmem
      exact hK.1.le_bot ⟨hxX, hxK⟩
    have hKY : K ≤ Y' := fun k hk => by
      change K.mkQ k ∈ Y
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hk]
      exact Y.zero_mem
    have hY'K : Y' ≤ K := hK.2 hdisj hKY
    refine hY (eq_bot_iff.mpr fun y hy => ?_)
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K y
    exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero K).mpr (hY'K hy))

/-- The hypothesis of `exists_embedding` from a heart: if `H` is contained in every nonzero
two-sided ideal and `X` contains a nonzero element of `H`, every nonzero two-sided ideal meets
`X`. -/
theorem hX_of_heart {H : TwoSidedIdeal R} (hH : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → H ≤ J)
    {X : Submodule R R} {x : R} (hxH : x ∈ H) (hx0 : x ≠ 0) (hxX : x ∈ X) :
    ∀ K : Submodule R R, Disjoint X K → ∀ a : R, (∀ r : R, a * r ∈ K) → a = 0 := by
  intro K hXK a ha
  by_contra ha0
  have hne : core K ≠ ⊥ := fun h0 => ha0 (by
    have : a ∈ core K := mem_core.mpr ha
    rw [h0] at this; simpa using this)
  have hxK : x ∈ K := by simpa using mem_core.mp (hH _ hne hxH) 1
  exact hx0 (hXK.le_bot ⟨hxX, hxK⟩)

end Generic

section Heart

variable {R : Type u} [Ring R]

/-- A left FPF, subdirectly irreducible ring with nonzero left socle has essential left socle. -/
theorem isEssential_socle (hfpf : P_79.{u}.left R) (h178 : P_178 R) (h100 : P_100.left R) :
    P_101.left R := by
  obtain ⟨H, hH0, hH⟩ := h178
  have hW : (Ring.socle R).toTwoSided ≠ ⊥ := fun h => h100 (by
    ext x
    refine ⟨fun hx => ?_, fun hx => by simp [(Submodule.mem_bot R).mp hx]⟩
    have : x ∈ (Ring.socle R).toTwoSided := Ideal.mem_toTwoSided.mpr hx
    rw [h] at this
    simpa using this)
  obtain ⟨x, hxH, hx0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hH0
  have hxW : x ∈ Ring.socle R := Ideal.mem_toTwoSided.mp (hH _ hW hxH)
  obtain ⟨K, n, s, hs, hι, hess⟩ :=
    exists_embedding hfpf (Ring.socle R) (hX_of_heart hH hxH hx0 hxW)
  have : IsSemisimpleModule R (LinearMap.range ((K.mkQ ∘ₗ (Ring.socle R).subtype))) :=
    IsSemisimpleModule.range _
  exact isEssential_socle_of_embedding hess s hs

/-- A nonzero right socle is killed on the right by the Jacobson radical: in a subdirectly
irreducible ring with nonzero right socle, the heart satisfies `H · J(R) = 0`. -/
theorem heart_mul_jacobson {H : TwoSidedIdeal R} (hH : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → H ≤ J)
    (h100 : P_100.right R) : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0 := by
  let W : TwoSidedIdeal R := TwoSidedIdeal.mk' {s | MulOpposite.op s ∈ Ring.socle Rᵐᵒᵖ}
    (by simp only [Set.mem_ofPred_eq, MulOpposite.op_zero]; exact zero_mem _)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq, MulOpposite.op_add] at *; exact add_mem hx hy)
    (fun {x} hx => by
      simp only [Set.mem_ofPred_eq, MulOpposite.op_neg] at *; exact neg_mem hx)
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq, MulOpposite.op_mul] at *
      exact Ideal.mul_mem_right _ _ hy)
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq, MulOpposite.op_mul] at *
      exact Ideal.mul_mem_left _ _ hx)
  have hW : W ≠ ⊥ := by
    intro h0
    apply h100
    ext w
    refine ⟨fun hw => ?_, fun hw => by simp [(Submodule.mem_bot _).mp hw]⟩
    have : MulOpposite.unop w ∈ W := by simpa [W] using hw
    rw [h0] at this
    have h0' : MulOpposite.unop w = 0 := by simpa using this
    rw [← MulOpposite.op_unop w, h0', MulOpposite.op_zero]
    exact Submodule.zero_mem _
  intro h hh j hj
  have hhW : MulOpposite.op h ∈ Ring.socle Rᵐᵒᵖ := by
    have := hH W hW hh
    simpa [W] using this
  have := jacobson_mul_socle_eq_zero
    (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj) hhW
  rw [← MulOpposite.op_mul] at this
  exact MulOpposite.op_injective (by simpa using this)

end Heart

section Simple

variable {R : Type u} [Ring R]

/-- Elements of a left ideal killed on the right by `J` see only the residue class mod `J`. -/
theorem mul_eq_mul_of_mk_eq {h x y : R} (hJ : ∀ j ∈ Ring.jacobson R, h * j = 0)
    (hxy : Ideal.Quotient.mk (Ring.jacobson R) x = Ideal.Quotient.mk (Ring.jacobson R) y) :
    h * x = h * y := by
  have := hJ (x - y) (Ideal.Quotient.eq.mp hxy)
  rwa [mul_sub, sub_eq_zero] at this

/-- Over a semilocal, left FPF, subdirectly irreducible ring whose heart
`H` is killed on the right by `J(R)`, some nonzero `q ∈ H` generates a simple left ideal. -/
theorem exists_isSimpleModule_span (hsl : P_24 R) (hfpf : P_79.{u}.left R)
    {H : TwoSidedIdeal R} (hH0 : H ≠ ⊥) (hH : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → H ≤ J)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) :
    ∃ q ∈ H, q ≠ 0 ∧ IsSimpleModule R (Submodule.span R {q}) := by
  classical
  set J := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsArtinianRing (R ⧸ J) := hsl
  have hss : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨N, D, d, _, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ J)
  -- matrix units in `R / J` and their lifts to `R`
  let E : (i : Fin N) → Fin (d i) → Fin (d i) → R ⧸ J := fun i a b =>
    e.symm (Pi.single i (Matrix.single a b 1))
  let lift : R ⧸ J → R := fun b => (hπ b).choose
  have hlift : ∀ b, π (lift b) = b := fun b => (hπ b).choose_spec
  let u : (i : Fin N) → Fin (d i) → Fin (d i) → R := fun i a b => lift (E i a b)
  have hu : ∀ i a b, π (u i a b) = E i a b := fun i a b => hlift _
  have hEE : ∀ i a b c, E i a b * E i b c = E i a c := fun i a b c => by
    simp only [E, ← map_mul, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
  have hEE' : ∀ i a b c c', b ≠ c → E i a b * E i c c' = 0 := fun i a b c c' hbc => by
    simp only [E, ← map_mul, ← Pi.single_mul]
    rw [Matrix.single_mul_single_of_ne (h := hbc), Pi.single_zero, map_zero]
  -- H is closed under right multiplication
  have hHr : ∀ h ∈ H, ∀ r : R, h * r ∈ H := fun h hh r => H.mul_mem_right h r hh
  have hHl : ∀ h ∈ H, ∀ r : R, r * h ∈ H := fun h hh r => H.mul_mem_left r h hh
  -- Step 1: some `p = h * u i a a` is nonzero
  obtain ⟨h₀, hh₀, hh₀0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hH0
  have hsum1 : π (∑ i, ∑ a, u i a a) = π 1 := by
    simp only [map_sum, hu, map_one]
    apply e.injective
    simp only [E, map_sum, RingEquiv.apply_symm_apply, map_one]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [Finset.sum_apply, Pi.single_eq_same]
      exact Matrix.sum_single_one
    · intro k' _ hk'
      simp only [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hk'), Finset.sum_const_zero]
    · simp
  have hstep1 : ∃ i a, h₀ * u i a a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hh₀0
    have := mul_eq_mul_of_mk_eq (hHJ h₀ hh₀) hsum1
    rw [mul_one] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun a _ => hall i a
  obtain ⟨i, a, hp0⟩ := hstep1
  set ε := u i a a with hε
  -- every `q ∈ H` with `q ε = q` and `q ≠ 0` absorbs `H ε` (`lemmaO` below)
  have lemmaO : ∀ q ∈ H, q ≠ 0 → q * ε = q → ∀ h ∈ H, h * ε ∈ Submodule.span R {q} := by
    intro q hq hq0 hqε
    let L : Submodule R R := Submodule.span R (Set.range fun b : Fin (d i) => q * u i a b)
    have hHL : ∀ h ∈ H, h ∈ L := by
      by_contra hHL
      have := faithfulSMul_quotient_of_heart hH hHL
      obtain ⟨n, c, x, hx, hsum⟩ := exists_sum_eq_one hfpf L
      -- the central idempotent of block `i`
      let cb : R ⧸ J := e.symm (Pi.single i 1)
      have hcb_central : ∀ y : R ⧸ J, cb * y = y * cb := fun y => by
        apply e.injective
        simp only [cb, map_mul, RingEquiv.apply_symm_apply]
        funext k
        by_cases hk : k = i
        · subst hk; simp [Pi.mul_apply]
        · simp only [Pi.mul_apply, Pi.single_eq_of_ne hk, zero_mul, mul_zero]
      have hcb0 : cb ≠ 0 := by
        have : NeZero (d i) := hd i
        intro h0
        have : (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) (D i)) :
            Π k, Matrix (Fin (d k)) (Fin (d k)) (D k)) = 0 := by
          simpa [cb] using congrArg e h0
        have := congrFun this i
        simp at this
      -- `cb` kills every `π (x k)`
      have hkill : ∀ k, cb * π (x k) = 0 := by
        intro k
        apply e.injective
        rw [map_mul, map_zero]
        simp only [cb, RingEquiv.apply_symm_apply]
        funext k'
        by_cases hk' : k' = i
        · subst hk'
          simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply]
          ext b b'
          rw [Matrix.zero_apply]
          by_contra hne
          set δ := e (π (x k)) k' b b' with hδ
          -- `w = u a b * x k * u b' a` has `q w = 0` and `π w = E a a δ`
          let t : R := lift (e.symm (Pi.single k' (Matrix.single a a δ⁻¹)))
          have hw : π (u k' a b * x k * u k' b' a * t) = π ε := by
            apply e.injective
            simp only [map_mul, hu, hε, t, hlift, E, RingEquiv.apply_symm_apply]
            funext l
            by_cases hl : l = k'
            · subst hl
              simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.single_mul_mul_single,
                Matrix.single_mul_single_same, one_mul, mul_one]
              simp only [← hδ, mul_inv_cancel₀ hne]
            · simp only [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul]
          have hq0' : q * (u k' a b * x k * u k' b' a * t) = 0 := by
            have : q * u k' a b * x k = 0 :=
              hx k _ (Submodule.subset_span ⟨b, rfl⟩)
            simp only [← mul_assoc, this, zero_mul]
          apply hq0
          rw [← hqε, ← mul_eq_mul_of_mk_eq (hHJ q hq) hw, hq0']
        · simp only [Pi.mul_apply, Pi.single_eq_of_ne hk', zero_mul, Pi.zero_apply]
      apply hcb0
      have h1 : π (∑ k, c k * x k) = 1 := by rw [hsum, map_one]
      rw [← mul_one cb, ← h1, map_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, ← mul_assoc, hcb_central (π (c k)), mul_assoc, hkill, mul_zero]
    -- `L ε ⊆ R q`
    have hLε : L ≤ (Submodule.span R {q}).comap (LinearMap.mulRight R ε) := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
      change q * u i a b * ε ∈ Submodule.span R {q}
      by_cases hb : b = a
      · subst hb
        have : π (u i b b * ε) = π ε := by simp only [map_mul, hu, hε, hEE]
        rw [mul_assoc, mul_eq_mul_of_mk_eq (hHJ q hq) this, hqε]
        exact Submodule.mem_span_singleton_self q
      · have : π (u i a b * ε) = π 0 := by
          simp only [map_mul, hu, hε, map_zero]
          exact hEE' i a b a a hb
        rw [mul_assoc, mul_eq_mul_of_mk_eq (hHJ q hq) this, mul_zero]
        exact Submodule.zero_mem _
    intro h hh
    exact hLε (hHL h hh)
  -- Step 3: `p = h₀ ε` generates a simple left ideal
  set p := h₀ * ε with hp
  have hpH : p ∈ H := hHr _ hh₀ _
  have hεε : π (ε * ε) = π ε := by simp only [map_mul, hu, hε, hEE]
  have hpε : p * ε = p := by
    rw [hp, mul_assoc, mul_eq_mul_of_mk_eq (hHJ h₀ hh₀) hεε]
  refine ⟨p, hpH, hp0, (isSimpleModule_iff_isAtom).mpr ⟨?_, fun Y hY => ?_⟩⟩
  · simpa [Submodule.span_singleton_eq_bot] using hp0
  · by_contra hY0
    obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY0
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hY.le hyY)
    have hyH : r • p ∈ H := hHl _ hpH r
    have hyε : r • p * ε = r • p := by rw [smul_eq_mul, mul_assoc, hpε]
    have := lemmaO _ hyH hy0 hyε p hpH
    rw [hpε] at this
    have hle : Submodule.span R {p} ≤ Y :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hyY this)
    exact hY.not_ge hle

/-- Semilocal ∧ left FPF ∧ subdirectly irreducible ∧ nonzero *right*
socle ⟹ finite left uniform dimension ∧ essential left socle. -/
theorem hasFiniteUniformDimension_and_isEssential_socle (hsl : P_24 R) (hfpf : P_79.{u}.left R)
    (h178 : P_178 R) (h100 : P_100.right R) : P_85.left R ∧ P_101.left R := by
  obtain ⟨H, hH0, hH⟩ := h178
  obtain ⟨q, hqH, hq0, hsimple⟩ :=
    exists_isSimpleModule_span hsl hfpf hH0 hH (heart_mul_jacobson hH h100)
  obtain ⟨K, n, s, hs, hι, hess⟩ := exists_embedding hfpf (Submodule.span R {q})
    (hX_of_heart hH hqH hq0 (Submodule.mem_span_singleton_self q))
  refine ⟨?_, ?_⟩
  · have hX : HasFiniteUniformDimension R (Submodule.span R {q}) :=
      hasFiniteUniformDimension_of_isNoetherian
    have hQ := FPFDeltaStar.hasFiniteUniformDimension_of_isEssential hX hι hess
    exact PIRules.hasFiniteUniformDimension_of_injective s hs (hasFiniteUniformDimension_pi_fin hQ n)
  · have : IsSemisimpleModule R
        (LinearMap.range ((K.mkQ ∘ₗ (Submodule.span R {q}).subtype))) :=
      IsSemisimpleModule.range _
    exact isEssential_socle_of_embedding hess s hs

end Simple

end FPFN0

end DartLean
