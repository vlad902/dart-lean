module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import DartLean.Slop.Modules.CoherentRules
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization

@[expose] public section

/-!
# Coherent rings of weak global dimension `≤ 3` (Glaz, *Commutative Coherent Rings*, §6.2)

Glaz Lemma 4.2.3 / Cor. 6.2.10 for weak global dimension `≤ 3`, via free resolutions of length
one and maximal minors (no Euler characteristics or divisor theory).

* `exists_minor_ne_zero` / `exists_minor_notMem_of_prime` : an injective `d × c` matrix over a
  domain has a nonzero `c × c` minor; modulo a prime `P`, given `A v ∈ Pᵈ ⟹ v ∈ Pᶜ`.
* `NZAt`, `exists_nzAt_annihilates`, `exists_minor_notMem` : **Glaz's property `(P)` near a
  prime** — if `x` is nonzero at `P` and `P` is nil on `x` up to units at `P` (e.g. `P` minimal over
  `ann x`), every injective matrix has a maximal minor outside `P` (Glaz Thm 3.3.16 / Lemma 3.3.14).
* `exists_mul_pow_mem_of_mem_minimalPrimes` : `y ∈ P ∈ I.minimalPrimes ⟹ u yᵏ ∈ I`, `u ∉ P`.
* `hbMat`, `hbMinor`, `hb_identity`, `hbMinor_ne_zero` : signed maximal minors of a
  `(c+1) × c` matrix and the Hilbert–Burch identity `Δₖ wᵢ = wₖ Δᵢ` for `w A = 0`.
* `HasFreeRes`, `eq_zero_of_hasFreeRes` (an annihilator with a length-one free resolution is `0`),
  `exists_gcd_of_hasFreeRes` (in a domain, `aR ∩ bR` with a length-one free resolution is
  principal).
* `projective_ker_of_weakGlobalDim_le_three` : third syzygies (f.p.) of cyclic modules are
  projective when weak gl.dim `≤ 3`; `exists_freeRes_ker`, `hasFreeRes_ann`, `hasFreeRes_inter`.
* `isGCDDomain_of_coherent_of_isLocalRing` : coherent local, weak gl.dim `≤ 3` ⟹ GCD domain;
  `localization_of_coherent` : coherent, weak gl.dim `≤ 3` ⟹ every `R_𝔭` is a GCD domain.
-/

universe u

namespace DartLean

namespace CoherentDimThree

open Matrix

section Minors

/-- **Over a field, an injective `d × c` matrix has a nonzero `c × c` minor.** -/
theorem exists_minor_ne_zero_of_field {K : Type*} [Field K] {d c : ℕ}
    (A : Matrix (Fin d) (Fin c) K) (hA : Function.Injective A.mulVec) :
    ∃ σ : Fin c → Fin d, Function.Injective σ ∧ (A.submatrix σ id).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
  have hrank : A.rank = c := by
    rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin c)),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply', LinearMap.finrank_range_of_inj
        (by rw [Matrix.coe_mulVecLin]; exact hA)]
    simp
  have htop : Submodule.span K (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, hrank]
    simp
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = c := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan, htop]
    simp
  let e : Fin c ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hrows : LinearIndependent K (fun i ↦ (A.submatrix (a ∘ e) id) i) :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero

/-- **Over a domain, an injective `d × c` matrix has a nonzero `c × c` minor.** -/
theorem exists_minor_ne_zero {D : Type*} [CommRing D] [IsDomain D] {d c : ℕ}
    (A : Matrix (Fin d) (Fin c) D) (hA : Function.Injective A.mulVec) :
    ∃ σ : Fin c → Fin d, Function.Injective σ ∧ (A.submatrix σ id).det ≠ 0 := by
  classical
  set K := FractionRing D
  set f := algebraMap D K
  have hAK : Function.Injective (A.map f).mulVec := by
    intro v w hvw
    rw [← sub_eq_zero]
    have h0 : (A.map f) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    set x := v - w
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors D) x
    choose y hy using hb
    have hbx : (A.map f) *ᵥ (fun i ↦ f (y i)) = 0 := by
      have : (fun i ↦ f (y i)) = (b : D) • x := funext fun i ↦ hy i
      rw [this, Matrix.mulVec_smul, h0, smul_zero]
    have hAy : A *ᵥ y = 0 := by
      funext i
      apply IsFractionRing.injective D K
      have := congrFun hbx i
      rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
      simpa [Function.comp_def] using this
    have hy0 : y = 0 := hA (by rw [hAy, Matrix.mulVec_zero])
    have hb0 : f (b : D) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
    funext i
    have := hy i
    rw [hy0, Pi.zero_apply, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  obtain ⟨σ, hσ, hdet⟩ := exists_minor_ne_zero_of_field _ hAK
  refine ⟨σ, hσ, fun h ↦ hdet ?_⟩
  have : (A.map f).submatrix σ id = f.mapMatrix (A.submatrix σ id) := rfl
  rw [this, ← RingHom.map_det, h, map_zero]

variable {R : Type u} [CommRing R]

/-- **Minors modulo a prime.** If `A v ∈ Pᵈ` forces `v ∈ Pᶜ`, some `c × c` minor of `A` lies
outside `P`. -/
theorem exists_minor_notMem_of_prime {P : Ideal R} [P.IsPrime] {d c : ℕ}
    (A : Matrix (Fin d) (Fin c) R) (h : ∀ v, (∀ i, (A *ᵥ v) i ∈ P) → ∀ j, v j ∈ P) :
    ∃ σ : Fin c → Fin d, Function.Injective σ ∧ (A.submatrix σ id).det ∉ P := by
  classical
  set q := Ideal.Quotient.mk P
  have hinj : Function.Injective (A.map q).mulVec := by
    intro v w hvw
    rw [← sub_eq_zero]
    have h0 : (A.map q) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    generalize v - w = x at h0 ⊢
    obtain ⟨y, rfl⟩ : ∃ y : Fin c → R, (fun i ↦ q (y i)) = x :=
      ⟨fun i ↦ (Ideal.Quotient.mk_surjective (x i)).choose,
        funext fun i ↦ (Ideal.Quotient.mk_surjective (x i)).choose_spec⟩
    have hP : ∀ i, (A *ᵥ y) i ∈ P := fun i ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_mulVec]
      simpa [Function.comp_def] using congrFun h0 i
    funext j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h y hP j)
  obtain ⟨σ, hσ, hdet⟩ := exists_minor_ne_zero _ hinj
  refine ⟨σ, hσ, fun hmem ↦ hdet ?_⟩
  have : (A.map q).submatrix σ id = q.mapMatrix (A.submatrix σ id) := rfl
  rw [this, ← RingHom.map_det, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]

end Minors

section NonzeroAt

variable {R : Type u} [CommRing R]

/-- `x` is **nonzero at `P`**: no element outside `P` kills `x` (i.e. `x/1 ≠ 0` in `R_P`). -/
def NZAt (P : Ideal R) (x : R) : Prop := ∀ s ∉ P, s * x ≠ 0

theorem NZAt.mul {P : Ideal R} [P.IsPrime] {x : R} (hx : NZAt P x) {u : R} (hu : u ∉ P) :
    NZAt P (u * x) := fun s hs h ↦
  hx (s * u) (fun h' ↦ (Ideal.IsPrime.mem_or_mem inferInstance h').elim hs hu)
    (by rw [mul_assoc]; exact h)

/-- One step of the `(P)`-argument: if `u yᵏ x = 0` with `u ∉ P` and `x` is nonzero at `P`, then
some multiple `r x`, still nonzero at `P`, is killed by `y`. -/
theorem exists_nzAt_mul_eq_zero {P : Ideal R} [P.IsPrime] {x y : R} (hx : NZAt P x) {u : R}
    (hu : u ∉ P) {k : ℕ} (hk : u * y ^ k * x = 0) :
    ∃ r, NZAt P (r * x) ∧ y * (r * x) = 0 := by
  classical
  have hux : NZAt P (u * x) := hx.mul hu
  have H : ∃ j, ¬ NZAt P (y ^ j * (u * x)) :=
    ⟨k, fun h ↦ h 1 (Ideal.IsPrime.ne_top inferInstance ∘ (Ideal.eq_top_iff_one P).mpr)
      (by rw [one_mul, ← mul_assoc, mul_comm (y ^ k), hk])⟩
  have hj0 : Nat.find H ≠ 0 := fun h0 ↦ Nat.find_spec H (by rw [h0, pow_zero, one_mul]; exact hux)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hgood : NZAt P (y ^ j * (u * x)) := by
    by_contra hc
    exact Nat.find_min H (by omega) hc
  have hbad := Nat.find_spec H
  rw [hj] at hbad
  simp only [NZAt, not_forall, not_not] at hbad
  obtain ⟨s, hs, hs0⟩ := hbad
  refine ⟨s * y ^ j * u, ?_, ?_⟩
  · have := hgood.mul hs
    convert this using 1; ring
  · simp only [Nat.succ_eq_add_one] at hs0
    linear_combination hs0

/-- **The `(P)`-property near a prime**: a finite family of elements each nilpotent on `x` (up to
units at `P`) has a common annihilator that is nonzero at `P`. -/
theorem exists_nzAt_annihilates {P : Ideal R} [P.IsPrime] {n : ℕ} :
    ∀ (x : R), NZAt P x → ∀ y : Fin n → R, (∀ i, ∃ u ∉ P, ∃ k : ℕ, u * y i ^ k * x = 0) →
      ∃ z, NZAt P z ∧ (∃ r, z = r * x) ∧ ∀ i, y i * z = 0 := by
  induction n with
  | zero => exact fun x hx _ _ ↦ ⟨x, hx, ⟨1, (one_mul x).symm⟩, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro x hx y hy
    obtain ⟨u, hu, k, hk⟩ := hy 0
    obtain ⟨r, hr, hr0⟩ := exists_nzAt_mul_eq_zero hx hu hk
    obtain ⟨z, hz, ⟨r', rfl⟩, hzy⟩ := ih (r * x) hr (fun i ↦ y i.succ) fun i ↦ by
      obtain ⟨u', hu', k', hk'⟩ := hy i.succ
      exact ⟨u', hu', k', by rw [← mul_assoc, mul_comm _ r, mul_assoc, hk', mul_zero]⟩
    refine ⟨r' * (r * x), hz, ⟨r' * r, by ring⟩, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ hzy i) i
    rw [mul_left_comm, hr0, mul_zero]

/-- Let `x` be nonzero at the prime `P`, with every element of `P` nilpotent on `x`
up to a unit at `P` (e.g. `P` minimal over `ann x`).  Then every injective `d × c` matrix has a
`c × c` minor outside `P`. -/
theorem exists_minor_notMem {P : Ideal R} [P.IsPrime] {x : R} (hx : NZAt P x)
    (hnil : ∀ y ∈ P, ∃ u ∉ P, ∃ k : ℕ, u * y ^ k * x = 0) {d c : ℕ}
    (A : Matrix (Fin d) (Fin c) R) (hA : Function.Injective A.mulVec) :
    ∃ σ : Fin c → Fin d, Function.Injective σ ∧ (A.submatrix σ id).det ∉ P := by
  refine exists_minor_notMem_of_prime A fun v hv j ↦ ?_
  obtain ⟨z, hz, -, hzy⟩ := exists_nzAt_annihilates x hx (A *ᵥ v) fun i ↦ hnil _ (hv i)
  have hzv : z • v = 0 := hA (by
    rw [Matrix.mulVec_smul, Matrix.mulVec_zero]
    funext i
    simp [mul_comm z, hzy i])
  by_contra hj
  exact hz _ hj (by simpa [mul_comm] using congrFun hzv j)

/-- Elements of a minimal prime over `I` are nilpotent modulo `I` up to a unit at the prime. -/
theorem exists_mul_pow_mem_of_mem_minimalPrimes {I P : Ideal R} (hP : P ∈ I.minimalPrimes)
    {y : R} (hy : y ∈ P) : ∃ u ∉ P, ∃ k : ℕ, u * y ^ k ∈ I := by
  have hp := hP.1.1
  have : P.map (algebraMap R (Localization.AtPrime P)) ≤
      (I.map (algebraMap R (Localization.AtPrime P))).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq', hq⟩
    obtain ⟨h₁, h₂⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime _ P) ⟨q, hq⟩).property
    rw [Ideal.map_le_iff_le_comap] at hq' ⊢
    exact hP.2 ⟨h₁, hq'⟩ h₂
  obtain ⟨n, hn⟩ := this (Ideal.mem_map_of_mem _ hy)
  rw [IsLocalization.mem_map_algebraMap_iff (M := P.primeCompl)] at hn
  obtain ⟨⟨a, b⟩, hn⟩ := hn
  rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at hn
  obtain ⟨t, ht⟩ := hn
  refine ⟨t * b, (P.primeCompl.mul_mem t.property b.property), n, ?_⟩
  simp only at ht
  have : (t : R) * b * y ^ n = t * a := by rw [← ht]; ring
  rw [this]
  exact I.mul_mem_left _ a.property

end NonzeroAt

section Square

variable {R : Type u} [CommRing R] {d c : ℕ}

/-- If the minor `M = A.submatrix σ id` kills `u`, then `det M • u = 0`. -/
theorem det_smul_eq_zero_of_submatrix (A : Matrix (Fin d) (Fin c) R) (σ : Fin c → Fin d)
    {u : Fin c → R} (hu : ∀ l, (A *ᵥ u) (σ l) = 0) : (A.submatrix σ id).det • u = 0 := by
  have h0 : (A.submatrix σ id) *ᵥ u = 0 := funext fun l ↦ by
    simpa [Matrix.mulVec, dotProduct] using hu l
  rw [← Matrix.one_mulVec u, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec,
    h0, Matrix.mulVec_zero]

/-- If `σ` is onto, `det M • z` is in the image of `A` for every `z`. -/
theorem mulVec_adjugate_of_surjective (A : Matrix (Fin d) (Fin c) R) {σ : Fin c → Fin d}
    (hσ : Function.Surjective σ) (z : Fin d → R) :
    A *ᵥ ((A.submatrix σ id).adjugate *ᵥ (z ∘ σ)) = (A.submatrix σ id).det • z := by
  funext r
  obtain ⟨l, rfl⟩ := hσ r
  have h := congrFun (show (A.submatrix σ id) *ᵥ ((A.submatrix σ id).adjugate *ᵥ (z ∘ σ)) =
      (A.submatrix σ id).det • (z ∘ σ) by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]) l
  simpa [Matrix.mulVec, dotProduct] using h

end Square

section HilbertBurch

variable {R : Type u} [CommRing R] {c : ℕ}

/-- The square matrix whose row `castSucc k` is column `k` of `A` and whose last row is `u`. -/
def hbMat (A : Matrix (Fin (c + 1)) (Fin c) R) (u : Fin (c + 1) → R) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) R :=
  Matrix.of fun i j ↦ Fin.lastCases (u j) (fun k ↦ A j k) i

/-- The signed maximal minors of `A`: `hbMinor A j = det (hbMat A eⱼ)`. -/
noncomputable def hbMinor (A : Matrix (Fin (c + 1)) (Fin c) R) (j : Fin (c + 1)) : R :=
  (hbMat A (Pi.single j 1)).det

omit [CommRing R] in
theorem hbMat_updateRow (A : Matrix (Fin (c + 1)) (Fin c) R) (u v : Fin (c + 1) → R) :
    (hbMat A u).updateRow (Fin.last c) v = hbMat A v := by
  ext i j
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp [hbMat]
  · rw [Matrix.updateRow_ne (Fin.castSucc_ne_last k)]
    simp [hbMat]

theorem hbMinor_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin (c + 1)) (Fin c) R)
    (j : Fin (c + 1)) : hbMinor (A.map f) j = f (hbMinor A j) := by
  classical
  rw [hbMinor, hbMinor, RingHom.map_det]
  congr 1
  ext i k
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · by_cases h : k = j
    · subst h; simp [hbMat]
    · simp [hbMat, Pi.single_apply, h]
  · simp [hbMat]

/-- **Hilbert–Burch identity.** If `w` is in the left kernel of the `(c+1) × c` matrix `A`, then
`Δₖ wᵢ = wₖ Δᵢ` for the signed maximal minors `Δ = hbMinor A`. -/
theorem hb_identity (A : Matrix (Fin (c + 1)) (Fin c) R) (w : Fin (c + 1) → R)
    (hw : ∀ k, ∑ i, A i k * w i = 0) (i k : Fin (c + 1)) :
    hbMinor A k * w i = w k * hbMinor A i := by
  classical
  set N := hbMat A (Pi.single k 1)
  have hNw : N *ᵥ w = Pi.single (Fin.last c) (w k) := by
    funext i'
    refine Fin.lastCases ?_ (fun m ↦ ?_) i'
    · simp [N, hbMat, Matrix.mulVec, dotProduct, Pi.single_apply]
    · rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last m)]
      simpa [N, hbMat, Matrix.mulVec, dotProduct] using hw m
  have h1 : N.adjugate *ᵥ (N *ᵥ w) = N.det • w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  rw [hNw] at h2
  have h3 : (N.adjugate *ᵥ Pi.single (Fin.last c) (w k)) i = N.adjugate i (Fin.last c) * w k := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h3, Matrix.adjugate_apply, hbMat_updateRow] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [hbMinor, ← h2, mul_comm]
  rfl

/-- Over a domain, if `A.submatrix σ id` has nonzero determinant and `j ∉ range σ`, then the
signed maximal minor `Δⱼ` is nonzero. -/
theorem hbMinor_ne_zero {D : Type*} [CommRing D] [IsDomain D]
    (A : Matrix (Fin (c + 1)) (Fin c) D) {σ : Fin c → Fin (c + 1)}
    (hdet : (A.submatrix σ id).det ≠ 0) {j : Fin (c + 1)} (hj : j ∉ Set.range σ) :
    hbMinor A j ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hcol : ∀ j', ∑ m : Fin c, A j' m * v m.castSucc +
      (Pi.single j (1 : D) : Fin (c + 1) → D) j' * v (Fin.last c) = 0 := by
    intro j'
    have := congrFun hv j'
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, hbMat, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last, Pi.zero_apply] at this
    rw [← this]
    simp [mul_comm]
  have hM : (A.submatrix σ id) *ᵥ (fun m ↦ v m.castSucc) = 0 := by
    funext l
    have hne : σ l ≠ j := fun h ↦ hj ⟨l, h⟩
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, hne] using hcol (σ l)
  have hz : (fun m : Fin c ↦ v m.castSucc) = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hM⟩)
  have hz' : ∀ m : Fin c, v m.castSucc = 0 := fun m ↦ congrFun hz m
  have hlast : v (Fin.last c) = 0 := by simpa [hz'] using hcol j
  exact hv0 (funext fun i ↦ Fin.lastCases hlast (fun m ↦ hz' m) i)

end HilbertBurch

section FreeRes

variable {R : Type u} [CommRing R]

/-- The ideal `{t | T t}` (described as the image of `z ↦ z ⬝ᵥ π`) has a free resolution
`0 → Rᶜ →ᴬ Rᵈ →ᵖ I → 0`. -/
def HasFreeRes (T : R → Prop) : Prop :=
  ∃ (c d : ℕ) (A : Matrix (Fin d) (Fin c) R) (π : Fin d → R), Function.Injective A.mulVec ∧
    (∀ z, z ⬝ᵥ π = 0 ↔ ∃ u, A *ᵥ u = z) ∧ ∀ t, T t ↔ ∃ z, z ⬝ᵥ π = t

/-- The annihilator ideal of `x`. -/
def annIdeal (x : R) : Ideal R := LinearMap.ker (LinearMap.mulLeft R x)

theorem mem_annIdeal {x y : R} : y ∈ annIdeal x ↔ x * y = 0 := by simp [annIdeal]

theorem nzAt_of_mem_minimalPrimes {x : R} {P : Ideal R} (hP : P ∈ (annIdeal x).minimalPrimes) :
    NZAt P x := fun s hs h ↦ hs (hP.1.2 (mem_annIdeal.mpr (by rw [mul_comm]; exact h)))

theorem nil_of_mem_minimalPrimes {x : R} {P : Ideal R} (hP : P ∈ (annIdeal x).minimalPrimes) :
    ∀ y ∈ P, ∃ u ∉ P, ∃ k : ℕ, u * y ^ k * x = 0 := fun y hy ↦ by
  obtain ⟨u, hu, k, hk⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hP hy
  exact ⟨u, hu, k, by rw [mul_comm]; exact mem_annIdeal.mp hk⟩

/-- **Glaz Lemma 4.2.3 / Cor. 3.4.7 for resolutions of length one**: if `ann x` has a free
resolution `0 → Rᶜ → Rᵈ → ann x → 0` and `x ≠ 0`, then `ann x = 0`.  Localize at a prime `q`
minimal over `ann x` to get `d = c` (a maximal minor outside `q` splits `A`, and `x eᵣ` would
lie in its image), then at a prime `p` minimal over `ann y`, `y ∈ ann x`: there `det A ∉ p`,
but `det A` kills the cokernel `ann x ∋ y`. -/
theorem eq_zero_of_hasFreeRes {x : R} (hx : x ≠ 0) (h : HasFreeRes (fun y ↦ x * y = 0)) {y : R}
    (hxy : x * y = 0) : y = 0 := by
  classical
  obtain ⟨c, d, A, π, hA, hex, hT⟩ := h
  by_contra hy
  have hπ : ∀ r, x * π r = 0 := fun r ↦ (hT (π r)).mpr ⟨Pi.single r 1, by simp⟩
  -- the first prime: `σ` must be onto
  have hI : annIdeal x ≠ ⊤ := fun h ↦ hx (by
    simpa using mem_annIdeal.mp ((Ideal.eq_top_iff_one _).mp h))
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes hI
  have := hq.1.1
  obtain ⟨σ, hσ, hdet⟩ := exists_minor_notMem (nzAt_of_mem_minimalPrimes hq)
    (nil_of_mem_minimalPrimes hq) A hA
  have hsurj : Function.Surjective σ := by
    intro r
    by_contra hr
    push Not at hr
    obtain ⟨u, hu⟩ := (hex (Pi.single r x)).mp (by simp [hπ r])
    have hdu := det_smul_eq_zero_of_submatrix A σ (u := u) fun l ↦ by
      rw [hu, Pi.single_eq_of_ne (hr l)]
    have : (A.submatrix σ id).det * x = 0 := by
      have := congrFun (congrArg (A *ᵥ ·) hdu) r
      simpa [Matrix.mulVec_smul, hu] using this
    exact hdet (hq.1.2 (mem_annIdeal.mpr (by rw [mul_comm]; exact this)))
  have hcard : Fintype.card (Fin c) = Fintype.card (Fin d) :=
    Fintype.card_of_bijective ⟨hσ, hsurj⟩
  -- the second prime
  have hJ : annIdeal y ≠ ⊤ := fun h ↦ hy (by
    simpa using mem_annIdeal.mp ((Ideal.eq_top_iff_one _).mp h))
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hJ
  have := hp.1.1
  obtain ⟨σ', hσ', hdet'⟩ := exists_minor_notMem (nzAt_of_mem_minimalPrimes hp)
    (nil_of_mem_minimalPrimes hp) A hA
  have hsurj' : Function.Surjective σ' :=
    ((Fintype.bijective_iff_injective_and_card σ').mpr ⟨hσ', hcard⟩).2
  obtain ⟨z, hz⟩ := (hT y).mp hxy
  have hfill := mulVec_adjugate_of_surjective A hsurj' z
  have h0 : ((A.submatrix σ' id).det • z) ⬝ᵥ π = 0 := (hex _).mpr ⟨_, hfill⟩
  rw [smul_dotProduct, hz, smul_eq_mul] at h0
  exact hdet' (hp.1.2 (mem_annIdeal.mpr (by rw [mul_comm]; exact h0)))

/-- A vector in the image of `A` that vanishes on the rows `range σ` of a minor with nonzero
determinant is zero (over a domain). -/
theorem eq_zero_of_mulVec_eq_of_vanish {D : Type*} [CommRing D] [IsDomain D] {d c : ℕ}
    (A : Matrix (Fin d) (Fin c) D) {σ : Fin c → Fin d} (hdet : (A.submatrix σ id).det ≠ 0)
    {u : Fin c → D} {z : Fin d → D} (hu : A *ᵥ u = z) (hz : ∀ l, z (σ l) = 0) : z = 0 := by
  have := det_smul_eq_zero_of_submatrix A σ (u := u) fun l ↦ by rw [hu, hz l]
  have hu0 : u = 0 := by
    funext l
    simpa [hdet] using congrFun this l
  rw [← hu, hu0, Matrix.mulVec_zero]

/-- **Glaz Cor. 6.2.10 for resolutions of length one**: in a domain, if `aR ∩ bR` has a free
resolution `0 → Rᶜ → Rᵈ → aR ∩ bR → 0`, then it is principal.  Over the fraction field, `d = c+1`;
by Hilbert–Burch `πᵢ Δₖ = πₖ Δᵢ` for the signed maximal minors `Δ`.  The minors have trivial
inverse (`g ∣ f Δᵢ ∀ i ⟹ g ∣ f`): otherwise at a prime `P` minimal over `(gR : f)` the ring
`R/gR` localized at `P` has property `(P)`, so `A mod g`, which is injective, has a maximal minor
outside `P`, whence some `Δⱼ ∉ P ⊇ (gR : f)`.  Then `t = πₖ/Δₖ` lies in `aR ∩ bR` and generates
it. -/
theorem exists_gcd_of_hasFreeRes [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : HasFreeRes (fun t ↦ a ∣ t ∧ b ∣ t)) : ∃ t : R, ∀ s, (a ∣ s ∧ b ∣ s) ↔ t ∣ s := by
  classical
  obtain ⟨c, d, A, π, hA, hex, hT⟩ := h
  have hπT : ∀ r, a ∣ π r ∧ b ∣ π r := fun r ↦ (hT (π r)).mpr ⟨Pi.single r 1, by simp⟩
  -- Step 1: `d = c + 1`.
  obtain ⟨σ, hσ, hdet⟩ := exists_minor_ne_zero A hA
  have hπne : ∀ r, r ∉ Set.range σ → π r ≠ 0 := by
    intro r hr h0
    obtain ⟨u, hu⟩ := (hex (Pi.single r 1)).mp (by simp [h0])
    have := eq_zero_of_mulVec_eq_of_vanish A hdet hu fun l ↦
      Pi.single_eq_of_ne (fun h ↦ hr ⟨l, h⟩) _
    simpa using congrFun this r
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range σ := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective σ := fun r ↦ hall r
    obtain ⟨z, hz⟩ := (hT (a * b)).mp ⟨dvd_mul_right a b, dvd_mul_left b a⟩
    have h0 : ((A.submatrix σ id).det • z) ⬝ᵥ π = 0 :=
      (hex _).mpr ⟨_, mulVec_adjugate_of_surjective A hsurj z⟩
    rw [smul_dotProduct, hz, smul_eq_mul] at h0
    exact mul_ne_zero hdet (mul_ne_zero ha hb) h0
  have huniq : ∀ r, r ∉ Set.range σ → r = j := by
    intro r hr
    by_contra hrj
    obtain ⟨u, hu⟩ := (hex (π j • Pi.single r 1 - π r • Pi.single j 1)).mp (by
      simp [sub_dotProduct, mul_comm])
    have := eq_zero_of_mulVec_eq_of_vanish A hdet hu fun l ↦ by
      have h1 : σ l ≠ r := fun h ↦ hr ⟨l, h⟩
      have h2 : σ l ≠ j := fun h ↦ hj ⟨l, h⟩
      simp [h1, h2]
    have := congrFun this r
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hrj,
      smul_eq_mul, mul_one, mul_zero, sub_zero, Pi.zero_apply] at this
    exact hπne j hj this
  have hd : d = c + 1 := by
    let e : Option (Fin c) → Fin d := fun o ↦ o.elim j σ
    have he : Function.Bijective e := by
      refine ⟨?_, fun r ↦ ?_⟩
      · rintro (_ | l₁) (_ | l₂) h
        · rfl
        · exact (hj ⟨l₂, h.symm⟩).elim
        · exact (hj ⟨l₁, h⟩).elim
        · exact congrArg some (hσ h)
      · by_cases hr : r ∈ Set.range σ
        · obtain ⟨l, rfl⟩ := hr; exact ⟨some l, rfl⟩
        · exact ⟨none, (huniq r hr).symm⟩
    simpa using (Fintype.card_of_bijective he).symm
  subst hd
  -- Step 2: Hilbert–Burch.
  set Δ := hbMinor A
  have hΔj : Δ j ≠ 0 := hbMinor_ne_zero A hdet hj
  have hπA : ∀ k, ∑ i, A i k * π i = 0 := fun k ↦ by
    have := (hex (A *ᵥ Pi.single k 1)).mpr ⟨_, rfl⟩
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hHB := hb_identity A π hπA
  -- Step 3: the minors have trivial inverse.
  have hC : ∀ f g : R, g ≠ 0 → (∀ i, g ∣ f * Δ i) → g ∣ f := by
    intro f g hg hfg
    by_contra hgf
    set L : Ideal R := LinearMap.ker ((Ideal.span {g}).mkQ ∘ₗ LinearMap.mulLeft R f) with hLdef
    have hmemL : ∀ s, s ∈ L ↔ g ∣ f * s := fun s ↦ by
      simp only [hLdef, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
    have hLtop : L ≠ ⊤ := fun h ↦ hgf (by
      simpa using (hmemL 1).mp ((Ideal.eq_top_iff_one _).mp h))
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hLtop
    have hPprime := hP.1.1
    set G : Ideal R := Ideal.span {g}
    have hGP : G ≤ P := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hP.1.2 ((hmemL g).mpr (dvd_mul_left g f))
    set q := Ideal.Quotient.mk G
    set P' : Ideal (R ⧸ G) := P.map q
    have hP' : P'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hGP)
    have hmemP' : ∀ s, q s ∈ P' ↔ s ∈ P := fun s ↦ Ideal.mem_quotient_iff_mem hGP
    have hq0 : ∀ s, q s = 0 ↔ g ∣ s := fun s ↦ by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hnz : NZAt P' (q f) := by
      intro s hs h0
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [← map_mul, hq0, mul_comm] at h0
      exact hs ((hmemP' s).mpr (hP.1.2 ((hmemL s).mpr h0)))
    have hnil : ∀ y ∈ P', ∃ u ∉ P', ∃ k : ℕ, u * y ^ k * q f = 0 := by
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨u, hu, k, hk⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hP ((hmemP' y).mp hy)
      refine ⟨q u, fun h ↦ hu ((hmemP' u).mp h), k, ?_⟩
      rw [← map_pow, ← map_mul, ← map_mul, hq0, mul_comm]
      exact (hmemL _).mp hk
    have hAq : Function.Injective (A.map q).mulVec := by
      intro v w hvw
      rw [← sub_eq_zero]
      have h0 : (A.map q) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
      generalize v - w = x at h0 ⊢
      obtain ⟨y, rfl⟩ : ∃ y : Fin c → R, (fun i ↦ q (y i)) = x :=
        ⟨fun i ↦ (Ideal.Quotient.mk_surjective (x i)).choose,
          funext fun i ↦ (Ideal.Quotient.mk_surjective (x i)).choose_spec⟩
      have hdiv : ∀ i, g ∣ (A *ᵥ y) i := fun i ↦ by
        rw [← hq0, RingHom.map_mulVec]
        simpa [Function.comp_def] using congrFun h0 i
      choose w hw using hdiv
      have hAy : (A *ᵥ y) ⬝ᵥ π = 0 := (hex _).mpr ⟨_, rfl⟩
      have hwπ : w ⬝ᵥ π = 0 := by
        have : (A *ᵥ y) = g • w := funext fun i ↦ hw i
        rw [this, smul_dotProduct, smul_eq_mul] at hAy
        exact (mul_eq_zero.mp hAy).resolve_left hg
      obtain ⟨u, hu⟩ := (hex w).mp hwπ
      have hyu : y = g • u := hA (by
        rw [Matrix.mulVec_smul, hu]
        exact funext fun i ↦ hw i)
      funext i
      rw [hyu]
      simp [(hq0 g).mpr dvd_rfl]
    obtain ⟨σ'', -, hdet''⟩ := exists_minor_notMem hnz hnil (A.map q) hAq
    have hdetP : (A.submatrix σ'' id).det ∉ P := fun h ↦ hdet'' (by
      have : (A.map q).submatrix σ'' id = q.mapMatrix (A.submatrix σ'' id) := rfl
      rw [this, ← RingHom.map_det]
      exact (hmemP' _).mpr h)
    obtain ⟨j'', hj''⟩ : ∃ j'', j'' ∉ Set.range σ'' := by
      by_contra hall
      push Not at hall
      have := Fintype.card_le_of_surjective σ'' fun r ↦ hall r
      simp at this
    set qP := Ideal.Quotient.mk P
    have hdetD : ((A.map qP).submatrix σ'' id).det ≠ 0 := by
      have : (A.map qP).submatrix σ'' id = qP.mapMatrix (A.submatrix σ'' id) := rfl
      rw [this, ← RingHom.map_det, Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact hdetP
    have hΔD := hbMinor_ne_zero (A.map qP) hdetD hj''
    rw [hbMinor_map, Ne, Ideal.Quotient.eq_zero_iff_mem] at hΔD
    exact hΔD (hP.1.2 ((hmemL _).mpr (hfg j'')))
  -- Step 4: `t = π j / Δ j`.
  have hdivA : a * Δ j ∣ π j := hC _ _ (mul_ne_zero ha hΔj) fun i ↦ by
    rw [← hHB i j, mul_comm (Δ j)]
    exact mul_dvd_mul_right (hπT i).1 _
  have hdivB : b * Δ j ∣ π j := hC _ _ (mul_ne_zero hb hΔj) fun i ↦ by
    rw [← hHB i j, mul_comm (Δ j)]
    exact mul_dvd_mul_right (hπT i).2 _
  obtain ⟨s₁, hs₁⟩ := hdivA
  obtain ⟨s₂, hs₂⟩ := hdivB
  have hts : a * s₁ = b * s₂ := by
    apply mul_left_cancel₀ hΔj
    linear_combination hs₂ - hs₁
  have hπt : ∀ i, π i = a * s₁ * Δ i := fun i ↦ by
    apply mul_left_cancel₀ hΔj
    rw [hHB i j, hs₁]
    ring
  refine ⟨a * s₁, fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (hT s).mp hs
    exact Finset.dvd_sum fun i _ ↦ by rw [hπt i]; exact ⟨z i * Δ i, by ring⟩
  · exact ⟨(dvd_mul_right a s₁).trans hs, (hts ▸ dvd_mul_right b s₂).trans hs⟩

end FreeRes

section Coherent

open CategoryTheory GlazDimTwo

variable {R : Type u} [CommRing R]

/-- **Weak gl.dim `≤ 3` ⟹ finitely presented third syzygies of cyclic modules are projective**:
for `φ : Rⁿ → R` and a surjection `ψ : Rᵐ ↠ ker φ` with finitely presented kernel, `ker ψ` is
projective.  Dualize `0 → I → R → R/I → 0`, `0 → ker φ → Rⁿ → I → 0` and
`0 → ker ψ → Rᵐ → ker φ → 0` into character modules and shift three times. -/
theorem projective_ker_of_weakGlobalDim_le_three (h : weakGlobalDim R ≤ 3) {n : ℕ}
    (φ : (Fin n → R) →ₗ[R] R) {m : ℕ} (ψ : (Fin m → R) →ₗ[R] LinearMap.ker φ)
    (hψ : Function.Surjective ψ) [Module.FinitePresentation R (LinearMap.ker ψ)] :
    Module.Projective R (LinearMap.ker ψ) := by
  set I := LinearMap.range φ
  have h4 : HasFlatDimensionLT 4 (ModuleCat.of R (R ⧸ I)) :=
    (weakGlobalDim_le_natCast_iff R 3).mp (by exact_mod_cast h) _
  have hd4 := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT 4 _ h4
  have hS1 := dualShortComplex_shortExact I.subtype I.mkQ
    (fun k ↦ (Submodule.Quotient.mk_eq_zero I).mpr k.property) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_mkQ I) (Submodule.mkQ_surjective I)
  have hRinj : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R R)) 3 := by
    have : Module.Injective Rᵐᵒᵖ (RightDual R R) :=
      (baer_rightDual_of_isFlat (isFlat_of_projective (R := R) R)).injective
    have := Module.injective_object_of_injective_module Rᵐᵒᵖ (RightDual R R)
    have := injective_iff_hasInjectiveDimensionLT_one.mp this
    exact hasInjectiveDimensionLT_of_ge _ 1 3 (by omega)
  have hI : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R I)) 3 :=
    hS1.hasInjectiveDimensionLT_X₃ 3 hRinj hd4
  have hex2 : Function.Exact (LinearMap.ker φ).subtype φ.rangeRestrict := fun y ↦ by
    simp [Subtype.ext_iff]
  have hS2 := dualShortComplex_shortExact (LinearMap.ker φ).subtype φ.rangeRestrict
    (fun x ↦ hex2.apply_apply_eq_zero x) (Submodule.injective_subtype _) hex2
    φ.surjective_rangeRestrict
  have hK1 : HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (LinearMap.ker φ))) 2 :=
    hS2.hasInjectiveDimensionLT_X₃ 2 (hasInjectiveDimensionLT_rightDual_pi n 1) hI
  have hS3 := dualShortComplex_shortExact (LinearMap.ker ψ).subtype ψ
    (fun x ↦ LinearMap.mem_ker.mp x.property) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map ψ) hψ
  have hK : HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (LinearMap.ker ψ))) 1 :=
    hS3.hasInjectiveDimensionLT_X₃ 1 (hasInjectiveDimensionLT_rightDual_pi m 0) hK1
  have hinj : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R (LinearMap.ker ψ))) :=
    injective_iff_hasInjectiveDimensionLT_one.mpr hK
  have : Module.Injective Rᵐᵒᵖ (RightDual R (LinearMap.ker ψ)) :=
    Module.injective_module_of_injective_object _ _
  obtain ⟨b, a, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R (LinearMap.ker ψ)
  exact projective_of_baer_rightDual f hf g (LinearMap.exact_iff.mp hfg).symm
    (Module.Baer.of_injective this)

/-- Over a coherent local ring of weak global dimension `≤ 3`, the kernel of any `φ : Rⁿ → R`
has a free resolution `0 → Rᶜ →ᴬ Rᵈ →ᵠ ker φ → 0`. -/
theorem exists_freeRes_ker [IsLocalRing R]
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (hw : weakGlobalDim R ≤ 3)
    {n : ℕ} (φ : (Fin n → R) →ₗ[R] R) :
    ∃ (c d : ℕ) (A : Matrix (Fin d) (Fin c) R) (ψ : (Fin d → R) →ₗ[R] (Fin n → R)),
      Function.Injective A.mulVec ∧ LinearMap.range ψ = LinearMap.ker φ ∧
        ∀ z, ψ z = 0 ↔ ∃ u, A *ᵥ u = z := by
  have := CoherentRules.finitePresentation_ker_of_coherent hcoh φ
  obtain ⟨d, ψ₀, hψ₀⟩ := Module.Finite.exists_fin' R (LinearMap.ker φ)
  have hfg : (LinearMap.ker ψ₀).FG := Module.FinitePresentation.fg_ker ψ₀ hψ₀
  have : Module.FinitePresentation R (LinearMap.ker ψ₀) := fgFinitePresented_pi hcoh d _ hfg
  have := projective_ker_of_weakGlobalDim_le_three hw φ ψ₀ hψ₀
  have : Module.Finite R (LinearMap.ker ψ₀) := Module.Finite.iff_fg.mpr hfg
  have : Module.Free R (LinearMap.ker ψ₀) := Module.free_of_flat_of_isLocalRing
  let e : (Fin (Module.finrank R (LinearMap.ker ψ₀)) → R) ≃ₗ[R] LinearMap.ker ψ₀ :=
    (Module.finBasis R (LinearMap.ker ψ₀)).equivFun.symm
  have hA : ∀ u, LinearMap.toMatrix' ((LinearMap.ker ψ₀).subtype ∘ₗ e.toLinearMap) *ᵥ u =
      (e u : Fin d → R) := fun u ↦ by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨_, d, LinearMap.toMatrix' ((LinearMap.ker ψ₀).subtype ∘ₗ e.toLinearMap),
    (LinearMap.ker φ).subtype ∘ₗ ψ₀, fun u u' h ↦ ?_, ?_, fun z ↦ ?_⟩
  · rw [hA, hA] at h
    exact e.injective (Subtype.ext h)
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hψ₀, Submodule.map_top,
      Submodule.range_subtype]
  · simp only [LinearMap.comp_apply, Submodule.subtype_apply, ZeroMemClass.coe_eq_zero, hA]
    constructor
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, by simp⟩
    · rintro ⟨u, rfl⟩
      exact (e u).property

/-- Coherent local, weak global dimension `≤ 3`: every annihilator has a free resolution of
length one. -/
theorem hasFreeRes_ann [IsLocalRing R]
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (hw : weakGlobalDim R ≤ 3)
    (x : R) : HasFreeRes (fun y ↦ x * y = 0) := by
  classical
  set φ : (Fin 1 → R) →ₗ[R] R := (LinearMap.mulLeft R x) ∘ₗ LinearMap.proj 0
  obtain ⟨c, d, A, ψ, hA, hrange, hker⟩ := exists_freeRes_ker hcoh hw φ
  set π : Fin d → R := fun i ↦ ψ (fun j ↦ if i = j then 1 else 0) 0
  have hψπ : ∀ z, z ⬝ᵥ π = ψ z 0 := fun z ↦ by
    rw [LinearMap.pi_apply_eq_sum_univ ψ z]
    simp [π, dotProduct]
  have hmem : ∀ v, v ∈ LinearMap.range ψ ↔ x * v 0 = 0 := fun v ↦ by
    rw [hrange]; simp [φ]
  refine ⟨c, d, A, π, hA, fun z ↦ ?_, fun t ↦ ?_⟩
  · rw [hψπ, ← hker]
    constructor
    · intro h0
      funext i
      rw [Subsingleton.elim i 0]
      exact h0
    · intro h0
      rw [h0]; rfl
  · constructor
    · intro ht
      obtain ⟨z, hz⟩ := (hmem fun _ ↦ t).mpr ht
      exact ⟨z, by rw [hψπ, hz]⟩
    · rintro ⟨z, rfl⟩
      rw [hψπ]
      exact (hmem _).mp ⟨z, rfl⟩

/-- Coherent local domain, weak global dimension `≤ 3`: `aR ∩ bR` has a free resolution of
length one. -/
theorem hasFreeRes_inter [IsLocalRing R] [IsDomain R]
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (hw : weakGlobalDim R ≤ 3)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : HasFreeRes (fun t ↦ a ∣ t ∧ b ∣ t) := by
  classical
  obtain ⟨c, d, A, ψ, hA, hrange, hker⟩ := exists_freeRes_ker hcoh hw (pairMap a b)
  set π : Fin d → R := fun i ↦ ψ (fun j ↦ if i = j then 1 else 0) 0 * a
  have hψπ : ∀ z, z ⬝ᵥ π = ψ z 0 * a := fun z ↦ by
    rw [LinearMap.pi_apply_eq_sum_univ ψ z]
    simp [π, dotProduct, Finset.sum_mul, mul_assoc]
  have hmem : ∀ v, v ∈ LinearMap.range ψ ↔ v 0 * a + v 1 * b = 0 := fun v ↦ by
    rw [hrange, LinearMap.mem_ker, pairMap_apply]
  refine ⟨c, d, A, π, hA, fun z ↦ ?_, fun t ↦ ?_⟩
  · rw [hψπ, ← hker]
    constructor
    · intro h0
      have h0' : ψ z 0 = 0 := (mul_eq_zero.mp h0).resolve_right ha
      have h1 := (hmem (ψ z)).mp ⟨z, rfl⟩
      rw [h0', zero_mul, zero_add] at h1
      have h1' : ψ z 1 = 0 := (mul_eq_zero.mp h1).resolve_right hb
      funext i
      fin_cases i
      · exact h0'
      · exact h1'
    · intro h0
      rw [h0]; simp
  · constructor
    · rintro ⟨⟨r, rfl⟩, ⟨r', hr'⟩⟩
      obtain ⟨z, hz⟩ := (hmem ![r, -r']).mpr (by simp; linear_combination hr')
      exact ⟨z, by rw [hψπ, hz]; simp [mul_comm]⟩
    · rintro ⟨z, rfl⟩
      rw [hψπ]
      have h1 := (hmem (ψ z)).mp ⟨z, rfl⟩
      exact ⟨dvd_mul_left a _, ⟨-ψ z 1, by linear_combination h1⟩⟩

/-- **Glaz Cor. 6.2.10 for weak global dimension `≤ 3`**: a coherent commutative local ring of
weak global dimension `≤ 3` is a GCD domain. -/
theorem isGCDDomain_of_coherent_of_isLocalRing [IsLocalRing R]
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (hw : weakGlobalDim R ≤ 3) :
    IsDomain R ∧ IsGCDMonoid R := by
  have : NoZeroDivisors R := ⟨fun {x y} hxy ↦ by
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (eq_zero_of_hasFreeRes hx (hasFreeRes_ann hcoh hw x) hxy)⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  refine ⟨this, isGCDMonoid_of_inf_principal fun a b ha hb ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_gcd_of_hasFreeRes ha hb (hasFreeRes_inter hcoh hw ha hb)
  refine ⟨t, ?_⟩
  ext s
  simp [Ideal.mem_span_singleton, ht]

/-- **Coherent ∧ weak global dimension `≤ 3` ⟹ every `R_𝔭` is a GCD domain** (hence integrally
closed): `R_𝔭` is coherent (`MP_9_P_87`) of weak global dimension `≤ 3`
(`weakGlobalDim_localization_le`). -/
theorem localization_of_coherent
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (hw : weakGlobalDim R ≤ 3)
    (p : Ideal R) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsGCDMonoid (Localization.AtPrime p) := by
  have hcoh' : ∀ I : Ideal (Localization.AtPrime p), I.FG →
      Module.FinitePresentation (Localization.AtPrime p) I :=
    MP_9_P_87 p.primeCompl hcoh
  exact isGCDDomain_of_coherent_of_isLocalRing hcoh'
    (by exact_mod_cast weakGlobalDim_localization_le p.primeCompl (n := 3) (by exact_mod_cast hw))

end Coherent

end CoherentDimThree

end DartLean
