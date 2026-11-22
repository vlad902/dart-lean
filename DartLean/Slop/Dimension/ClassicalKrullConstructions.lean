module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Radicals.MatrixPrimeIdeal
public import DartLean.Slop.Dimension.RingKrullDimProd
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank
public import DartLean.Slop.Radicals.MSystem
public import DartLean.Slop.RingProperties.P_45.Def

@[expose] public section

namespace DartLean

/-! # Classical Krull dimension under standard constructions

Tools for computing `ringClassicalKrullDim` (DART's `DIM_000001`) of noncommutative rings:

* `ringClassicalKrullDim_le_of_surjective` — a surjection `R ↠ S` gives `dim S ≤ dim R`
  (`Q ↦ f⁻¹ Q` is a strictly monotone map of prime posets);
* `ringClassicalKrullDim_eq_of_surjective` — if moreover the kernel lies in every prime of `R`
  (e.g. it is a nilpotent ideal), then `dim R = dim S`;
* `ringClassicalKrullDim_trivSqZeroExt` — a trivial extension `R ⋉ M` (in particular a
  triangular ring `[[A, N], [0, B]]`) has the dimension of `R` (resp. of `A × B`);
* `ringClassicalKrullDim_matrix` — `dim Mₙ(R) = dim R`;
* `ringClassicalKrullDim_le_one_of` — if every nonzero prime is maximal among proper two-sided
  ideals, then `dim ≤ 1`; `le_of_isPrimeIdeal_of_isArtinianRing_quotient` supplies that
  maximality when `R ⧸ P` is left Artinian;
* `ringClassicalKrullDim_eq_zero_of_P_34_of_P_45` — a 2-primal strongly π-regular ring has
  dimension `0`;
* `ringClassicalKrullDim_eq_of_surjective_of_ker_mul(_mul)` — surjections with square-zero
  (cube-zero) kernel;
* `ringClassicalKrullDim_prod` — `dim (A × B) = max (dim A) (dim B)` for noncommutative `A, B`;
* `ringClassicalKrullDim_polynomial_divisionRing` — `dim D[X] = 1` for a division ring `D`
  finite-dimensional over a field;
* `ringClassicalKrullDim_eq_one_of` — `0` prime, a central nonzero non-unit, and Artinian
  quotients by nonzero primes give `dim = 1` (orders such as `ℍ[ℤ]`);
* `ringClassicalKrullDim_eq_one_of_P_17`, `ringClassicalKrullDim_scalarFR` — fully prime rings
  with a unique nonzero proper ideal, e.g. "scalar + finite rank" rings, have `dim = 1`.
-/

open TwoSidedIdeal

/-- A strict inclusion of primes `P < Q` gives `dim ≥ 1`. -/
theorem one_le_ringClassicalKrullDim_of_lt {R : Type*} [Ring R] {P Q : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) (hQ : IsPrimeIdeal Q) (hPQ : P < Q) :
    1 ≤ ringClassicalKrullDim R := by
  have hlt : (⟨P, hP⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P}) < ⟨Q, hQ⟩ :=
    Subtype.mk_lt_mk.mpr hPQ
  refine le_trans ?_ (Order.height_le_krullDim
    (⟨Q, hQ⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P}))
  have h1 : (1 : ℕ∞) ≤ Order.height (⟨Q, hQ⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P}) :=
    le_trans le_add_self (Order.height_add_one_le hlt)
  exact_mod_cast h1

section Surjective

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f)
include hf

/-- The preimage of a prime two-sided ideal under a surjective ring map is prime. -/
theorem isPrimeIdeal_comap_of_surjective {Q : TwoSidedIdeal S} (hQ : IsPrimeIdeal Q) :
    IsPrimeIdeal (Q.comap f) := by
  refine ⟨fun h => hQ.1 ?_, fun a b hab => ?_⟩
  · rw [← one_mem_iff]
    have : (1 : R) ∈ Q.comap f := by rw [h]; trivial
    simpa [mem_comap] using this
  · have key : ∀ s : S, f a * s * f b ∈ Q := fun s => by
      obtain ⟨r, rfl⟩ := hf s
      simpa [mem_comap] using hab r
    simpa [mem_comap] using hQ.2 _ _ key

/-- `comap` along a surjection reflects `≤`. -/
theorem comap_le_comap_iff_of_surjective {Q Q' : TwoSidedIdeal S} :
    Q.comap f ≤ Q'.comap f ↔ Q ≤ Q' := by
  refine ⟨fun h s hs => ?_, fun h => comap_le_comap f h⟩
  obtain ⟨r, rfl⟩ := hf s
  have : r ∈ Q.comap f := by simpa [mem_comap] using hs
  simpa [mem_comap] using h this

/-- **A surjection `R ↠ S` gives `dim S ≤ dim R`.** -/
theorem ringClassicalKrullDim_le_of_surjective :
    ringClassicalKrullDim S ≤ ringClassicalKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (fun Q : {Q : TwoSidedIdeal S // IsPrimeIdeal Q} =>
      (⟨Q.val.comap f, isPrimeIdeal_comap_of_surjective f hf Q.property⟩ :
        {P : TwoSidedIdeal R // IsPrimeIdeal P})) ?_
  intro Q Q' h
  refine lt_of_le_not_ge ?_ ?_
  · exact (comap_le_comap_iff_of_surjective f hf).mpr h.le
  · intro h'
    exact h.not_ge ((comap_le_comap_iff_of_surjective f hf).mp h')

/-- The image of a two-sided ideal containing the kernel of a surjection. -/
def imageOfSurjective (P : TwoSidedIdeal R) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {s | ∃ r ∈ P, f r = s}
    ⟨0, P.zero_mem, map_zero f⟩
    (fun ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ => ⟨x + y, P.add_mem hx hy, by rw [map_add, hxe, hye]⟩)
    (fun ⟨x, hx, hxe⟩ => ⟨-x, P.neg_mem hx, by rw [map_neg, hxe]⟩)
    (fun {s _} ⟨y, hy, hye⟩ => by
      obtain ⟨r, rfl⟩ := hf s
      exact ⟨r * y, P.mul_mem_left r y hy, by rw [map_mul, hye]⟩)
    (fun {_ s} ⟨y, hy, hye⟩ => by
      obtain ⟨r, rfl⟩ := hf s
      exact ⟨y * r, P.mul_mem_right y r hy, by rw [map_mul, hye]⟩)

theorem mem_imageOfSurjective {P : TwoSidedIdeal R} {s : S} :
    s ∈ imageOfSurjective f hf P ↔ ∃ r ∈ P, f r = s := by
  rw [imageOfSurjective, mem_mk']
  rfl

/-- If `P` contains the kernel, the preimage of its image is `P`. -/
theorem comap_imageOfSurjective {P : TwoSidedIdeal R} (hker : ∀ x, f x = 0 → x ∈ P) :
    (imageOfSurjective f hf P).comap f = P := by
  ext x
  rw [mem_comap, mem_imageOfSurjective]
  refine ⟨fun ⟨r, hr, hrx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  have : x - r ∈ P := hker _ (by rw [map_sub, hrx, sub_self])
  simpa using P.add_mem this hr

/-- The image of a prime containing the kernel of a surjection is prime. -/
theorem isPrimeIdeal_imageOfSurjective {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    (hker : ∀ x, f x = 0 → x ∈ P) : IsPrimeIdeal (imageOfSurjective f hf P) := by
  have hc := comap_imageOfSurjective f hf hker
  refine ⟨fun h => hP.1 ?_, fun a b hab => ?_⟩
  · rw [← hc, h]
    ext x; simp [mem_comap]
  · obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    have key : ∀ r : R, a * r * b ∈ P := fun r => by
      rw [← hc, mem_comap, map_mul, map_mul]; exact hab (f r)
    rcases hP.2 a b key with h | h
    · exact Or.inl ((mem_imageOfSurjective f hf).mpr ⟨a, h, rfl⟩)
    · exact Or.inr ((mem_imageOfSurjective f hf).mpr ⟨b, h, rfl⟩)

/-- **A surjection whose kernel lies in every prime preserves the classical Krull dimension.**
The prime posets are then isomorphic: `Q ↦ f⁻¹ Q` and `P ↦ f(P)` are mutually inverse. -/
theorem ringClassicalKrullDim_eq_of_surjective
    (hker : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → ∀ x, f x = 0 → x ∈ P) :
    ringClassicalKrullDim R = ringClassicalKrullDim S := by
  refine le_antisymm ?_ (ringClassicalKrullDim_le_of_surjective f hf)
  refine Order.krullDim_le_of_strictMono
    (fun P : {P : TwoSidedIdeal R // IsPrimeIdeal P} =>
      (⟨imageOfSurjective f hf P.val, isPrimeIdeal_imageOfSurjective f hf P.property (hker P.val P.property)⟩ :
        {Q : TwoSidedIdeal S // IsPrimeIdeal Q})) ?_
  rintro ⟨P, hP⟩ ⟨P', hP'⟩ h
  have hc := comap_imageOfSurjective f hf (hker P hP)
  have hc' := comap_imageOfSurjective f hf (hker P' hP')
  have hle : imageOfSurjective f hf P ≤ imageOfSurjective f hf P' := by
    rw [← comap_le_comap_iff_of_surjective f hf, hc, hc']; exact h.le
  refine lt_of_le_not_ge hle fun h' => h.not_ge ?_
  change P' ≤ P
  rw [← hc, ← hc']
  exact comap_le_comap f h'

/-- **A surjection with square-zero kernel preserves the classical Krull dimension**: if
`f x = 0` and `f y = 0` force `x * y = 0`, then for `x ∈ ker f` every `x * r * x` vanishes, so
`x` lies in every prime. -/
theorem ringClassicalKrullDim_eq_of_surjective_of_ker_mul
    (hker : ∀ x y : R, f x = 0 → f y = 0 → x * y = 0) :
    ringClassicalKrullDim R = ringClassicalKrullDim S := by
  refine ringClassicalKrullDim_eq_of_surjective f hf fun P hP x hx => ?_
  have key : ∀ r : R, x * r * x ∈ P := fun r => by
    rw [hker (x * r) x (by rw [map_mul, hx, zero_mul]) hx]
    exact P.zero_mem
  rcases hP.2 x x key with h | h <;> exact h

/-- **A surjection with cube-zero kernel preserves the classical Krull dimension.**  For `x` in the
kernel and any `r`, `u = x r x` has `u s u = x (r x s x r) x = 0`, so `u` lies in every prime
`P`; then `x r x ∈ P` for all `r` puts `x` in `P`. -/
theorem ringClassicalKrullDim_eq_of_surjective_of_ker_mul_mul
    (hker : ∀ x y z : R, f x = 0 → f y = 0 → f z = 0 → x * y * z = 0) :
    ringClassicalKrullDim R = ringClassicalKrullDim S := by
  refine ringClassicalKrullDim_eq_of_surjective f hf fun P hP x hx => ?_
  have hk : ∀ a b : R, f (a * x * b) = 0 := fun a b => by rw [map_mul, map_mul, hx]; simp
  have key : ∀ r : R, x * r * x ∈ P := fun r => by
    have key' : ∀ s : R, x * r * x * s * (x * r * x) ∈ P := fun s => by
      have : x * r * x * s * (x * r * x) = x * (r * x * s * x * r) * x := by noncomm_ring
      rw [this, hker x _ x hx (hk (r * x * s) r) hx]
      exact P.zero_mem
    rcases hP.2 _ _ key' with h | h <;> exact h
  rcases hP.2 x x key with h | h <;> exact h

end Surjective

/-- **A ring isomorphism preserves the classical Krull dimension.** -/
theorem ringClassicalKrullDim_eq_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    ringClassicalKrullDim R = ringClassicalKrullDim S :=
  ringClassicalKrullDim_eq_of_surjective (e : R →+* S) e.surjective fun P _ x hx => by
    have : x = 0 := e.injective (by simpa using hx)
    rw [this]; exact P.zero_mem

section TrivSqZeroExt

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- **A trivial extension `R ⋉ M` has the classical Krull dimension of `R`**: the square-zero
ideal `0 ⋉ M` lies in every prime (`inr m * x * inr m = 0`), and `R ⋉ M ↠ R` has exactly that
kernel.  Triangular rings `[[A, N], [0, B]] = (A × B) ⋉ N` are the main instance. -/
theorem ringClassicalKrullDim_trivSqZeroExt :
    ringClassicalKrullDim (TrivSqZeroExt R M) = ringClassicalKrullDim R := by
  refine ringClassicalKrullDim_eq_of_surjective (TrivSqZeroExt.fstHom ℤ R M).toRingHom
    (fun r => ⟨TrivSqZeroExt.inl r, rfl⟩) fun P hP x hx => ?_
  have hx' : x = TrivSqZeroExt.inr x.snd := by
    ext
    · exact hx
    · rfl
  have key : ∀ r : TrivSqZeroExt R M, x * r * x ∈ P := fun r => by
    have h0 : TrivSqZeroExt.inr x.snd * r * TrivSqZeroExt.inr x.snd = (0 : TrivSqZeroExt R M) := by
      ext <;> simp
    rw [hx', h0]
    exact P.zero_mem
  rcases hP.2 x x key with h | h <;> exact h

end TrivSqZeroExt

/-- **A triangular ring `[[A, N], [0, B]]` with commutative corners has classical Krull dimension
`max (dim A) (dim B)`.** -/
theorem ringClassicalKrullDim_triangular_comm (A B N : Type*) [CommRing A] [CommRing B]
    [Nontrivial A] [Nontrivial B] [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N]
    [SMulCommClass A Bᵐᵒᵖ N] :
    ringClassicalKrullDim (Triangular A B N) = max (ringKrullDim A) (ringKrullDim B) := by
  rw [ringClassicalKrullDim_trivSqZeroExt, ringClassicalKrullDim_eq_ringKrullDim,
    ringKrullDim_prod]

section Matrix

variable {R : Type*} [Ring R] (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]

theorem isPrimeIdeal_matrix_iff {I : TwoSidedIdeal R} :
    IsPrimeIdeal (I.matrix n) ↔ IsPrimeIdeal I := by
  have htop : I.matrix n ≠ ⊤ ↔ I ≠ ⊤ := by
    rw [← matrix_top]
    exact (orderIsoMatrix (R := R) (n := n)).injective.ne_iff
  refine ⟨fun h => ⟨htop.mp h.1, fun a b hab => ?_⟩,
    fun h => ⟨htop.mpr h.1, fun A B hAB => MatrixPrimeIdeal.prime_matrix I h.2 A B hAB⟩⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  have key : ∀ X : Matrix n n R,
      Matrix.scalar n a * X * Matrix.scalar n b ∈ I.matrix n := fun X => by
    rw [mem_matrix]
    intro j k
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hab (X j k)
  rcases h.2 _ _ key with h' | h'
  · left; simpa using (mem_matrix _ _ _).mp h' i i
  · right; simpa using (mem_matrix _ _ _).mp h' i i

/-- **`dim Mₙ(R) = dim R`**: `I ↦ Mₙ(I)` is an order isomorphism of two-sided ideal lattices
(`TwoSidedIdeal.orderIsoMatrix`) carrying primes exactly to primes. -/
theorem ringClassicalKrullDim_matrix :
    ringClassicalKrullDim (Matrix n n R) = ringClassicalKrullDim R := by
  let e : {P : TwoSidedIdeal R // IsPrimeIdeal P} ≃o
      {P : TwoSidedIdeal (Matrix n n R) // IsPrimeIdeal P} :=
    { toFun := fun P => ⟨P.val.matrix n, (isPrimeIdeal_matrix_iff n).mpr P.property⟩
      invFun := fun Q => ⟨TwoSidedIdeal.equivMatrix.symm Q.val, by
        rw [← isPrimeIdeal_matrix_iff n]
        have : (TwoSidedIdeal.equivMatrix.symm Q.val).matrix n = Q.val := by
          rw [← TwoSidedIdeal.equivMatrix_apply]; exact TwoSidedIdeal.equivMatrix.apply_symm_apply _
        rw [this]; exact Q.property⟩
      left_inv := fun P => Subtype.ext (by
        change TwoSidedIdeal.equivMatrix.symm (TwoSidedIdeal.equivMatrix P.val) = P.val
        exact TwoSidedIdeal.equivMatrix.symm_apply_apply _)
      right_inv := fun Q => Subtype.ext (by
        change (TwoSidedIdeal.equivMatrix.symm Q.val).matrix n = Q.val
        rw [← TwoSidedIdeal.equivMatrix_apply]; exact TwoSidedIdeal.equivMatrix.apply_symm_apply _)
      map_rel_iff' := fun {P Q} => (orderIsoMatrix (R := R) (n := n)).le_iff_le (x := P.val) (y := Q.val) }
  exact (Order.krullDim_eq_of_orderIso e).symm

end Matrix

section LeOne

variable {R : Type*} [Ring R]

/-- **If every nonzero prime is maximal among proper two-sided ideals, then `dim ≤ 1`.** -/
theorem ringClassicalKrullDim_le_one_of
    (h : ∀ P Q : TwoSidedIdeal R, IsPrimeIdeal P → P ≠ ⊥ → Q ≠ ⊤ → P ≤ Q → Q ≤ P) :
    ringClassicalKrullDim R ≤ 1 := by
  rw [ringClassicalKrullDim, Order.krullDim_le_one_iff]
  rintro ⟨P, hP⟩
  by_cases hb : P = ⊥
  · subst hb
    exact Or.inl fun Q _ => (bot_le : (⊥ : TwoSidedIdeal R) ≤ Q.val)
  · exact Or.inr fun Q hQ => h P Q.val hP hb Q.property.1 hQ

/-- **A prime `P` with `R ⧸ P` left Artinian is maximal among proper two-sided ideals.**  The
image of `Q ⊇ P` in the Artinian ring `R ⧸ P` is a proper ideal over the prime `0`, hence `0`. -/
theorem le_of_isPrimeIdeal_of_isArtinianRing_quotient {P Q : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) [IsArtinianRing (R ⧸ P.asIdeal)] (hQ : Q ≠ ⊤) (hPQ : P ≤ Q) :
    Q ≤ P := by
  set f : R →+* R ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : ∀ x, f x = 0 ↔ x ∈ P := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_asIdeal]
  have hbot : (⊥ : TwoSidedIdeal (R ⧸ P.asIdeal)).comap f = P := by
    ext x; rw [mem_comap, ← hker]; rfl
  have hnt : Nontrivial (R ⧸ P.asIdeal) := by
    refine ⟨⟨f 1, 0, fun h => hP.1 ?_⟩⟩
    rw [← one_mem_iff]; exact (hker 1).mp h
  have hprime : IsPrimeIdeal (⊥ : TwoSidedIdeal (R ⧸ P.asIdeal)) := by
    refine ⟨bot_ne_top, fun a b hab => ?_⟩
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    have key : ∀ r : R, a * r * b ∈ P := fun r => by
      rw [← hker, map_mul, map_mul]; exact hab (f r)
    rcases hP.2 a b key with h | h
    · exact Or.inl ((hker a).mpr h)
    · exact Or.inr ((hker b).mpr h)
  have hQc : (imageOfSurjective f hf Q).comap f = Q :=
    comap_imageOfSurjective f hf fun x hx => hPQ ((hker x).mp hx)
  have hQt : imageOfSurjective f hf Q ≠ ⊤ := fun h => hQ (by
    have h' := hQc
    rw [h] at h'
    rw [← h']; ext x; simp [mem_comap])
  have := le_of_isPrimeIdeal_of_isArtinianRing hprime hQt bot_le
  calc Q = (imageOfSurjective f hf Q).comap f := hQc.symm
    _ ≤ (⊥ : TwoSidedIdeal (R ⧸ P.asIdeal)).comap f := comap_le_comap f this
    _ = P := hbot

end LeOne

section PiRegular

variable {R : Type*} [Ring R]

/-- **A 2-primal strongly π-regular ring has classical Krull dimension `0`.**

Every prime `Q` contains a minimal prime `P`, which is completely prime (2-primal).  If `x ∈ Q`,
write `x ^ n = x ^ (n + 1) * y`; then `x ^ n * (1 - x * y) = 0 ∈ P`.  If `x ∉ P` then `x ^ n ∉ P`,
so `1 - x * y ∈ P ⊆ Q`, and with `x * y ∈ Q` this puts `1 ∈ Q`.  Hence `Q = P`: every prime is
minimal, so no two primes are comparable. -/
theorem ringClassicalKrullDim_eq_zero_of_P_34_of_P_45 [Nontrivial R] (h34 : P_34 R)
    (h45 : P_45 R) : ringClassicalKrullDim R = 0 := by
  -- the key step: a minimal prime is maximal among proper ideals
  have hmax : ∀ P Q : TwoSidedIdeal R, Minimal IsPrimeIdeal P → Q ≠ ⊤ → P ≤ Q → Q ≤ P := by
    intro P Q hP hQ hPQ x hx
    by_contra hxP
    have hcp : P.asIdeal.IsPrime := h34 P hP
    obtain ⟨n, y, -, hxy⟩ := h45 x
    have hxn : x ^ n ∉ P := fun h => hxP (by
      have := hcp.mem_of_pow_mem n (mem_asIdeal.mpr h)
      exact mem_asIdeal.mp this)
    have h0 : x ^ n * (1 - x * y) ∈ P.asIdeal := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hxy, sub_self]
      exact P.asIdeal.zero_mem
    rcases hcp.mem_or_mem h0 with h | h
    · exact hxn (mem_asIdeal.mp h)
    · have h1 : 1 - x * y ∈ Q := hPQ (mem_asIdeal.mp h)
      have h2 : x * y ∈ Q := Q.mul_mem_right x y hx
      exact hQ ((one_mem_iff Q).mp (by simpa using Q.add_mem h1 h2))
  have hall : ∀ P : {P : TwoSidedIdeal R // IsPrimeIdeal P}, IsMax P := by
    rintro ⟨Q, hQ⟩ ⟨Q', hQ'⟩ hle
    obtain ⟨P, hPmin, hPQ⟩ := exists_isMinimalPrimeIdeal_le hQ
    have : Q' ≤ P := hmax P Q' hPmin hQ'.1 (hPQ.trans hle)
    exact this.trans hPQ
  exact le_antisymm (Order.krullDim_nonpos_iff_forall_isMax.mpr hall) Order.krullDim_nonneg

end PiRegular

section PolynomialDivisionRing

open Polynomial

variable (K : Type*) {D : Type*} [Field K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]

include K in
/-- If a two-sided ideal `P` of `D[X]` contains a monic polynomial `f`, then `D[X] ⧸ P` is a
finite-dimensional `K`-algebra (it is spanned by the images of polynomials of degree
`< deg f`, by division with remainder), hence left Artinian. -/
theorem isArtinianRing_quotient_of_monic_mem (P : TwoSidedIdeal D[X]) {f : D[X]} (hf : f.Monic)
    (hfP : f ∈ P) : IsArtinianRing (D[X] ⧸ P.asIdeal) := by
  have hfin : Module.Finite K (degreeLT D f.natDegree) := by
    have : Module.Finite D (degreeLT D f.natDegree) :=
      Module.Finite.equiv (degreeLTEquiv D f.natDegree).symm
    exact Module.Finite.trans D _
  let g : degreeLT D f.natDegree →ₗ[K] D[X] ⧸ P.asIdeal :=
    (Ideal.Quotient.mkₐ K P.asIdeal).toLinearMap ∘ₗ
      ((degreeLT D f.natDegree).subtype.restrictScalars K)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨⟨p %ₘ f, mem_degreeLT.mpr ?_⟩, ?_⟩
    · rw [← degree_eq_natDegree hf.ne_zero]
      exact degree_modByMonic_lt p hf
    · change Ideal.Quotient.mk P.asIdeal (p %ₘ f) = Ideal.Quotient.mk P.asIdeal p
      rw [Ideal.Quotient.eq]
      have : p %ₘ f - p = -(f * (p /ₘ f)) := by
        rw [← modByMonic_add_div p f]; abel_nf; rw [modByMonic_add_div]; abel
      rw [this, mem_asIdeal]
      exact P.neg_mem (P.mul_mem_right f _ hfP)
  have : Module.Finite K (D[X] ⧸ P.asIdeal) := Module.Finite.of_surjective g hg
  exact IsArtinianRing.of_finite K _

/-- Every nonzero two-sided ideal of `D[X]` contains a monic polynomial. -/
theorem exists_monic_mem_of_ne_bot {P : TwoSidedIdeal D[X]} (hP : P ≠ ⊥) :
    ∃ f : D[X], f.Monic ∧ f ∈ P := by
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ P, g ≠ 0 := by
    by_contra! h
    exact hP (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  refine ⟨C g.leadingCoeff⁻¹ * g, ?_, P.mul_mem_left _ _ hg⟩
  rw [Monic, leadingCoeff_mul, leadingCoeff_C]
  exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0)

include K in
/-- **`D[X]` has classical Krull dimension `1`** for a division ring `D` finite-dimensional over a
central field `K` (e.g. `ℍ[X]`): `0 ⊊ (X)` is a chain of primes, and every nonzero prime contains
a monic polynomial, so its quotient is Artinian and the prime is maximal. -/
theorem ringClassicalKrullDim_polynomial_divisionRing : ringClassicalKrullDim D[X] = 1 := by
  refine le_antisymm (ringClassicalKrullDim_le_one_of fun P Q hP hb hQ hPQ => ?_) ?_
  · obtain ⟨f, hf, hfP⟩ := exists_monic_mem_of_ne_bot hb
    have := isArtinianRing_quotient_of_monic_mem K P hf hfP
    exact le_of_isPrimeIdeal_of_isArtinianRing_quotient hP hQ hPQ
  · have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal D[X]) := by
      refine ⟨bot_ne_top, fun a b hab => ?_⟩
      have h1 : a * 1 * b = 0 := hab 1
      rw [mul_one] at h1
      exact mul_eq_zero.mp h1
    have hsurj : Function.Surjective (constantCoeff : D[X] →+* D) := fun a => ⟨C a, by simp⟩
    have h1 : IsPrimeIdeal ((⊥ : TwoSidedIdeal D).comap (constantCoeff : D[X] →+* D)) :=
      isPrimeIdeal_comap_of_surjective _ hsurj isPrimeIdeal_bot_of_isSimpleRing
    refine one_le_ringClassicalKrullDim_of_lt hbot h1 (lt_of_le_of_ne bot_le fun h => ?_)
    have hX : (X : D[X]) ∈ (⊥ : TwoSidedIdeal D).comap (constantCoeff : D[X] →+* D) := by
      rw [mem_comap]; simp
    rw [← h] at hX
    exact X_ne_zero hX

end PolynomialDivisionRing

section EqOne

variable {R : Type*} [Ring R]

/-- A central non-unit lies in some prime two-sided ideal: the core of a maximal left ideal
containing it. -/
theorem exists_isPrimeIdeal_mem_of_central {c : R} (hcen : ∀ r : R, c * r = r * c)
    (hnu : ¬ IsUnit c) : ∃ P : TwoSidedIdeal R, IsPrimeIdeal P ∧ c ∈ P := by
  have hne : Ideal.span {c} ≠ ⊤ := by
    intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp h)
    exact hnu ⟨⟨c, r, by rw [hcen]; exact hr, hr⟩, rfl⟩
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal _ hne
  refine ⟨coreIdeal m, isPrimeIdeal_coreIdeal hm, mem_coreIdeal.mpr fun r => hcm ?_⟩
  rw [hcen]
  exact Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩

/-- **Classical Krull dimension exactly `1`**, for a ring in which `0` is prime, some nonzero
central element is not a unit, and every nonzero prime has a left Artinian quotient. -/
theorem ringClassicalKrullDim_eq_one_of (hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal R)) {c : R}
    (hc0 : c ≠ 0) (hcen : ∀ r : R, c * r = r * c) (hnu : ¬ IsUnit c)
    (hart : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → P ≠ ⊥ → IsArtinianRing (R ⧸ P.asIdeal)) :
    ringClassicalKrullDim R = 1 := by
  refine le_antisymm (ringClassicalKrullDim_le_one_of fun P Q hP hb hQ hPQ => ?_) ?_
  · have := hart P hP hb
    exact le_of_isPrimeIdeal_of_isArtinianRing_quotient hP hQ hPQ
  · obtain ⟨P, hP, hcP⟩ := exists_isPrimeIdeal_mem_of_central hcen hnu
    refine one_le_ringClassicalKrullDim_of_lt hbot hP (lt_of_le_of_ne bot_le fun h => hc0 ?_)
    rw [← h] at hcP
    exact hcP

end EqOne

section Prod

variable (A B : Type*) [Ring A] [Ring B]

/-- The prime `P × B` of `A × B`, as a map of prime posets. -/
def primeProdL (P : {P : TwoSidedIdeal A // IsPrimeIdeal P}) :
    {P : TwoSidedIdeal (A × B) // IsPrimeIdeal P} :=
  ⟨P.val.comap (RingHom.fst A B),
    isPrimeIdeal_comap_of_surjective _ (fun a => ⟨(a, 0), rfl⟩) P.property⟩

/-- The prime `A × Q` of `A × B`, as a map of prime posets. -/
def primeProdR (Q : {Q : TwoSidedIdeal B // IsPrimeIdeal Q}) :
    {P : TwoSidedIdeal (A × B) // IsPrimeIdeal P} :=
  ⟨Q.val.comap (RingHom.snd A B),
    isPrimeIdeal_comap_of_surjective _ (fun b => ⟨(0, b), rfl⟩) Q.property⟩

theorem primeProdL_le_iff {P P' : {P : TwoSidedIdeal A // IsPrimeIdeal P}} :
    primeProdL A B P ≤ primeProdL A B P' ↔ P ≤ P' :=
  comap_le_comap_iff_of_surjective _ (fun a => ⟨(a, (0 : B)), rfl⟩)

theorem primeProdR_le_iff {Q Q' : {Q : TwoSidedIdeal B // IsPrimeIdeal Q}} :
    primeProdR A B Q ≤ primeProdR A B Q' ↔ Q ≤ Q' :=
  comap_le_comap_iff_of_surjective _ (fun b => ⟨((0 : A), b), rfl⟩)

theorem primeProdL_strictMono : StrictMono (primeProdL A B) := by
  intro P P' h
  have hf : Function.Surjective (RingHom.fst A B) := fun a => ⟨(a, 0), rfl⟩
  refine lt_of_le_not_ge ((comap_le_comap_iff_of_surjective _ hf).mpr h.le) fun h' => h.not_ge ?_
  exact (comap_le_comap_iff_of_surjective _ hf).mp h'

theorem primeProdR_strictMono : StrictMono (primeProdR A B) := by
  intro Q Q' h
  have hf : Function.Surjective (RingHom.snd A B) := fun b => ⟨(0, b), rfl⟩
  refine lt_of_le_not_ge ((comap_le_comap_iff_of_surjective _ hf).mpr h.le) fun h' => h.not_ge ?_
  exact (comap_le_comap_iff_of_surjective _ hf).mp h'

/-- Every prime of `A × B` is `P × B` or `A × Q`: it contains `(1, 0)` or `(0, 1)`, since
`(1, 0) * r * (0, 1) = 0`, and then it contains the kernel of the other projection. -/
theorem primeProdL_or_primeProdR (P : {P : TwoSidedIdeal (A × B) // IsPrimeIdeal P}) :
    (∃ Q, primeProdL A B Q = P) ∨ (∃ Q, primeProdR A B Q = P) := by
  have key : ∀ r : A × B, ((1 : A), (0 : B)) * r * ((0 : A), (1 : B)) ∈ P.val := fun r => by
    have : ((1 : A), (0 : B)) * r * ((0 : A), (1 : B)) = 0 := by ext <;> simp
    rw [this]; exact P.val.zero_mem
  rcases P.property.2 _ _ key with h | h
  · -- `(1, 0) ∈ P`: `P` contains `ker snd`
    have hf : Function.Surjective (RingHom.snd A B) := fun b => ⟨(0, b), rfl⟩
    have hk : ∀ x : A × B, RingHom.snd A B x = 0 → x ∈ P.val := fun x hx => by
      have : x = ((1 : A), (0 : B)) * x := by ext <;> simp [show x.2 = 0 from hx]
      rw [this]; exact P.val.mul_mem_right _ _ h
    exact Or.inr ⟨⟨_, isPrimeIdeal_imageOfSurjective _ hf P.property hk⟩,
      Subtype.ext (comap_imageOfSurjective _ hf hk)⟩
  · have hf : Function.Surjective (RingHom.fst A B) := fun a => ⟨(a, 0), rfl⟩
    have hk : ∀ x : A × B, RingHom.fst A B x = 0 → x ∈ P.val := fun x hx => by
      have : x = ((0 : A), (1 : B)) * x := by ext <;> simp [show x.1 = 0 from hx]
      rw [this]; exact P.val.mul_mem_right _ _ h
    exact Or.inl ⟨⟨_, isPrimeIdeal_imageOfSurjective _ hf P.property hk⟩,
      Subtype.ext (comap_imageOfSurjective _ hf hk)⟩

theorem not_primeProdR_le_primeProdL (P : {P : TwoSidedIdeal A // IsPrimeIdeal P})
    (Q : {Q : TwoSidedIdeal B // IsPrimeIdeal Q}) : ¬ primeProdR A B Q ≤ primeProdL A B P := by
  intro h
  have h1 : ((1 : A), (0 : B)) ∈ (primeProdR A B Q).val := by
    change ((1 : A), (0 : B)) ∈ Q.val.comap (RingHom.snd A B)
    rw [mem_comap]; exact Q.val.zero_mem
  have h2 := h h1
  change ((1 : A), (0 : B)) ∈ P.val.comap (RingHom.fst A B) at h2
  rw [mem_comap] at h2
  exact P.property.1 ((one_mem_iff _).mp h2)

theorem not_primeProdL_le_primeProdR (P : {P : TwoSidedIdeal A // IsPrimeIdeal P})
    (Q : {Q : TwoSidedIdeal B // IsPrimeIdeal Q}) : ¬ primeProdL A B P ≤ primeProdR A B Q := by
  intro h
  have h1 : ((0 : A), (1 : B)) ∈ (primeProdL A B P).val := by
    change ((0 : A), (1 : B)) ∈ P.val.comap (RingHom.fst A B)
    rw [mem_comap]; exact P.val.zero_mem
  have h2 := h h1
  change ((0 : A), (1 : B)) ∈ Q.val.comap (RingHom.snd A B) at h2
  rw [mem_comap] at h2
  exact Q.property.1 ((one_mem_iff _).mp h2)

/-- **`dim (A × B) = max (dim A) (dim B)`** for arbitrary (noncommutative) rings: the primes of
`A × B` are the two mutually incomparable families `P × B` and `A × Q`. -/
theorem ringClassicalKrullDim_prod :
    ringClassicalKrullDim (A × B) = max (ringClassicalKrullDim A) (ringClassicalKrullDim B) := by
  refine le_antisymm ?_ (max_le
    (Order.krullDim_le_of_strictMono _ (primeProdL_strictMono A B))
    (Order.krullDim_le_of_strictMono _ (primeProdR_strictMono A B)))
  rw [ringClassicalKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun P => ?_
  rcases primeProdL_or_primeProdR A B P with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [← Order.height_eq_of_strictMono _ (primeProdL_strictMono A B) (fun a P hP => by
      rcases primeProdL_or_primeProdR A B P with ⟨Q', rfl⟩ | ⟨Q', rfl⟩
      · exact ⟨Q', by simpa only [lt_iff_le_not_ge, primeProdL_le_iff] using hP, rfl⟩
      · exact absurd hP.le (not_primeProdR_le_primeProdL A B a Q')) Q]
    exact le_trans (Order.height_le_krullDim Q) (le_max_left _ _)
  · rw [← Order.height_eq_of_strictMono _ (primeProdR_strictMono A B) (fun a P hP => by
      rcases primeProdL_or_primeProdR A B P with ⟨Q', rfl⟩ | ⟨Q', rfl⟩
      · exact absurd hP.le (not_primeProdL_le_primeProdR A B Q' a)
      · exact ⟨Q', by simpa only [lt_iff_le_not_ge, primeProdR_le_iff] using hP, rfl⟩) Q]
    exact le_trans (Order.height_le_krullDim Q) (le_max_right _ _)

end Prod

section UniqueIdeal

variable {R : Type*} [Ring R]

/-- **A fully prime ring whose only nonzero proper ideal is `F` has classical Krull dimension
`1`**: the primes are exactly `0 ⊊ F`. -/
theorem ringClassicalKrullDim_eq_one_of_P_17 [Nontrivial R] (h17 : P_17 R) (F : TwoSidedIdeal R)
    (hF0 : F ≠ ⊥) (hFt : F ≠ ⊤) (huniq : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → I = F) :
    ringClassicalKrullDim R = 1 := by
  have hprime : ∀ I : TwoSidedIdeal R, I ≠ ⊤ → IsPrimeIdeal I := fun I hI =>
    ⟨hI, (prime_quotient_iff I).mp (h17 I hI)⟩
  refine le_antisymm (ringClassicalKrullDim_le_one_of fun P Q _ hb hQ hPQ => ?_) ?_
  · have hQ0 : Q ≠ ⊥ := fun h => hb (le_bot_iff.mp (h ▸ hPQ))
    rw [huniq Q hQ0 hQ, ← huniq P hb (fun h => hQ (top_le_iff.mp (h ▸ hPQ)))]
  · exact one_le_ringClassicalKrullDim_of_lt (hprime ⊥ bot_ne_top) (hprime F hFt)
      (lt_of_le_of_ne bot_le (Ne.symm hF0))

end UniqueIdeal

section ScalarFR

open EndFinsupp

variable {K : Type*} [Field K] {ι : Type*} {A : Type*} [Ring A] [Algebra K A]
  (φ : A →ₐ[K] Module.End K (ι →₀ K))

/-- The two-sided ideal of elements acting with finitely generated range. -/
def finiteRankPart : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | (LinearMap.range (φ x)).FG}
    (by simp [Submodule.fg_bot])
    (fun {x y} hx hy => by
      refine Submodule.FG.of_le (hx.sup hy) ?_
      rw [map_add]
      exact LinearMap.range_add_le _ _)
    (fun {x} hx => by
      change (LinearMap.range (φ (-x))).FG
      rwa [map_neg, LinearMap.range_neg])
    (fun {x y} hy => by
      change (LinearMap.range (φ (x * y))).FG
      rw [map_mul, Module.End.mul_eq_comp, LinearMap.range_comp]
      exact hy.map _)
    (fun {x y} hx => by
      change (LinearMap.range (φ (x * y))).FG
      rw [map_mul, Module.End.mul_eq_comp]
      exact Submodule.FG.of_le hx (LinearMap.range_comp_le_range _ _))

theorem mem_finiteRankPart {x : A} : x ∈ finiteRankPart φ ↔ (LinearMap.range (φ x)).FG := by
  rw [finiteRankPart, mem_mk']; rfl

/-- **A "scalar + finite rank" ring over an infinite index set has classical Krull dimension
`1`**: its ideals are `0`, the finite-rank part, and everything (`ScalarFR.p17`,
`ScalarFR.mem_of_fg`). -/
theorem ringClassicalKrullDim_scalarFR [Infinite ι] (hinj : Function.Injective φ)
    (hrank : ∀ (i : ι) (w : ι →₀ K), ∃ a : A, φ a = rankOne i w)
    (hfr : ∀ x : A, ∃ q : K,
      (LinearMap.range (φ x - algebraMap K (Module.End K (ι →₀ K)) q)).FG) :
    ringClassicalKrullDim A = 1 := by
  classical
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨e, he⟩ := hrank i (Finsupp.single i 1)
  have he0 : e ≠ 0 := fun h => by
    have := congrArg (fun f : Module.End K (ι →₀ K) => f (Finsupp.single i 1)) he
    simp only [h, map_zero, LinearMap.zero_apply, rankOne_apply, Finsupp.single_eq_same,
      one_smul] at this
    exact Finsupp.single_ne_zero.mpr one_ne_zero this.symm
  have hnt : Nontrivial A := ⟨⟨e, 0, he0⟩⟩
  have heF : e ∈ finiteRankPart φ := by
    rw [mem_finiteRankPart, he]
    refine Submodule.FG.of_le (Submodule.fg_span_singleton (Finsupp.single i (1 : K))) ?_
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨v i, by simp⟩
  have hFt : finiteRankPart φ ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ finiteRankPart φ := h ▸ trivial
    rw [mem_finiteRankPart, map_one, Module.End.one_eq_id, LinearMap.range_id] at h1
    have : Module.Finite K (ι →₀ K) := Module.finite_def.mpr h1
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ι))
    exact not_finite ι
  refine ringClassicalKrullDim_eq_one_of_P_17 (ScalarFR.p17 φ hinj hrank hfr) (finiteRankPart φ)
    (fun h => he0 (by rw [h] at heF; exact heF)) hFt fun I hI0 hIt => ?_
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    exact hI0 (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  have hFI : finiteRankPart φ ≤ I := fun s hs =>
    ScalarFR.mem_of_fg φ hinj hrank I hzI hz0 ((mem_finiteRankPart φ).mp hs)
  refine le_antisymm (fun x hx => ?_) hFI
  obtain ⟨q, hq⟩ := hfr x
  have hxq : x - algebraMap K A q ∈ finiteRankPart φ := by
    rwa [mem_finiteRankPart, map_sub, AlgHom.commutes]
  by_cases hq0 : q = 0
  · simpa [hq0] using hxq
  · exfalso
    have hqI : algebraMap K A q ∈ I := by
      simpa using I.sub_mem hx (hFI hxq)
    refine hIt ((one_mem_iff I).mp ?_)
    have : (1 : A) = algebraMap K A q⁻¹ * algebraMap K A q := by
      rw [← map_mul, inv_mul_cancel₀ hq0, map_one]
    rw [this]
    exact I.mul_mem_left _ _ hqI

end ScalarFR

end DartLean
