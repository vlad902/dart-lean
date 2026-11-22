module

public import DartLean.Ring
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Framework.UnitsConstructions

/-! # Nilpotents and idempotents of endomorphism and matrix rings

* `isIdempotentElem_iff_exists_projection`: the idempotents of `End_R(E)` are exactly the
  projections `p.projection q h` onto a submodule `p` along a complement `q`.
* `matrix_isIdempotentElem_iff_exists_projection`: the same for `M_n(K)` acting on `Kⁿ`.
* `matrix_isNilpotent_iff_pow_card_eq_zero`: over a reduced commutative ring, an `n × n` matrix
  is nilpotent iff its `n`-th power vanishes (Cayley–Hamilton).
-/

@[expose] public section

namespace DartLean

/-- **Idempotents of an endomorphism ring**: `T ∈ End_R(E)` is idempotent iff it is the projection
onto some submodule `p` along a complement `q` (then `p = range T`, `q = ker T`). -/
theorem isIdempotentElem_iff_exists_projection {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (T : Module.End R E) :
    IsIdempotentElem T ↔
      ∃ (p q : Submodule R E) (h : IsCompl p q), T = p.projection q h := by
  constructor
  · intro hT
    exact ⟨_, _, LinearMap.IsIdempotentElem.isCompl hT, LinearMap.IsIdempotentElem.eq_projection hT⟩
  · rintro ⟨p, q, h, rfl⟩
    exact Submodule.isIdempotentElem_projection h

/-- **Idempotents of a matrix ring**: `A ∈ M_n(K)` is idempotent iff, as an operator on `Kⁿ`, it is
the projection onto a subspace along a complement. -/
theorem matrix_isIdempotentElem_iff_exists_projection {n K : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] (A : Matrix n n K) :
    IsIdempotentElem A ↔
      ∃ (p q : Submodule K (n → K)) (h : IsCompl p q), Matrix.toLin' A = p.projection q h := by
  rw [← isIdempotentElem_iff_exists_projection]
  change A * A = A ↔ Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' A = Matrix.toLinAlgEquiv' A
  rw [← map_mul, (Matrix.toLinAlgEquiv' (R := K) (n := n)).injective.eq_iff]

/-- Over a reduced commutative ring an `n × n` matrix is nilpotent iff `A ^ n = 0`. -/
theorem matrix_isNilpotent_iff_pow_card_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] [IsReduced K] (A : Matrix n n K) :
    IsNilpotent A ↔ A ^ Fintype.card n = 0 := by
  refine ⟨fun hA => ?_, fun h => ⟨_, h⟩⟩
  have h0 : A.charpoly - Polynomial.X ^ Fintype.card n = 0 := by
    ext i
    exact (Polynomial.isNilpotent_iff.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA) i).eq_zero
  have hc : A.charpoly = Polynomial.X ^ Fintype.card n := sub_eq_zero.mp h0
  have := Matrix.aeval_self_charpoly A
  rwa [hc, map_pow, Polynomial.aeval_X] at this

/-- **Idempotents of the upper triangular matrix ring** `T_m(K)`: the upper triangular matrices
acting on `Kᵐ` as the projection onto a subspace along a complement. -/
theorem upperTri_isIdempotentElem_iff_exists_projection {m : ℕ} {K : Type*} [CommRing K]
    (x : UpperTri.UT m K) :
    IsIdempotentElem x ↔
      ∃ (p q : Submodule K (Fin m → K)) (h : IsCompl p q),
        Matrix.toLin' (x : Matrix (Fin m) (Fin m) K) = p.projection q h :=
  (isIdempotentElem_subring_iff _).trans (matrix_isIdempotentElem_iff_exists_projection _)

/-- Nilpotency transports along a ring isomorphism. -/
theorem mem_nilpotents_iff_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) (x : A) :
    x ∈ nilpotents A ↔ e x ∈ nilpotents B :=
  ⟨fun h => IsNilpotent.map h e, fun h => by simpa using IsNilpotent.map h e.symm⟩

/-- Zero divisors transport along a ring isomorphism. -/
theorem mem_zeroDivisors_iff_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) (x : A) :
    x ∈ zeroDivisors A ↔ e x ∈ zeroDivisors B := by
  change x ∉ nonZeroDivisors A ↔ e x ∉ nonZeroDivisors B
  refine not_congr ⟨fun h => ?_, fun h => mem_nonZeroDivisors_of_injective e.injective h⟩
  exact mem_nonZeroDivisors_of_injective e.symm.injective (by simpa using h)

/-- **Idempotents of a ring of operators**: if `f : A →+* End_R(E)` is injective, `x ∈ A` is
idempotent iff `f x` is the projection onto a submodule along a complement. -/
theorem isIdempotentElem_iff_exists_projection_of_injective {A R E : Type*} [Ring A] [Ring R]
    [AddCommGroup E] [Module R E] {f : A →+* Module.End R E} (hf : Function.Injective f) (x : A) :
    IsIdempotentElem x ↔
      ∃ (p q : Submodule R E) (h : IsCompl p q), f x = p.projection q h := by
  rw [← isIdempotentElem_iff_exists_projection]
  change x * x = x ↔ f x * f x = f x
  rw [← map_mul, hf.eq_iff]

/-- **Zero divisors of a triangular ring with Boolean diagonal rings** `[[A, N], [0, B]]`: exactly
the non-units.  If `a ≠ 1` then `x · [[1 - a, 0], [0, 0]] = 0`; if `b ≠ 1` then
`[[0, 0], [0, 1 - b]] · x = 0`. -/
theorem triangular_zeroDivisors_eq_compl_units_of_boolean {A B N : Type*} [Ring A] [Ring B]
    [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    (hA : ∀ a : A, a * a = a) (hB : ∀ b : B, b * b = b) :
    zeroDivisors (Triangular A B N) = (units (Triangular A B N))ᶜ := by
  ext x
  constructor
  · intro hx hux
    exact hx hux.mem_nonZeroDivisors
  · intro hx hreg
    have hx' : ¬ (IsUnit x.fst.1 ∧ IsUnit x.fst.2) := fun h => hx (Triangular.isUnit_iff_diag.mpr h)
    rw [← Triangular.mk_fst_snd x] at hreg
    rcases not_and_or.mp hx' with ha | hb
    · have ha1 : x.fst.1 ≠ 1 := fun h => ha (h ▸ isUnit_one)
      have h0 : Triangular.mk x.fst.1 x.fst.2 x.snd.val *
          Triangular.mk (1 - x.fst.1) (0 : B) (0 : N) = 0 := by
        rw [Triangular.mk_mul_mk, mul_sub, mul_one, hA, sub_self, mul_zero, smul_zero,
          MulOpposite.op_zero, zero_smul, add_zero, Triangular.mk_zero_zero_zero]
      have := (mem_nonZeroDivisors_iff.mp hreg).1 _ h0
      rw [← Triangular.mk_zero_zero_zero, Triangular.mk_eq_mk_iff] at this
      exact ha1 (sub_eq_zero.mp this.1).symm
    · have hb1 : x.fst.2 ≠ 1 := fun h => hb (h ▸ isUnit_one)
      have h0 : Triangular.mk (0 : A) (1 - x.fst.2) (0 : N) *
          Triangular.mk x.fst.1 x.fst.2 x.snd.val = 0 := by
        rw [Triangular.mk_mul_mk, sub_mul, one_mul, hB, sub_self, zero_mul, zero_smul,
          smul_zero, add_zero, Triangular.mk_zero_zero_zero]
      have := (mem_nonZeroDivisors_iff.mp hreg).2 _ h0
      rw [← Triangular.mk_zero_zero_zero, Triangular.mk_eq_mk_iff] at this
      exact hb1 (sub_eq_zero.mp this.2.1).symm

/-- **Idempotents of a triangular ring with Boolean diagonal rings**: `[[a, n], [0, b]]` is
idempotent iff `n = a • n + n • b`. -/
theorem triangular_isIdempotentElem_iff_of_boolean {A B N : Type*} [Ring A] [Ring B]
    [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    (hA : ∀ a : A, a * a = a) (hB : ∀ b : B, b * b = b) (x : Triangular A B N) :
    IsIdempotentElem x ↔
      x.snd.val = x.fst.1 • x.snd.val + (MulOpposite.op x.fst.2 : Bᵐᵒᵖ) • x.snd.val := by
  conv_lhs => rw [← Triangular.mk_fst_snd x]
  change _ * _ = _ ↔ _
  rw [Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff, hA, hB]
  simp only [true_and]
  exact eq_comm

/-- **Zero divisors of a matrix ring over a domain**: `A ∈ M_n(K)` is a zero divisor iff
`det A = 0`.  If `det A ≠ 0` then `adj A · A = A · adj A = det A · 1` cancels; if `det A = 0` there
is `v ≠ 0` with `A v = 0`, and the matrix with every column `v` is killed by `A`. -/
theorem matrix_mem_zeroDivisors_iff_det_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] [IsDomain K] (A : Matrix n n K) :
    A ∈ zeroDivisors (Matrix n n K) ↔ A.det = 0 := by
  constructor
  · intro hA
    by_contra hd
    apply hA
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun B hB => ?_, fun B hB => ?_⟩
    · have h : A.det • B = 0 := by
        rw [← one_mul B, ← smul_mul_assoc, ← Matrix.adjugate_mul, mul_assoc, hB, mul_zero]
      exact (smul_eq_zero.mp h).resolve_left hd
    · have h : A.det • B = 0 := by
        rw [← mul_one B, ← mul_smul_comm, ← Matrix.mul_adjugate, ← mul_assoc, hB, zero_mul]
      exact (smul_eq_zero.mp h).resolve_left hd
  · intro hd hA
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hB : A * Matrix.of (fun k (_ : n) => v k) = 0 := by
      ext k j
      have := congrFun hAv k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have := (mem_nonZeroDivisors_iff.mp hA).1 _ hB
    exact hi (by simpa using congrFun (congrFun this i) i)

/-- **Cutting an operator down to `ker g`.**  If `g` commutes with `X` and has finite rank, there is
a projection `π` onto `ker g` (along a finite-dimensional complement) such that `X π - X` has
finite rank. -/
theorem exists_proj_ker_of_fg_range {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (X g : Module.End K V) (hg : (LinearMap.range g).FG) :
    ∃ π : Module.End K V, (∀ v, g (π v) = 0) ∧ (∀ v, g v = 0 → π v = v) ∧
      (LinearMap.range (X * π - X)).FG := by
  obtain ⟨C, h⟩ := (LinearMap.ker g).exists_isCompl
  refine ⟨(LinearMap.ker g).projection C h, fun v => ?_, fun v hv => ?_, ?_⟩
  · exact LinearMap.mem_ker.mp (Submodule.projection_apply_mem h v)
  · exact Submodule.projection_apply_left h ⟨v, hv⟩
  · have hfin : Module.Finite K (LinearMap.range g) := Module.Finite.iff_fg.mpr hg
    have hC : Module.Finite K C :=
      Module.Finite.equiv ((g.quotKerEquivRange).symm.trans
        (Submodule.quotientEquivOfIsCompl _ C h))
    have hCfg : (C.map X).FG := (Module.Finite.iff_fg.mp hC).map X
    refine Submodule.FG.of_le hCfg ?_
    rintro _ ⟨v, rfl⟩
    have hv : (X * (LinearMap.ker g).projection C h - X) v = X (-(C.projection _ h.symm v)) := by
      rw [Submodule.projection_eq_self_sub_projection h v]
      simp
    rw [hv]
    exact Submodule.mem_map_of_mem (C.neg_mem (Submodule.projection_apply_mem _ v))

/-- With `π` as in `exists_proj_ker_of_fg_range` and `X` commuting with `g`,
`(X π)^(k+1) = X^(k+1) π`. -/
theorem pow_mul_proj_of_commute {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {X g π : Module.End K V} (hc : Commute X g) (h1 : ∀ v, g (π v) = 0)
    (h2 : ∀ v, g v = 0 → π v = v) (k : ℕ) : (X * π) ^ (k + 1) = X ^ (k + 1) * π := by
  have hπXπ : π * X * π = X * π := by
    ext v
    change π (X (π v)) = X (π v)
    refine h2 _ ?_
    have := LinearMap.congr_fun hc.eq.symm (π v)
    change g (X (π v)) = X (g (π v)) at this
    rw [this, h1, map_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc (X ^ (k + 1)), ← mul_assoc π, hπXπ, ← mul_assoc, ← pow_succ]

/-- **Idempotents of a subring of an endomorphism ring**: the projections lying in it. -/
theorem subring_isIdempotentElem_iff_exists_projection {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] (S : Subring (Module.End R E)) (x : S) :
    IsIdempotentElem x ↔
      ∃ (p q : Submodule R E) (h : IsCompl p q), (x : Module.End R E) = p.projection q h :=
  (isIdempotentElem_subring_iff S).trans (isIdempotentElem_iff_exists_projection _)

/-- **Nilpotent finite-rank operators**: an operator `F` of finite rank `r` on a vector space is
nilpotent iff `F ^ (r + 1) = 0` (its restriction to `range F` is a nilpotent operator on an
`r`-dimensional space, killed by its characteristic polynomial `X ^ r`). -/
theorem isNilpotent_iff_pow_finrank_range_succ {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (F : Module.End K V) (hF : (LinearMap.range F).FG) :
    IsNilpotent F ↔ F ^ (Module.finrank K (LinearMap.range F) + 1) = 0 := by
  refine ⟨fun hN => ?_, fun h => ⟨_, h⟩⟩
  have : Module.Finite K (LinearMap.range F) := Module.Finite.iff_fg.mpr hF
  have hmaps : ∀ v ∈ LinearMap.range F, F v ∈ LinearMap.range F :=
    fun v _ => LinearMap.mem_range_self F v
  have hG : IsNilpotent (F.restrict hmaps) := Module.End.isNilpotent.restrict hmaps hN
  have hGr : (F.restrict hmaps) ^ Module.finrank K (LinearMap.range F) = 0 := by
    have hc := LinearMap.isNilpotent_iff_charpoly _ |>.mp hG
    have := LinearMap.aeval_self_charpoly (F.restrict hmaps)
    rwa [hc, map_pow, Polynomial.aeval_X] at this
  refine LinearMap.ext fun v => ?_
  rw [pow_succ, mul_apply_eq_comp, LinearMap.zero_apply]
  have := LinearMap.congr_fun hGr ⟨F v, LinearMap.mem_range_self F v⟩
  rw [Module.End.pow_restrict, LinearMap.restrict_apply, LinearMap.zero_apply] at this
  exact congrArg Subtype.val this

/-- **Idempotents of `ℤ/n`** (Chinese remainder theorem): `x` is idempotent iff for some divisor
`d ∣ n`, `x ≡ 0 (mod d)` and `x ≡ 1 (mod n/d)`. -/
theorem zmod_isIdempotentElem_iff_exists_dvd {n : ℕ} [NeZero n] (x : ZMod n) :
    IsIdempotentElem x ↔
      ∃ d : ℕ, d ∣ n ∧ (d : ℤ) ∣ (x.val : ℤ) ∧ ((n / d : ℕ) : ℤ) ∣ (x.val : ℤ) - 1 := by
  set a : ℤ := (x.val : ℤ) with ha
  have hx : ((a : ℤ) : ZMod n) = x := by rw [ha, Int.cast_natCast, ZMod.natCast_zmod_val]
  have key : IsIdempotentElem x ↔ (n : ℤ) ∣ a * (a - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, IsIdempotentElem, ← hx, ← sub_eq_zero]
    push_cast
    ring_nf
  rw [key]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro h
    refine ⟨Nat.gcd x.val n, Nat.gcd_dvd_right _ _, ?_, ?_⟩
    · exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    · set d := Nat.gcd x.val n with hd
      have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hn
      have hcop : Nat.Coprime (x.val / d) (n / d) := Nat.coprime_div_gcd_div_gcd hd0
      have hxd : x.val = d * (x.val / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have h2 : ((d : ℤ) * ((n / d : ℕ) : ℤ)) ∣ (d : ℤ) * (((x.val / d : ℕ) : ℤ) * (a - 1)) := by
        have : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by exact_mod_cast hnd
        rw [← this]
        have h3 : a * (a - 1) = (d : ℤ) * (((x.val / d : ℕ) : ℤ) * (a - 1)) := by
          have hb : (x.val : ℤ) = (d : ℤ) * ((x.val / d : ℕ) : ℤ) := by
            rw [← Nat.cast_mul, ← hxd]
          rw [ha, hb]
          ring
        rwa [← h3]
      have h4 := (mul_dvd_mul_iff_left (by exact_mod_cast hd0.ne' : (d : ℤ) ≠ 0)).mp h2
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd_natCast_natCast]; exact hcop.symm)).dvd_of_dvd_mul_left h4
  · rintro ⟨d, hdn, h1, h2⟩
    have : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdn).symm
    rw [this]
    exact mul_dvd_mul h1 h2

/-- **Units of a regular element of an operator ring**: if `x` in a subring `S ⊆ End_R(M)` is von
Neumann regular in `S` (`x = x y x`), then `x` is a unit of `S` iff it is bijective on `M`.  (If `x`
is bijective, `x (y x − 1) = 0` and `(x y − 1) x = 0` force `y x = 1 = x y`.) -/
theorem subring_isUnit_iff_bijective_of_regular {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (S : Subring (Module.End R M)) {x : S} (hx : ∃ y : S, x = x * y * x) :
    IsUnit x ↔ Function.Bijective (x : Module.End R M) := by
  refine ⟨fun h => Module.End.isUnit_iff _ |>.mp (h.map S.subtype), fun hb => ?_⟩
  obtain ⟨y, hy⟩ := hx
  have hxyx : ∀ v, (x : Module.End R M) ((y : Module.End R M) ((x : Module.End R M) v)) =
      (x : Module.End R M) v := fun v => by
    conv_rhs => rw [hy]
    rfl
  have hyx : ∀ v, (y : Module.End R M) ((x : Module.End R M) v) = v := fun v => hb.1 (hxyx v)
  refine isUnit_iff_exists.mpr ⟨y, Subtype.ext (LinearMap.ext fun w => ?_),
    Subtype.ext (LinearMap.ext fun v => hyx v)⟩
  obtain ⟨v, rfl⟩ := hb.2 w
  change (x : Module.End R M) ((y : Module.End R M) ((x : Module.End R M) v)) = _
  rw [hyx]
  rfl

end DartLean
