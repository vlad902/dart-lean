module

public import DartLean.Slop.Rings.R_67.Def
public import DartLean.Slop.EventuallyToeplitz.SterSBlock
public import DartLean.Slop.EventuallyToeplitz.SterSRegular
public import DartLean.Slop.EventuallyToeplitz.Main

@[expose] public section

namespace DartLean

/-! # `RING_000067` is clean (`PROP_000052`)

DaRT records `PROP_000052` for `RING_000067` as `has = true`, citing Šter's title *"Corner rings
of a clean ring need not be clean"* (J. Šter, *Corner Rings of a Clean Ring Need Not be Clean*,
Communications in Algebra **40** (2012), no. 5, 1595–1604, Example 3.4, pp. 1601–1602).  `R_67` is
the clean ring `T + F` of that example (over a field `F` of characteristic `2`).  Šter's own
argument there covers only the scalar parts `λ ∈ {0, 1}` (his scalar field is `ℤ₂`); the general
`λ` needs his 2014 matrix theorem:

> J. Šter, *The clean property is not a Morita invariant*, Journal of Algebra **420** (2014),
> 15–38, **Theorem 5.4** (p. 29): if `R` is clean and separative, every `A ∈ M_k(S(R,F))` whose
> image `ψ(A) ∈ M_k(F((X)))` is **not scalar** is clean in `M_k(S(R,F))`.

Here `R = F` (a field: clean, and separative since `K₀(F) = ℤ`), so `S(F,F) = R_70F`.  Theorem 5.4
is `R_67.P52.ster_theorem_5_4`, stated here without the symbol map `ψ` ("`ψ(A)` scalar" is
"`A ≡ c·1 (mod M_k(I))` for some `c ∈ S`", `I = {rows eventually vanish} = ker ψ`) and proved in
`DartLean/Slop/EventuallyToeplitz/Main.lean` (`SterT54.isCleanElem_of_not_scalar`, with
`ψ = SterS.symbol` from `DartLean/Slop/EventuallyToeplitz/SterSSymbol.lean`). The rest is proved
here:

* **Reduction to a block.**  `x = κ(λ) + N` with `N = block n N₀`; for `m = n + 1` and `P` the
  projection on the first `m` coordinates, `x` is block diagonal, `P x P = block m A`, and
  `(1 − P) x (1 − P) = λ (1 − P)`, a unit of the complementary corner when `λ ≠ 0`
  (`λ = 0` is reduced to `λ = 1` by `x ↦ 1 − x`).  So `A` clean in `M_m(R_70F)` gives `x` clean
  (`clean_of_hom_triangular`).
* **`ψ(A)` not scalar** — Theorem 5.4.
* **`ψ(A)` scalar.**  The padding row/column (`A_{m−1,m−1} = λ`, nothing else in that row or
  column) forces the scalar to be `λ` mod `I`, i.e. `A = λ·1 + N₀'` with every entry of `N₀'`
  having its rows vanish from some `h` on.  Cutting every entry by `e = Σ_{i<h} e_ii`, the matrix
  is block *triangular* (`(1−e) N₀' = 0`), its `e`-corner is the image of an element of
  `M_m(M_h(F))` (a clean ring, Han–Nicholson) and its `(1−e)`-corner is `λ(1−e)`, a unit; this is
  Šter's own `ψ(A)`-scalar step (proof of Theorem 6.2, p. 33), with Lemma 2.1 replaced by the
  simpler triangular gluing.

See `DartLean/Slop/EventuallyToeplitz/Main.lean` for the structure of the proof of Theorem 5.4.
-/

namespace R_67.P52

universe u v

/- `Subring.toCommRing` makes every instance search on `↥(SterS.sub F F)` / `↥(R_67.sub prm)`
re-try (and fail) `CommRing (SterS.E _)` many times during unification; none of these rings is
commutative. -/
attribute [-instance] Subring.toCommRing

/-! ### Ring-theoretic gluing -/

section Gluing

variable {R : Type*} [Ring R]

/-- **Block-triangular gluing.**  Let `Q` be an idempotent, and `x` with `(1 − Q) x Q = 0`.  If
`Q x Q = ε + u` with `ε` idempotent and `u` a unit of the corner `QRQ` (inverse `v`), and
`(1 − Q) x (1 − Q)` is a unit of the corner `(1−Q)R(1−Q)` (inverse `w`), then `x` is clean:
`x = ε + (x − ε)` with `(x − ε)⁻¹ = v − v b w + w`, `b = Q x (1 − Q)`. -/
theorem clean_of_triangular {Q x ε u v w : R} (hQ : Q * Q = Q) (hε : IsIdempotentElem ε)
    (hQu : Q * u = u) (huQ : u * Q = u) (hQv : Q * v = v) (hvQ : v * Q = v)
    (huv : u * v = Q) (hvu : v * u = Q) (hQw : Q * w = 0) (hwQ : w * Q = 0)
    (hlow : (1 - Q) * x * Q = 0) (hcorner : Q * x * Q = ε + u)
    (hdw : (1 - Q) * x * (1 - Q) * w = 1 - Q) (hwd : w * ((1 - Q) * x * (1 - Q)) = 1 - Q) :
    ∃ e U : R, IsIdempotentElem e ∧ IsUnit U ∧ x = e + U := by
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = 1 - Q := ⟨_, rfl⟩
  rw [← hQ'] at hlow hdw hwd
  have hsum : Q + Q' = 1 := by rw [hQ']; abel
  have hQ'Q : Q' * Q = 0 := by rw [hQ', sub_mul, one_mul, hQ, sub_self]
  have hQQ' : Q * Q' = 0 := by rw [hQ', mul_sub, mul_one, hQ, sub_self]
  have hQ'Q' : Q' * Q' = Q' := by rw [hQ', mul_sub, mul_one, sub_mul, one_mul, hQ]; abel
  obtain ⟨b, hb⟩ : ∃ b, b = Q * x * Q' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Q' * x * Q' := ⟨_, rfl⟩
  rw [← hd] at hdw hwd
  have hx : x = ε + (u + b + d) := by
    have : x = Q * x * Q + Q * x * Q' + Q' * x * Q + Q' * x * Q' := by
      rw [hQ']; noncomm_ring
    rw [this, hlow, hcorner, hb, hd]; abel
  -- the orthogonality relations
  have hQb : Q * b = b := by rw [hb, ← mul_assoc, ← mul_assoc, hQ]
  have hbQ' : b * Q' = b := by rw [hb, mul_assoc, hQ'Q']
  have hbv : ∀ y, y * b * v = 0 := fun y => by
    rw [hb, ← hQv]; simp only [mul_assoc]
    rw [← mul_assoc Q' Q v, hQ'Q, zero_mul, mul_zero, mul_zero, mul_zero]
  have hdv : ∀ y, y * d * v = 0 := fun y => by
    rw [hd, ← hQv]; simp only [mul_assoc]
    rw [← mul_assoc Q' Q v, hQ'Q, zero_mul, mul_zero, mul_zero, mul_zero]
  have hvd : ∀ y, y * v * d = 0 := fun y => by
    rw [hd, ← hvQ]; simp only [mul_assoc]
    rw [← mul_assoc Q Q' (x * Q'), hQQ', zero_mul, mul_zero, mul_zero]
  have huw : ∀ y, y * u * w = 0 := fun y => by
    rw [← huQ]; simp only [mul_assoc]
    rw [hQw, mul_zero, mul_zero]
  have hwu : ∀ y, y * w * u = 0 := fun y => by
    rw [← hQu]; simp only [mul_assoc]
    rw [← mul_assoc w Q u, hwQ, zero_mul, mul_zero]
  have hwb : ∀ y, y * w * b = 0 := fun y => by
    rw [← hQb]; simp only [mul_assoc]
    rw [← mul_assoc w Q b, hwQ, zero_mul, mul_zero]
  have hwd' : ∀ y, y * w * d = y * Q' := fun y => by rw [mul_assoc, hwd]
  have hdw' : ∀ y, y * d * w = y * Q' := fun y => by rw [mul_assoc, hdw]
  have huv' : ∀ y, y * u * v = y * Q := fun y => by rw [mul_assoc, huv]
  have hvu' : ∀ y, y * v * u = y * Q := fun y => by rw [mul_assoc, hvu]
  have hQb' : ∀ y, y * Q * b = y * b := fun y => by rw [mul_assoc, hQb]
  have hbQ'' : ∀ y, y * b * Q' = y * b := fun y => by rw [mul_assoc, hbQ']
  refine ⟨ε, u + b + d, hε, ?_, hx⟩
  refine ⟨⟨u + b + d, v - v * b * w + w, ?_, ?_⟩, rfl⟩
  · have e1 : (u + b + d) * (v - v * b * w + w) =
        u * v - u * v * b * w + u * w + (b * v - b * v * b * w + b * w)
          + (d * v - d * v * b * w + d * w) := by noncomm_ring
    have hu1 : u * w = 0 := by simpa using huw 1
    have hb1 : b * v = 0 := by simpa using hbv 1
    have hd1 : d * v = 0 := by simpa using hdv 1
    rw [e1, hu1, hb1, hd1, huv, hQb, hdw]
    simp only [zero_mul]
    rw [← hsum]
    abel
  · have e2 : (v - v * b * w + w) * (u + b + d) =
        v * u + v * b + v * d - (v * b * w * u + v * b * w * b + v * b * w * d)
          + (w * u + w * b + w * d) := by noncomm_ring
    have hw1 : w * u = 0 := by simpa using hwu 1
    have hw2 : w * b = 0 := by simpa using hwb 1
    have hv1 : v * d = 0 := by simpa using hvd 1
    rw [e2, hwu, hwb, hwd', hbQ'', hvu, hw1, hw2, hv1, hwd]
    rw [← hsum]
    abel

/-- A clean element pushed through a non-unital ring map `φ` becomes clean in the corner at
`φ 1`, which is then glued to a unit of the complementary corner (`clean_of_triangular`). -/
theorem clean_of_hom_triangular {M : Type*} [Ring M] (φ : M →ₙ+* R) {a : M}
    (ha : ∃ e u : M, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u) {x w : R}
    (hlow : (1 - φ 1) * x * φ 1 = 0) (hcorner : φ 1 * x * φ 1 = φ a)
    (hQw : φ 1 * w = 0) (hwQ : w * φ 1 = 0)
    (hdw : (1 - φ 1) * x * (1 - φ 1) * w = 1 - φ 1)
    (hwd : w * ((1 - φ 1) * x * (1 - φ 1)) = 1 - φ 1) :
    ∃ e U : R, IsIdempotentElem e ∧ IsUnit U ∧ x = e + U := by
  obtain ⟨e, u, he, ⟨U, rfl⟩, rfl⟩ := ha
  have hl : ∀ y, φ 1 * φ y = φ y := fun y => by rw [← map_mul, one_mul]
  have hr : ∀ y, φ y * φ 1 = φ y := fun y => by rw [← map_mul, mul_one]
  refine clean_of_triangular (u := φ U) (v := φ ↑U⁻¹) (hl 1) ?_ (hl _) (hr _) (hl _) (hr _)
    ?_ ?_ hQw hwQ hlow (by rw [hcorner, map_add]) hdw hwd
  · change φ e * φ e = φ e
    rw [← map_mul, he.eq]
  · rw [← map_mul, Units.mul_inv]
  · rw [← map_mul, Units.inv_mul]

/-- `x` is clean iff `1 − x` is. -/
theorem clean_of_one_sub {x : R} (h : ∃ e U : R, IsIdempotentElem e ∧ IsUnit U ∧ 1 - x = e + U) :
    ∃ e U : R, IsIdempotentElem e ∧ IsUnit U ∧ x = e + U := by
  obtain ⟨e, U, he, hU, hx⟩ := h
  refine ⟨1 - e, -U, he.one_sub, hU.neg, ?_⟩
  have : x = 1 - (1 - x) := by abel
  rw [this, hx]; abel

/-- A central unit `z` times the complementary idempotent `1 − P` is a unit of the corner
`(1−P)R(1−P)`, with inverse `z⁻¹ (1 − P)`, orthogonal to `P`. -/
theorem corner_unit {P z z' : R} (hP : P * P = P) (hz : ∀ y, z * y = y * z)
    (hz' : ∀ y, z' * y = y * z') (hzz' : z * z' = 1) (hz'z : z' * z = 1) :
    z * (1 - P) * (z' * (1 - P)) = 1 - P ∧ z' * (1 - P) * (z * (1 - P)) = 1 - P ∧
      P * (z' * (1 - P)) = 0 ∧ z' * (1 - P) * P = 0 := by
  have hPP : (1 - P) * (1 - P) = 1 - P := SterS.one_sub_mul_one_sub hP
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (1 - P), ← hz' (1 - P), mul_assoc, ← mul_assoc z, hzz', one_mul,
      hPP]
  · rw [mul_assoc, ← mul_assoc (1 - P), ← hz (1 - P), mul_assoc, ← mul_assoc z', hz'z, one_mul,
      hPP]
  · rw [← mul_assoc, ← hz' P, mul_assoc, hP1, mul_zero]
  · rw [mul_assoc, h1P, mul_zero]

end Gluing


/-! ### The `ψ(A)`-scalar branch in `M_m(S(F, F))` -/

section Scalar

open SterS

variable {F : Type u} [Field F]

/-- `M_h(F)` inside `S(F, F)` as the top-left block: a non-unital ring map. -/
noncomputable def iota (h : ℕ) : Matrix (Fin h) (Fin h) F →ₙ+* ↥(SterS.sub F F) where
  toFun M := ⟨block h M, mem_sub_self_iff.2 (isToeplitzTail_of_rowsVanish (rowsVanish_block h M))⟩
  map_mul' M N := Subtype.ext (block_mul M N).symm
  map_zero' := Subtype.ext (block_zero h)
  map_add' M N := Subtype.ext (block_add M N)

theorem coe_iota (h : ℕ) (M : Matrix (Fin h) (Fin h) F) :
    ((iota h M : ↥(SterS.sub F F)) : E F) = block h M := rfl

/-- The scalar `c·1 ∈ S(F, F)`. -/
noncomputable def sc (c : F) : ↥(SterS.sub F F) :=
  ⟨diag c, mem_sub_self_iff.2 ⟨0, fun i j _ => by
    rw [entry_diag, entry_diag]
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.succ_injective h'))]⟩⟩

theorem coe_sc (c : F) : ((sc c : ↥(SterS.sub F F)) : E F) = diag c := rfl

theorem diag_central (c : F) (f : E F) : diag c * f = f * diag c :=
  diag_mul_comm (fun b => mul_comm c b) f

theorem sc_central (c : F) (y : ↥(SterS.sub F F)) : sc c * y = y * sc c :=
  Subtype.ext (diag_central c y)

theorem sc_mul (c c' : F) : sc c * sc c' = sc (c * c') :=
  Subtype.ext (map_mul (diagHom : F →+* E F) c c').symm

theorem sc_one : sc (1 : F) = 1 := Subtype.ext (map_one (diagHom : F →+* E F))

/-- **Šter's `ψ(A)`-scalar step** (the first half of the proof of his Theorem 6.2, p. 33, for
`R = F`), in the case the scalar is a nonzero `λ ∈ F`: if every entry of `A − λ·1` has its rows
vanish from some point on, `A` is clean in `M_m(S(F, F))`.  Cutting with `e = Σ_{i<h} e_ii`,
`diag(e, …, e)` makes `A` block upper triangular, with `e`-corner the image of a matrix over
`M_h(F)` (clean, Han–Nicholson) and `(1 − e)`-corner `λ(1 − e)`, a unit. -/
theorem clean_of_rowsVanish_sub_scalar {m : ℕ} (hm : 0 < m) {lam : F} (hlam : lam ≠ 0)
    (A : Matrix (Fin m) (Fin m) ↥(SterS.sub F F))
    (hA : ∀ i j, ∃ h, SterS.RowsVanish h ((A i j : E F) - diag (if i = j then lam else 0))) :
    ∃ e U, IsIdempotentElem e ∧ IsUnit U ∧ A = e + U := by
  classical
  choose H hH using hA
  obtain ⟨h, hh⟩ : ∃ h, h = (Finset.univ.sup fun p : Fin m × Fin m => H p.1 p.2) + 1 := ⟨_, rfl⟩
  have hRV : ∀ i j, SterS.RowsVanish h ((A i j : E F) - diag (if i = j then lam else 0)) :=
    fun i j => (hH i j).mono (by
      have := Finset.le_sup (f := fun p : Fin m × Fin m => H p.1 p.2) (Finset.mem_univ (i, j))
      simp only at this
      omega)
  have hpos : 0 < h := by omega
  have hclean : IsClean (Matrix (Fin m) (Fin m) (Matrix (Fin h) (Fin h) F)) :=
    IsClean.matrix (IsClean.matrix isClean_of_isLocalRing h hpos) m hm
  set eh : ↥(SterS.sub F F) := iota h 1 with heh
  have hφ1 : matMap (m := Fin m) (iota (F := F) h) 1 = Matrix.diagonal fun _ => eh := matMap_one _
  have hφ1' : 1 - matMap (m := Fin m) (iota (F := F) h) 1 = Matrix.diagonal fun _ => 1 - eh := by
    rw [hφ1, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  have heh2 : eh * eh = eh := by rw [heh, ← map_mul, one_mul]
  obtain ⟨hdw0, hwd0, hQw0, hwQ0⟩ := corner_unit heh2 (sc_central lam) (sc_central lam⁻¹)
    (by rw [sc_mul, mul_inv_cancel₀ hlam, sc_one]) (by rw [sc_mul, inv_mul_cancel₀ hlam, sc_one])
  have hd : (1 - matMap (m := Fin m) (iota (F := F) h) 1) * A *
      (1 - matMap (m := Fin m) (iota (F := F) h) 1) =
      Matrix.diagonal fun _ => sc lam * (1 - eh) := by
    rw [hφ1']
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
    have := lowRight_eq (hRV i j)
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl] at this ⊢
      exact Subtype.ext this
    · rw [ite_eq_right hij] at this ⊢
      have h0 : diag (0 : F) = 0 := map_zero (diagHom : F →+* E F)
      rw [h0, zero_mul] at this
      exact Subtype.ext this
  refine clean_of_hom_triangular (matMap (m := Fin m) (iota (F := F) h)) (hclean
    (Matrix.of fun i j => Matrix.of fun a b => entry (A i j : E F) a b))
    (w := Matrix.diagonal fun _ => sc lam⁻¹ * (1 - eh)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hφ1', hφ1]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
    apply Subtype.ext
    change (1 - block h 1) * (A i j : E F) * block h 1 = 0
    exact low_eq_zero (hRV i j)
  · rw [hφ1]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    apply Subtype.ext
    exact block_one_mul_mul_block_one h (A i j : E F)
  · rw [hφ1, Matrix.diagonal_mul_diagonal]
    simp only [hQw0, Matrix.diagonal_zero]
  · rw [hφ1, Matrix.diagonal_mul_diagonal]
    simp only [hwQ0, Matrix.diagonal_zero]
  · rw [hd, hφ1', Matrix.diagonal_mul_diagonal]
    simp only [hdw0]
  · rw [hd, hφ1', Matrix.diagonal_mul_diagonal]
    simp only [hwd0]

/-- **`ψ(A)` is a scalar matrix**, stated without the symbol map `ψ : S(F,F) ↠ F((X))`: since `ψ`
is surjective with kernel `I = {a | the rows of a vanish from some point on}` (Šter 2014, §4,
p. 23), `ψ(A) = ψ(c)·1` for some `c` iff every entry of `A − c·1` lies in `I`. -/
def PsiScalar {k : ℕ} (A : Matrix (Fin k) (Fin k) ↥(SterS.sub F F)) : Prop :=
  ∃ c : ↥(SterS.sub F F), ∀ i j, ∃ h,
    SterS.RowsVanish h (((A i j - if i = j then c else 0 : ↥(SterS.sub F F))) : E F)

/-- **Šter's Theorem 5.4 for `R = F`** — the one open step of `P_52_R_67`.

> J. Šter, *The clean property is not a Morita invariant*, Journal of Algebra **420** (2014),
> 15–38, Theorem 5.4, p. 29: *Let `k ≥ 1`.  If the ring `R` is clean and separative then every
> `A ∈ M_k(S)`, with `ψ(A)` a non-scalar matrix, is clean in `M_k(S)`.*

Here `S = S(F, F)` (Bergman's ring; `R = F` is a field, so clean, and separative because
`K₀(F) = ℤ`).  Proved in `DartLean/Slop/EventuallyToeplitz/Main.lean` (`SterT54.isCleanElem_of_not_scalar`);
here only the translation of `PsiScalar` into "`ψ(A)` is a scalar matrix" (via `SterS.symbol`'s
surjectivity and kernel). -/
theorem ster_theorem_5_4 {k : ℕ} (A : Matrix (Fin k) (Fin k) ↥(SterS.sub F F))
    (hA : ¬ PsiScalar A) : ∃ e U, IsIdempotentElem e ∧ IsUnit U ∧ A = e + U := by
  refine SterT54.isCleanElem_of_not_scalar k A fun φ hφ => hA ?_
  obtain ⟨c, rfl⟩ := SterS.symbol_surjective (A := F) (F := F) φ
  refine ⟨c, fun i j => (SterS.symbol_eq_zero_iff _).1 ?_⟩
  have h := congrFun (congrFun hφ i) j
  rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at h
  rw [map_sub, h, apply_ite (SterS.symbol F F), map_zero, sub_self]

end Scalar

/-! ### Back in `R_67 = T + F` -/

section Ring67

open SterS

variable {prm : R_67.Param.{u}}

theorem cF_central (lam : F_67 prm) (y : R_70F prm) : R_67.cF prm lam * y = y * R_67.cF prm lam :=
  Subtype.ext (diag_central lam (y : E (F_67 prm)))

theorem kappa_central (lam : F_67 prm) (f : E (R_70F prm)) :
    R_67.kappa prm lam * f = f * R_67.kappa prm lam := by
  rw [R_67.kappa_eq]
  exact diag_mul_comm (cF_central lam) f

/-- `M_m(R₇₀)` inside `R_67` as the top-left block: a non-unital ring map. -/
noncomputable def beta (m : ℕ) : Matrix (Fin m) (Fin m) (R_70F prm) →ₙ+* ↥(R_67.sub prm) where
  toFun M := ⟨block m M, ⟨0, block m M, finEntries_block M, by rw [map_zero, zero_add]⟩⟩
  map_mul' M N := Subtype.ext (block_mul M N).symm
  map_zero' := Subtype.ext (block_zero m)
  map_add' M N := Subtype.ext (block_add M N)

/-- The scalar `κ(λ)`, as an element of `R_67`. -/
noncomputable def kap (lam : F_67 prm) : ↥(R_67.sub prm) :=
  ⟨R_67.kappa prm lam, ⟨lam, 0, finEntries_zero, (add_zero _).symm⟩⟩

theorem kap_central (lam : F_67 prm) (y : ↥(R_67.sub prm)) : kap lam * y = y * kap lam :=
  Subtype.ext (kappa_central lam (y : E (R_70F prm)))

theorem kap_mul (a b : F_67 prm) : kap a * kap b = kap (a * b) :=
  Subtype.ext (map_mul (R_67.kappa prm) a b).symm

theorem kap_one : kap (1 : F_67 prm) = 1 := Subtype.ext (map_one (R_67.kappa prm))

/-- **The cell for `λ ≠ 0`.**  `x = κ(λ) + block n N₀`; with `m = n + 1`, `x` is block diagonal
for `P = block m 1`, with `P x P = block m A` and `(1 − P) x (1 − P) = κ(λ)(1 − P)`.  `A` is clean
in `M_m(R₇₀)`: by Theorem 5.4 if `ψ(A)` is not scalar, and otherwise the padding row forces the
scalar to be `λ` and `clean_of_rowsVanish_sub_scalar` applies. -/
theorem clean_of_ne_zero (x : ↥(R_67.sub prm)) {lam : F_67 prm} (hlam : lam ≠ 0)
    {N : E (R_70F prm)} (hN : FinEntries N) (hx : (x : E (R_70F prm)) = R_67.kappa prm lam + N) :
    ∃ e U, IsIdempotentElem e ∧ IsUnit U ∧ x = e + U := by
  obtain ⟨n, N₀, -, rfl⟩ := exists_block_of_finEntries hN
  obtain ⟨m, hm⟩ : ∃ m, m = n + 1 := ⟨_, rfl⟩
  have hRVm : SterS.RowsVanish m ((x : E (R_70F prm)) - diag (R_67.cF prm lam)) := by
    rw [hx, R_67.kappa_eq, add_sub_cancel_left (G := E (R_70F prm))]
    exact (rowsVanish_block n N₀).mono (by omega)
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin m) (Fin m) (R_70F prm),
    A = Matrix.of fun i j : Fin m => entry (x : E (R_70F prm)) i j := ⟨_, rfl⟩
  have hAclean : ∃ e U, IsIdempotentElem e ∧ IsUnit U ∧ A = e + U := by
    by_cases hS : PsiScalar A
    · obtain ⟨c, hc⟩ := hS
      refine clean_of_rowsVanish_sub_scalar (by omega) hlam A fun i j => ?_
      -- the padding entry `A_{n,n} = λ` forces `c ≡ λ`
      obtain ⟨h₂, hh₂⟩ := hc ⟨n, by omega⟩ ⟨n, by omega⟩
      have hlast : (A ⟨n, by omega⟩ ⟨n, by omega⟩ : E (F_67 prm)) = diag lam := by
        rw [hAdef, Matrix.of_apply, hx, entry_add, R_67.kappa_eq, entry_diag, ite_eq_left rfl,
          entry_block, dite_eq_right (lt_irrefl n), add_zero]
        rfl
      rw [ite_eq_left rfl] at hh₂
      change SterS.RowsVanish h₂ ((A _ _ : E (F_67 prm)) - (c : E (F_67 prm))) at hh₂
      rw [hlast] at hh₂
      obtain ⟨h₁, hh₁⟩ := hc i j
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl] at hh₁ ⊢
        change SterS.RowsVanish h₁ ((A i i : E (F_67 prm)) - (c : E (F_67 prm))) at hh₁
        refine ⟨max h₁ h₂, ?_⟩
        have := hh₁.add hh₂.neg
        rwa [show (A i i : E (F_67 prm)) - (c : E (F_67 prm)) + -(diag lam - (c : E (F_67 prm)))
          = (A i i : E (F_67 prm)) - diag lam by abel] at this
      · rw [ite_eq_right hij, sub_zero] at hh₁
        rw [ite_eq_right hij, show diag (0 : F_67 prm) = 0 from map_zero (diagHom : F_67 prm →+* _),
          sub_zero (G := E (F_67 prm))]
        exact ⟨h₁, hh₁⟩
    · exact ster_theorem_5_4 A hS
  have hP : beta (prm := prm) m 1 * beta (prm := prm) m 1 = beta (prm := prm) m 1 := by
    rw [← map_mul, one_mul]
  obtain ⟨hdw0, hwd0, hQw0, hwQ0⟩ := corner_unit hP (kap_central lam) (kap_central lam⁻¹)
    (by rw [kap_mul, mul_inv_cancel₀ hlam, kap_one]) (by rw [kap_mul, inv_mul_cancel₀ hlam, kap_one])
  have hd : (1 - beta (prm := prm) m 1) * x * (1 - beta (prm := prm) m 1) =
      kap lam * (1 - beta (prm := prm) m 1) := by
    apply Subtype.ext
    change (1 - block m 1) * (x : E (R_70F prm)) * (1 - block m 1)
      = diag (R_67.cF prm lam) * (1 - block m 1)
    exact lowRight_eq hRVm
  refine clean_of_hom_triangular (beta (prm := prm) m) hAclean
    (w := kap lam⁻¹ * (1 - beta (prm := prm) m 1)) ?_ ?_
    hQw0 hwQ0 (by rw [hd]; exact hdw0) (by rw [hd]; exact hwd0)
  · apply Subtype.ext
    change (1 - block m 1) * (x : E (R_70F prm)) * block m 1 = 0
    exact low_eq_zero hRVm
  · apply Subtype.ext
    rw [hAdef]
    exact block_one_mul_mul_block_one m (x : E (R_70F prm))

end Ring67

end R_67.P52

/-- **`PROP_000052` ("clean") for `RING_000067`.** -/
@[dart_ring_property]
theorem P_52_R_67 (prm : R_67.Param.{u}) : P_52 (R_67 prm) := by
  change ∀ x : ↥(R_67.sub prm), ∃ e u : ↥(R_67.sub prm), IsIdempotentElem e ∧ IsUnit u ∧ x = e + u
  intro x
  obtain ⟨lam, N, hN, hx⟩ := x.property
  by_cases hlam : lam = 0
  · refine R_67.P52.clean_of_one_sub (R_67.P52.clean_of_ne_zero (1 - x) one_ne_zero hN.neg ?_)
    change 1 - (x : SterS.E (R_70F prm)) = _
    rw [hx, hlam, map_zero, zero_add, map_one]
    abel
  · exact R_67.P52.clean_of_ne_zero x hlam hN hx

end DartLean
