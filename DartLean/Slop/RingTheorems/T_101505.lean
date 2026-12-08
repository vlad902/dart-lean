module

public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingProperties.P_26.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101505` — left FI-injective ∧ IC ∧ lift/rad ⟹ UGP on the right

No published source for the implication is known.
The ingredients are standard: the left singular ideal of a left P-injective ring lies in `J(R)`
(Nicholson–Yousif, *Principally injective rings*, J. Algebra 174 (1995), Thm 2.1), and the IC
cancellation step is the one behind Khurana–Lam, *Rings with internal cancellation*,
J. Algebra 284 (2005), Prop. 5.2(2).

Let `a R = b R`, `a = b v`, `b = a w`; write `π : R → R ⧸ J(R)`.
1. Take left ideals `K`, `L` maximal disjoint from `R b`, `R a`.  Left FI applied to the
   projections of `R b ⊕ K`, `R a ⊕ L` gives `c`, `d` with `b c = b`, `K c = 0`, `a d = a`,
   `L d = 0`.  An element killing `R b ⊕ K` (an essential left ideal) lies in `J(R)`, so
   `b x = b y ⟹ π c π x = π c π y` (and likewise for `a`, `d`).  In particular `π c`, `π d` are
   idempotent; lift/rad lifts them to idempotents `E`, `F`.
2. `X = E v F`, `Y = F w E` satisfy `π (X Y) = π E`, `π (Y X) = π F`.  Then
   `Z = X Y + (1 - E)` is a unit commuting with `E`, `W = Y X + (1 - F)` a unit commuting with
   `F`, and `X' = Y Z⁻¹ = W⁻¹ Y` satisfies `X X' = E`, `X' X = F`.  So right multiplication by `X`
   is an isomorphism `R E ≅ R F` of left ideals.
3. IC applied to `R = R E ⊕ R (1 - E) = R F ⊕ R (1 - F)` gives `R (1 - E) ≅ R (1 - F)`, i.e.
   `k ∈ (1 - E) R (1 - F)`, `l ∈ (1 - F) R (1 - E)` with `k l = 1 - E`, `l k = 1 - F`.  Then
   `u = X + k` is a unit with inverse `X' + l`.
4. `π (c (u - v)) = π c π v π d - π c π v = 0`, so `u' = u - c (u - v)` is a unit
   (`π u' = π u`), and `b u' = b u - b (u - v) = b v = a`.
-/

namespace FIICLiftUGP

variable {R : Type u} [Ring R]

local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-- Two elements acting identically on the cyclic generator `b` agree after multiplying by the
cyclic FI projection `c` and passing to the radical quotient. -/
theorem mk_mul_eq (hpi : P_95.left R) {b c x y : R} {K : Ideal R}
    (hK : Maximal (fun L : Ideal R => Disjoint (Ideal.span {b}) L) K)
    (hbc : b * c = b) (hcK : ∀ k ∈ K, k * c = 0) (hxy : b * x = b * y) :
    π c * π x = π c * π y := by
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  refine mem_jacobson_of_kills hpi hK ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [mul_assoc r, mul_sub, ← mul_assoc b, ← mul_assoc b, hbc, hxy, sub_self, mul_zero]
  · intro k hk
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hcK k hk, zero_mul, zero_mul, sub_self]

/-- An `R`-linear map out of the kernel of right multiplication by `E` (which is `R (1 - E)` when
`(1 - E) E = 0`) is right multiplication by the image of `1 - E`. -/
theorem ker_map_apply {E F : R} {G : Type*}
    [FunLike G (LinearMap.ker (LinearMap.mulRight R E)) (LinearMap.ker (LinearMap.mulRight R F))]
    [LinearMapClass G R _ _] (ψ : G) (m : R) (hm : m * E = 0) (h1 : (1 - E) * E = 0) :
    (ψ ⟨m, LinearMap.mem_ker.2 hm⟩ : R) = m * ψ ⟨1 - E, LinearMap.mem_ker.2 h1⟩ := by
  have : (⟨m, LinearMap.mem_ker.2 hm⟩ : LinearMap.ker (LinearMap.mulRight R E)) =
      m • ⟨1 - E, LinearMap.mem_ker.2 h1⟩ := by
    apply Subtype.ext
    change m = m * (1 - E)
    rw [mul_sub, mul_one, hm, sub_zero]
  rw [this, map_smul]
  rfl

/-- Right multiplication by an idempotent, as an idempotent left-linear endomorphism. -/
theorem isIdempotentElem_mulRight {E : R} (hE : IsIdempotentElem E) :
    IsIdempotentElem (LinearMap.mulRight R E : Module.End R R) := by
  change LinearMap.mulRight R E * LinearMap.mulRight R E = LinearMap.mulRight R E
  ext
  simp [hE.eq]

/-- **Left FI-injective ∧ IC ∧ lift/rad ⟹ UGP on the right.** -/
theorem p157_right (hfi : P_108.left R) (hic : P158.IC R) (hlift : P_26 R) :
    P_157.right R := by
  refine FIAbelianUGP.exists_of_rightIdeal_eq fun a b ⟨v, hv⟩ ⟨w, hw⟩ => ?_
  have hpi := T_160 hfi
  obtain ⟨K, c, hK, hcK, hbc⟩ := FIAbelianUGP.exists_setup hfi b
  obtain ⟨L, d, hL, hdL, had⟩ := FIAbelianUGP.exists_setup hfi a
  have hπ (x y : R) (h : b * x = b * y) : π c * π x = π c * π y :=
    mk_mul_eq hpi hK hbc hcK h
  have hπ' (x y : R) (h : a * x = a * y) : π d * π x = π d * π y :=
    mk_mul_eq hpi hL had hdL h
  have hcc : π c * π c = π c := by
    simpa using hπ c 1 (by rw [hbc, mul_one])
  have hdd : π d * π d = π d := by
    simpa using hπ' d 1 (by rw [had, mul_one])
  -- Step 1: idempotent lifts.
  obtain ⟨E, hE, hEc⟩ := hlift (π c) hcc
  obtain ⟨F, hF, hFd⟩ := hlift (π d) hdd
  -- Step 2: `X = E v F` is an isomorphism `R E ≅ R F` with inverse `X'`.
  set X := E * v * F with hX
  set Y := F * w * E with hY
  have hEX : E * X = X := by simp only [hX, ← mul_assoc, hE.eq]
  have hXF : X * F = X := by simp only [hX, mul_assoc, hF.eq]
  have hFY : F * Y = Y := by simp only [hY, ← mul_assoc, hF.eq]
  have hYE : Y * E = Y := by simp only [hY, mul_assoc, hE.eq]
  have hXY : π (X * Y) = π E := by
    have key : π c * π (v * d * w * c) = π c * π 1 :=
      hπ _ _ (by simp only [← mul_assoc]; rw [← hv, had, ← hw, hbc, mul_one])
    simp only [map_mul, map_one, mul_one] at key
    simp only [hX, hY, map_mul, hEc, hFd]
    rw [show π c * π v * π d * (π d * π w * π c) = π c * π v * (π d * π d) * π w * π c by
      simp only [mul_assoc], hdd]
    simpa only [mul_assoc] using key
  have hYX : π (Y * X) = π F := by
    have key : π d * π (w * c * v * d) = π d * π 1 :=
      hπ' _ _ (by simp only [← mul_assoc]; rw [← hw, hbc, ← hv, had, mul_one])
    simp only [map_mul, map_one, mul_one] at key
    simp only [hX, hY, map_mul, hEc, hFd]
    rw [show π d * π w * π c * (π c * π v * π d) = π d * π w * (π c * π c) * π v * π d by
      simp only [mul_assoc], hcc]
    simpa only [mul_assoc] using key
  set Z := X * Y + (1 - E) with hZ
  have hZu : IsUnit Z := isUnit_of_isUnit_quotient_jacobson R (by
    rw [hZ, map_add, map_sub, map_one, hXY, add_sub_cancel]; exact isUnit_one)
  obtain ⟨zi, hZzi, hziZ⟩ : ∃ zi, Z * zi = 1 ∧ zi * Z = 1 :=
    ⟨↑hZu.unit⁻¹, hZu.mul_val_inv, hZu.val_inv_mul⟩
  have hEZ : E * Z = X * Y := by
    rw [hZ, mul_add, mul_sub, mul_one, hE.eq, sub_self, add_zero, ← mul_assoc, hEX]
  have hZE : Z * E = X * Y := by
    rw [hZ, add_mul, sub_mul, one_mul, hE.eq, sub_self, add_zero, mul_assoc, hYE]
  set W := Y * X + (1 - F) with hW
  have hWu : IsUnit W := isUnit_of_isUnit_quotient_jacobson R (by
    rw [hW, map_add, map_sub, map_one, hYX, add_sub_cancel]; exact isUnit_one)
  obtain ⟨wi, hWwi, hwiW⟩ : ∃ wi, W * wi = 1 ∧ wi * W = 1 :=
    ⟨↑hWu.unit⁻¹, hWu.mul_val_inv, hWu.val_inv_mul⟩
  have hWF : W * F = Y * X := by
    rw [hW, add_mul, sub_mul, one_mul, hF.eq, sub_self, add_zero, mul_assoc, hXF]
  set X' := Y * zi with hX'
  have hXX' : X * X' = E := by
    rw [hX', ← mul_assoc, ← hEZ, mul_assoc, hZzi, mul_one]
  have hX'E : X' * E = X' := by
    have : zi * E = E * zi := by
      calc zi * E = zi * (E * (Z * zi)) := by rw [hZzi, mul_one]
        _ = zi * (Z * E) * zi := by rw [← mul_assoc E, hEZ, ← hZE]; simp only [mul_assoc]
        _ = E * zi := by rw [← mul_assoc, hziZ, one_mul]
    rw [hX', mul_assoc, this, ← mul_assoc, hYE]
  have hX'X : X' * X = F := by
    have h1 : wi * Y * X = F := by rw [mul_assoc, ← hWF, ← mul_assoc, hwiW, one_mul]
    have h2 : wi * Y = X' := by
      calc wi * Y = wi * Y * E := by rw [mul_assoc, hYE]
        _ = wi * Y * X * X' := by rw [mul_assoc (wi * Y), hXX']
        _ = X' := by rw [h1, hX', ← mul_assoc, hFY]
    rw [← h2, h1]
  have hFX' : F * X' = X' := by rw [hX', ← mul_assoc, hFY]
  -- Step 3: internal cancellation.
  set pE : Module.End R R := LinearMap.mulRight R E
  set pF : Module.End R R := LinearMap.mulRight R F
  have hcE := LinearMap.IsIdempotentElem.isCompl (isIdempotentElem_mulRight hE)
  have hcF := LinearMap.IsIdempotentElem.isCompl (isIdempotentElem_mulRight hF)
  have hmemF : ∀ y : R, y * X ∈ LinearMap.range pF := fun y =>
    ⟨y * X, by simp [pF, mul_assoc, hXF]⟩
  have hmemE : ∀ y : R, y * X' ∈ LinearMap.range pE := fun y =>
    ⟨y * X', by simp [pE, mul_assoc, hX'E]⟩
  have hfix : ∀ (G : R), IsIdempotentElem G → ∀ y ∈ LinearMap.range (LinearMap.mulRight R G),
      y * G = y := by
    rintro G hG _ ⟨x, rfl⟩
    simp [mul_assoc, hG.eq]
  let iso : LinearMap.range pE ≃ₗ[R] LinearMap.range pF :=
    LinearEquiv.ofLinearMap ((LinearMap.mulRight R X).restrict fun y _ => hmemF y)
      ((LinearMap.mulRight R X').restrict fun y _ => hmemE y)
      (LinearMap.ext fun y => Subtype.ext (by
        change (y : R) * X' * X = y
        rw [mul_assoc, hX'X, hfix F hF _ y.property]))
      (LinearMap.ext fun y => Subtype.ext (by
        change (y : R) * X * X' = y
        rw [mul_assoc, hXX', hfix E hE _ y.property]))
  obtain ⟨ψ⟩ := hic _ _ _ _ hcE hcF ⟨iso⟩
  have h1E : (1 - E) * E = 0 := by simp [sub_mul, hE.eq]
  have h1F : (1 - F) * F = 0 := by simp [sub_mul, hF.eq]
  set k : R := (ψ ⟨1 - E, LinearMap.mem_ker.2 h1E⟩).val with hk
  set l : R := (ψ.symm ⟨1 - F, LinearMap.mem_ker.2 h1F⟩).val with hl
  have hkF : k * F = 0 := LinearMap.mem_ker.1 (ψ _).property
  have hlE : l * E = 0 := LinearMap.mem_ker.1 (ψ.symm _).property
  have hkk : (1 - E) * k = k :=
    (ker_map_apply ψ (1 - E) h1E h1E).symm
  have hll : (1 - F) * l = l :=
    (ker_map_apply ψ.symm (1 - F) h1F h1F).symm
  have hkl : k * l = 1 - E := by
    have h' : (⟨k, LinearMap.mem_ker.2 hkF⟩ : LinearMap.ker pF) =
        ψ ⟨1 - E, LinearMap.mem_ker.2 h1E⟩ := rfl
    have := ker_map_apply ψ.symm k hkF h1F
    rw [h', LinearEquiv.symm_apply_apply] at this
    exact this.symm
  have hlk : l * k = 1 - F := by
    have h' : (⟨l, LinearMap.mem_ker.2 hlE⟩ : LinearMap.ker pE) =
        ψ.symm ⟨1 - F, LinearMap.mem_ker.2 h1F⟩ := rfl
    have := ker_map_apply ψ l hlE h1E
    rw [h', LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hEk : E * k = 0 := by
    rw [← hkk, ← mul_assoc, mul_sub, mul_one, hE.eq, sub_self, zero_mul]
  have hFl : F * l = 0 := by
    rw [← hll, ← mul_assoc, mul_sub, mul_one, hF.eq, sub_self, zero_mul]
  -- `u = X + k` is a unit with inverse `X' + l`.
  set u := X + k with hu
  have hXl : X * l = 0 := by rw [← hXF, mul_assoc, hFl, mul_zero]
  have hkX' : k * X' = 0 := by rw [← hFX', ← mul_assoc, hkF, zero_mul]
  have hX'k : X' * k = 0 := by rw [← hX'E, mul_assoc, hEk, mul_zero]
  have hlX : l * X = 0 := by rw [← hEX, ← mul_assoc, hlE, zero_mul]
  have huU : IsUnit u := ⟨⟨u, X' + l,
    by rw [hu, add_mul, mul_add, mul_add, hXX', hXl, hkX', hkl]; abel,
    by rw [hu, add_mul, mul_add, mul_add, hX'X, hX'k, hlX, hlk]; abel⟩, rfl⟩
  -- Step 4: correct `u` by a radical element so that it carries `b` to `a`.
  refine ⟨u - c * (u - v), isUnit_of_isUnit_quotient_jacobson R ?_, ?_⟩
  · have hz : π (c * (u - v)) = 0 := by
      have hvd : π c * π (v * d) = π c * π v :=
        hπ _ _ (by rw [← mul_assoc, ← hv, had])
      have hck : π c * π k = 0 := by rw [← hEc, ← map_mul, hEk, map_zero]
      rw [map_mul, hu, map_sub, map_add, mul_sub, mul_add, hck, add_zero, hX, map_mul,
        map_mul, hEc, hFd, ← mul_assoc, ← mul_assoc, hcc, mul_assoc, ← map_mul, hvd, sub_self]
    rw [map_sub, hz, sub_zero]
    exact huU.map _
  · rw [mul_sub, ← mul_assoc, hbc, mul_sub, sub_sub_cancel, hv]

end FIICLiftUGP

variable {R : Type u} [Ring R]

/-- **T_101505** (side codes `2:108 ∧ 0:158 ∧ 0:26 ⟹ 3:157`): *left FI-injective ∧ IC ∧
lift/rad ⟹ UGP on the right.* -/
@[dart_ring_theorem]
theorem T_101505 : P_108.left R ∧ P_158 R ∧ P_26 R → P_157.right R :=
  fun ⟨hfi, hic, hlift⟩ => FIICLiftUGP.p157_right hfi hic hlift

/-- Mirror of `T_101505`: *right FI-injective ∧ IC ∧ lift/rad ⟹ UGP on the left.* -/
theorem T_101505_mirror : P_108.right R ∧ P_158 R ∧ P_26 R → P_157.left R :=
  fun ⟨hfi, hic, hlift⟩ => (RingProperty.left_iff_right_op R).mpr <|
    T_101505 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_iff_left_op R).mp hfi,
      (SymmetricRingProperty.symmetric_iff R P_158).mp hic,
      (SymmetricRingProperty.symmetric_iff R P_26).mp hlift⟩

end DartLean
