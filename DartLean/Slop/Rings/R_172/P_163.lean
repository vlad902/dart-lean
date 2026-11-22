module

public import DartLean.Slop.Rings.R_171.Properties
public import DartLean.Slop.RingRelations.RR_24

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000172` is involutive (`PROP_000163`)

`R_172 = End_S(M ⊕ S) ≅ f M₂(S) f` with `f = diag(e, 1)`, and the
conjugate transpose for the involution `*` of `S = R_171` (`e ↦ e`, `xᵢ ↔ yᵢ`, from
`P_163_R_171`) fixes `f`, so it restricts to the corner.

Formally, without passing through `M₂(S)`: an endomorphism `φ` of `M ⊕ S` (right `S`-modules) is
determined by its four entries `A = φ(e, 0)₁ ∈ eSe`, `C = φ(e, 0)₂ ∈ Se`, `B = φ(0, 1)₁ ∈ eS`,
`D = φ(0, 1)₂ ∈ S`, via `φ(m, t) = (A m + B t, C m + D t)` (`apply_fst`, `apply_snd`), and
multiplication is matrix multiplication of the entries.  The involution sends the entry matrix
`[A B; C D]` to `[A* C*; B* D*]` (`starE`); `e* = e` keeps the entries in the right corners. -/

namespace R_172.P163

open R_171 RR_24

variable (prm : R_171.Param.{u})

/-- The relation check for Bergman's involution (as in `P_163_R_171`). -/
theorem compat : ∀ ⦃a b : R_171.Free prm⦄, R_171.Rel prm a b →
    FreeAlgebraStar.revHom (R_171.Rel prm) R_171.swap a =
      FreeAlgebraStar.revHom (R_171.Rel prm) R_171.swap b := by
  rintro _ _ (_ | i | ⟨i, j, h⟩ | _)
  · simp only [map_mul, R_171.revHom_g, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (R_171.e_mul_e prm)
  · simp only [map_mul, map_one, R_171.revHom_g, ← MulOpposite.op_mul]
    have := R_171.y_mul_x prm i i
    simp only [ite_true] at this
    exact congrArg MulOpposite.op this
  · simp only [map_mul, map_zero, R_171.revHom_g, ← MulOpposite.op_mul]
    have := R_171.y_mul_x prm j i
    have h' : (if j = i then (1 : R_171 prm) else 0) = 0 := by simp [Ne.symm h]
    rw [h'] at this
    exact congrArg MulOpposite.op this
  · simp only [map_add, map_mul, map_one, R_171.revHom_g, ← MulOpposite.op_mul,
      ← MulOpposite.op_add]
    exact congrArg MulOpposite.op (R_171.x_mul_y_add prm)

/-- Bergman's involution of `S = R_171`. -/
noncomputable def st : R_171 prm → R_171 prm :=
  FreeAlgebraStar.starFun (R_171.Rel prm) R_171.swap (compat prm)

theorem st_add (a b : R_171 prm) : st prm (a + b) = st prm a + st prm b :=
  FreeAlgebraStar.starFun_add _ _ _ a b

theorem st_mul (a b : R_171 prm) : st prm (a * b) = st prm b * st prm a :=
  FreeAlgebraStar.starFun_mul _ _ _ a b

theorem st_st (a : R_171 prm) : st prm (st prm a) = a :=
  FreeAlgebraStar.starFun_involutive _ _ _ R_171.swap_involutive a

theorem st_e : st prm (R_171.e prm) = R_171.e prm :=
  FreeAlgebraStar.starFun_gen (R_171.Rel prm) R_171.swap (compat prm) Gen.e

/-- `e` as an element of `M`. -/
noncomputable def eM : R_172.M prm := ⟨R_171.e prm, R_172.e_mem_M prm⟩

/-- The four entries of `φ ∈ End_S(M ⊕ S)`. -/
noncomputable def A (φ : E prm) : R_171 prm := ((φ (eM prm, 0)).1 : R_171 prm)
noncomputable def C (φ : E prm) : R_171 prm := (φ (eM prm, 0)).2
noncomputable def B (φ : E prm) : R_171 prm := ((φ (0, 1)).1 : R_171 prm)
noncomputable def D (φ : E prm) : R_171 prm := (φ (0, 1)).2

theorem e_mul_of_mem {m : R_171 prm} (hm : m ∈ R_172.M prm) : R_171.e prm * m = m := by
  obtain ⟨s, rfl⟩ := (R_172.mem_M prm).1 hm
  rw [← mul_assoc, R_171.e_mul_e]

theorem decomp (m : R_172.M prm) (t : R_171 prm) :
    ((m, t) : R_172.M prm × R_171 prm) =
      MulOpposite.op (m : R_171 prm) • (eM prm, 0) + MulOpposite.op t • (0, 1) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (m : R_171 prm) = R_171.e prm * m + 0 * t
    rw [e_mul_of_mem prm m.property, zero_mul, add_zero]
  · change t = 0 * m + 1 * t
    rw [zero_mul, one_mul, zero_add]

theorem apply_mt (φ : E prm) (m : R_172.M prm) (t : R_171 prm) :
    φ (m, t) = MulOpposite.op (m : R_171 prm) • φ (eM prm, 0) + MulOpposite.op t • φ (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add, ← decomp]

theorem apply_fst (φ : E prm) (v : R_172.M prm × R_171 prm) :
    ((φ v).1 : R_171 prm) = A prm φ * v.1 + B prm φ * v.2 := by
  obtain ⟨m, t⟩ := v
  rw [apply_mt]
  rfl

theorem apply_snd (φ : E prm) (v : R_172.M prm × R_171 prm) :
    (φ v).2 = C prm φ * v.1 + D prm φ * v.2 := by
  obtain ⟨m, t⟩ := v
  rw [apply_mt]
  rfl

theorem ext_ABCD {φ ψ : E prm} (hA : A prm φ = A prm ψ) (hB : B prm φ = B prm ψ)
    (hC : C prm φ = C prm ψ) (hD : D prm φ = D prm ψ) : φ = ψ := by
  refine LinearMap.ext fun v => Prod.ext (Subtype.ext ?_) ?_
  · rw [apply_fst, apply_fst, hA, hB]
  · rw [apply_snd, apply_snd, hC, hD]

theorem A_mul_e (φ : E prm) : A prm φ * R_171.e prm = A prm φ := by
  have h := apply_fst prm φ (eM prm, 0)
  rw [mul_zero, add_zero] at h
  exact h.symm

theorem C_mul_e (φ : E prm) : C prm φ * R_171.e prm = C prm φ := by
  have h := apply_snd prm φ (eM prm, 0)
  rw [mul_zero, add_zero] at h
  exact h.symm

theorem e_mul_A (φ : E prm) : R_171.e prm * A prm φ = A prm φ :=
  e_mul_of_mem prm (φ (eM prm, 0)).1.property

theorem e_mul_B (φ : E prm) : R_171.e prm * B prm φ = B prm φ :=
  e_mul_of_mem prm (φ (0, 1)).1.property

theorem A_mul (φ ψ : E prm) : A prm (φ * ψ) = A prm φ * A prm ψ + B prm φ * C prm ψ :=
  apply_fst prm φ (ψ (eM prm, 0))

theorem B_mul (φ ψ : E prm) : B prm (φ * ψ) = A prm φ * B prm ψ + B prm φ * D prm ψ :=
  apply_fst prm φ (ψ (0, 1))

theorem C_mul (φ ψ : E prm) : C prm (φ * ψ) = C prm φ * A prm ψ + D prm φ * C prm ψ :=
  apply_snd prm φ (ψ (eM prm, 0))

theorem D_mul (φ ψ : E prm) : D prm (φ * ψ) = C prm φ * B prm ψ + D prm φ * D prm ψ :=
  apply_snd prm φ (ψ (0, 1))

theorem A_add (φ ψ : E prm) : A prm (φ + ψ) = A prm φ + A prm ψ := rfl
theorem B_add (φ ψ : E prm) : B prm (φ + ψ) = B prm φ + B prm ψ := rfl
theorem C_add (φ ψ : E prm) : C prm (φ + ψ) = C prm φ + C prm ψ := rfl
theorem D_add (φ ψ : E prm) : D prm (φ + ψ) = D prm φ + D prm ψ := rfl

/-- The endomorphism with entry matrix `[a b; c d]` (`a, b ∈ eS`). -/
noncomputable def mk4 (a b c d : R_171 prm) (ha : R_171.e prm * a = a)
    (hb : R_171.e prm * b = b) : E prm where
  toFun v := (⟨a * v.1 + b * v.2, (R_172.mem_M prm).2 ⟨a * v.1 + b * v.2, by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ha, hb]⟩⟩, c * v.1 + d * v.2)
  map_add' v w := Prod.ext (Subtype.ext (by
      change a * ((v.1 : R_171 prm) + w.1) + b * (v.2 + w.2) =
        (a * v.1 + b * v.2) + (a * w.1 + b * w.2)
      noncomm_ring)) (by
      change c * ((v.1 : R_171 prm) + w.1) + d * (v.2 + w.2) =
        (c * v.1 + d * v.2) + (c * w.1 + d * w.2)
      noncomm_ring)
  map_smul' r v := Prod.ext (Subtype.ext (by
      change a * ((v.1 : R_171 prm) * r.unop) + b * (v.2 * r.unop) =
        (a * v.1 + b * v.2) * r.unop
      noncomm_ring)) (by
      change c * ((v.1 : R_171 prm) * r.unop) + d * (v.2 * r.unop) =
        (c * v.1 + d * v.2) * r.unop
      noncomm_ring)

theorem st_A_mul_e (φ : E prm) : st prm (A prm φ) * R_171.e prm = st prm (A prm φ) := by
  conv_lhs => rw [← st_e prm, ← st_mul, e_mul_A]

theorem e_mul_st_A (φ : E prm) : R_171.e prm * st prm (A prm φ) = st prm (A prm φ) := by
  conv_lhs => rw [← st_e prm, ← st_mul, A_mul_e]

theorem e_mul_st_C (φ : E prm) : R_171.e prm * st prm (C prm φ) = st prm (C prm φ) := by
  conv_lhs => rw [← st_e prm, ← st_mul, C_mul_e]

theorem st_B_mul_e (φ : E prm) : st prm (B prm φ) * R_171.e prm = st prm (B prm φ) := by
  conv_lhs => rw [← st_e prm, ← st_mul, e_mul_B]

/-- The conjugate transpose: entry matrix `[A* C*; B* D*]`. -/
noncomputable def starE (φ : E prm) : E prm :=
  mk4 prm (st prm (A prm φ)) (st prm (C prm φ)) (st prm (B prm φ)) (st prm (D prm φ))
    (e_mul_st_A prm φ) (e_mul_st_C prm φ)

theorem A_starE (φ : E prm) : A prm (starE prm φ) = st prm (A prm φ) := by
  change st prm (A prm φ) * R_171.e prm + st prm (C prm φ) * 0 = _
  rw [mul_zero, add_zero, st_A_mul_e]

theorem B_starE (φ : E prm) : B prm (starE prm φ) = st prm (C prm φ) := by
  change st prm (A prm φ) * 0 + st prm (C prm φ) * 1 = _
  rw [mul_zero, zero_add, mul_one]

theorem C_starE (φ : E prm) : C prm (starE prm φ) = st prm (B prm φ) := by
  change st prm (B prm φ) * R_171.e prm + st prm (D prm φ) * 0 = _
  rw [mul_zero, add_zero, st_B_mul_e]

theorem D_starE (φ : E prm) : D prm (starE prm φ) = st prm (D prm φ) := by
  change st prm (B prm φ) * 0 + st prm (D prm φ) * 1 = _
  rw [mul_zero, zero_add, mul_one]

theorem starE_starE (φ : E prm) : starE prm (starE prm φ) = φ := ext_ABCD prm
  (by rw [A_starE, A_starE, st_st]) (by rw [B_starE, C_starE, st_st])
  (by rw [C_starE, B_starE, st_st]) (by rw [D_starE, D_starE, st_st])

theorem starE_mul (φ ψ : E prm) : starE prm (φ * ψ) = starE prm ψ * starE prm φ := ext_ABCD prm
  (by simp only [A_starE, B_starE, C_starE, A_mul, st_add, st_mul])
  (by simp only [A_starE, B_starE, D_starE, B_mul, C_mul, st_add, st_mul])
  (by simp only [A_starE, C_starE, D_starE, B_mul, C_mul, st_add, st_mul])
  (by simp only [B_starE, C_starE, D_starE, D_mul, st_add, st_mul])

theorem starE_add (φ ψ : E prm) : starE prm (φ + ψ) = starE prm φ + starE prm ψ := ext_ABCD prm
  (by simp only [A_starE, A_add, st_add]) (by simp only [B_starE, C_add, B_add, st_add])
  (by simp only [C_starE, B_add, C_add, st_add]) (by simp only [D_starE, D_add, st_add])

/-- **The involution of `R_172`.** -/
@[instance_reducible]
noncomputable def starRingE : StarRing (R_172 prm) where
  star := starE prm
  star_involutive := starE_starE prm
  star_mul := starE_mul prm
  star_add := starE_add prm

end R_172.P163

/-- **`RING_000172` is involutive** (`PROP_000163`): the conjugate transpose for Bergman's
involution of `R_171` (`R_172.P163.starRingE`). -/
@[dart_ring_property]
theorem P_163_R_172 (prm : R_172.Param.{u}) : P_163 (R_172 prm) :=
  ⟨R_172.P163.starRingE prm⟩

end DartLean
