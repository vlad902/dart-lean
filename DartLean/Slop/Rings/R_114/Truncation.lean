module

public import DartLean.Slop.Rings.R_114.Def

@[expose] public section

namespace DartLean

/-! # The degree-`≤ 2` truncation of `RING_000114`

`R_114 = 𝔽₂⟨a₀,a₁,a₂,b₀,b₁,b₂,c⟩ / I` has a *homogeneous* defining ideal (each listed relator is a
sum of homogeneous pieces, because `A` is spanned by the words of length `≥ 1`), so the quotient is
graded with `A⁴ = 0`.  The whole of `PROP_000032` and `PROP_000155` for this ring rests on a single
**lower bound**: the only relations in degree `2` are the five quadratic relators

`a₀b₀`, `a₀b₁+a₁b₀`, `a₀b₂+a₁b₁+a₂b₀`, `a₁b₂+a₂b₁`, `a₂b₂`,

i.e. the `3×3` matrix `(aᵢbⱼ)` is subject to exactly the *Hankel* relations "each antidiagonal
sums to `0`".

We get that bound from an explicit algebra `BB = 𝔽₂ ⊕ V ⊕ (V ⊗ V)` with `V = 𝔽₂⁷` and the
truncated product

`(l, x, q)·(l', x', q') = (l l', l x' + l' x, l q' + l' q + nut x x')`,

where `nut` is *any* bilinear map `V × V → V ⊗ V`; associativity holds for any such `nut`
(all triple products of augmentation elements vanish).  We choose `nut` to be the projection of
`x ⊗ y` along the five Hankel matrices: it is `x i * y j` off the `a⊗b` block, and on that block
it is the normal form obtained by subtracting the Hankel matrix that matches
`M₀₀, M₀₁, M₀₂, M₁₂, M₂₂`.  The five quadratic relators then die, and `nut` still separates the
four surviving `a⊗b` classes — in particular `a₀b₂ ↦ E₁₃ + E₂₃ ≠ 0`, which is all that
`PROP_000155` needs.

Indices: `0,1,2 = a₀,a₁,a₂`, `3,4,5 = b₀,b₁,b₂`, `6 = c`. -/

namespace R_114T

/-- The Hankel-normalised bilinear map `V × V → V ⊗ V`. -/
def nut (x y : Fin 7 → ZMod 2) (i j : Fin 7) : ZMod 2 :=
  if i = 0 ∧ (j = 3 ∨ j = 4 ∨ j = 5) then 0
  else if i = 1 ∧ j = 5 then 0
  else if i = 2 ∧ j = 5 then 0
  else if i = 1 ∧ j = 3 then x 1 * y 3 + x 0 * y 4
  else if i = 1 ∧ j = 4 then x 1 * y 4 + x 0 * y 5
  else if i = 2 ∧ j = 3 then x 2 * y 3 + x 0 * y 5
  else if i = 2 ∧ j = 4 then x 2 * y 4 + x 1 * y 5
  else x i * y j

theorem nut_comb_left (a b : ZMod 2) (x y z : Fin 7 → ZMod 2) (i j : Fin 7) :
    nut (fun k => a * x k + b * y k) z i j = a * nut x z i j + b * nut y z i j := by
  fin_cases i <;> fin_cases j <;> simp [nut] <;> ring

theorem nut_comb_right (a b : ZMod 2) (x y z : Fin 7 → ZMod 2) (i j : Fin 7) :
    nut z (fun k => a * x k + b * y k) i j = a * nut z x i j + b * nut z y i j := by
  fin_cases i <;> fin_cases j <;> simp [nut] <;> ring

theorem nut_smul_left (r : ZMod 2) (x y : Fin 7 → ZMod 2) (i j : Fin 7) :
    nut (r • x) y i j = r * nut x y i j := by
  fin_cases i <;> fin_cases j <;> simp [nut] <;> ring

theorem nut_smul_right (r : ZMod 2) (x y : Fin 7 → ZMod 2) (i j : Fin 7) :
    nut x (r • y) i j = r * nut x y i j := by
  fin_cases i <;> fin_cases j <;> simp [nut] <;> ring

theorem nut_zero_left (y : Fin 7 → ZMod 2) : nut 0 y = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [nut]

theorem nut_zero_right (x : Fin 7 → ZMod 2) : nut x 0 = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [nut]

/-- The truncated algebra `𝔽₂ ⊕ V ⊕ (V ⊗ V)`. -/
@[ext] structure BB where
  /-- The scalar (degree `0`) part. -/
  lam : ZMod 2
  /-- The degree-`1` part. -/
  lin : Fin 7 → ZMod 2
  /-- The degree-`2` part. -/
  qd : Fin 7 → Fin 7 → ZMod 2
  deriving DecidableEq

namespace BB

instance : Zero BB := ⟨⟨0, 0, 0⟩⟩
instance : One BB := ⟨⟨1, 0, 0⟩⟩
instance : Add BB := ⟨fun u v => ⟨u.lam + v.lam, u.lin + v.lin, u.qd + v.qd⟩⟩
instance : Neg BB := ⟨fun u => ⟨-u.lam, -u.lin, -u.qd⟩⟩
instance : SMul (ZMod 2) BB := ⟨fun c u => ⟨c * u.lam, c • u.lin, c • u.qd⟩⟩
instance : Mul BB := ⟨fun u v =>
  ⟨u.lam * v.lam,
   fun i => u.lam * v.lin i + v.lam * u.lin i,
   fun i j => u.lam * v.qd i j + v.lam * u.qd i j + nut u.lin v.lin i j⟩⟩

@[simp] theorem zero_lam : (0 : BB).lam = 0 := rfl
@[simp] theorem zero_lin : (0 : BB).lin = 0 := rfl
@[simp] theorem zero_qd : (0 : BB).qd = 0 := rfl
@[simp] theorem one_lam : (1 : BB).lam = 1 := rfl
@[simp] theorem one_lin : (1 : BB).lin = 0 := rfl
@[simp] theorem one_qd : (1 : BB).qd = 0 := rfl
@[simp] theorem add_lam (u v : BB) : (u + v).lam = u.lam + v.lam := rfl
@[simp] theorem add_lin (u v : BB) : (u + v).lin = u.lin + v.lin := rfl
@[simp] theorem add_qd (u v : BB) : (u + v).qd = u.qd + v.qd := rfl
@[simp] theorem neg_lam (u : BB) : (-u).lam = -u.lam := rfl
@[simp] theorem neg_lin (u : BB) : (-u).lin = -u.lin := rfl
@[simp] theorem neg_qd (u : BB) : (-u).qd = -u.qd := rfl
@[simp] theorem smul_lam (c : ZMod 2) (u : BB) : (c • u).lam = c * u.lam := rfl
@[simp] theorem smul_lin (c : ZMod 2) (u : BB) : (c • u).lin = c • u.lin := rfl
@[simp] theorem smul_qd (c : ZMod 2) (u : BB) : (c • u).qd = c • u.qd := rfl
@[simp] theorem mul_lam (u v : BB) : (u * v).lam = u.lam * v.lam := rfl
@[simp] theorem mul_lin (u v : BB) :
    (u * v).lin = fun i => u.lam * v.lin i + v.lam * u.lin i := rfl
@[simp] theorem mul_qd (u v : BB) :
    (u * v).qd = fun i j => u.lam * v.qd i j + v.lam * u.qd i j + nut u.lin v.lin i j := rfl

instance : AddCommGroup BB where
  add_assoc _ _ _ := by ext : 1 <;> simp <;> ring
  zero_add _ := by ext : 1 <;> simp
  add_zero _ := by ext : 1 <;> simp
  add_comm _ _ := by ext : 1 <;> simp <;> ring
  neg_add_cancel _ := by ext : 1 <;> exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Ring BB where
  left_distrib u v w := by
    ext : 1
    · simp; ring
    · funext i; simp; ring
    · funext i j
      simp only [mul_qd, add_qd, add_lam, add_lin, Pi.add_apply]
      rw [show v.lin + w.lin = fun k => (1 : ZMod 2) * v.lin k + (1 : ZMod 2) * w.lin k by
        funext k; simp]
      rw [nut_comb_right]
      ring
  right_distrib u v w := by
    ext : 1
    · simp; ring
    · funext i; simp; ring
    · funext i j
      simp only [mul_qd, add_qd, add_lam, add_lin, Pi.add_apply]
      rw [show u.lin + v.lin = fun k => (1 : ZMod 2) * u.lin k + (1 : ZMod 2) * v.lin k by
        funext k; simp]
      rw [nut_comb_left]
      ring
  zero_mul _ := by
    ext : 1
    · simp
    · funext i; simp
    · funext i j; simp [nut_zero_left]
  mul_zero _ := by
    ext : 1
    · simp
    · funext i; simp
    · funext i j; simp [nut_zero_right]
  mul_assoc u v w := by
    ext : 1
    · simp; ring
    · funext i; simp; ring
    · funext i j
      simp only [mul_qd, mul_lam, mul_lin]
      rw [nut_comb_left, nut_comb_right]
      ring
  one_mul _ := by
    ext : 1
    · simp
    · funext i; simp
    · funext i j; simp [nut_zero_left]
  mul_one _ := by
    ext : 1
    · simp
    · funext i; simp
    · funext i j; simp [nut_zero_right]

instance : Module (ZMod 2) BB where
  one_smul _ := by ext : 1 <;> simp
  mul_smul _ _ _ := by ext : 1 <;> simp [mul_smul] ; ring
  smul_zero _ := by ext : 1 <;> simp
  smul_add _ _ _ := by ext : 1 <;> simp ; ring
  add_smul _ _ _ := by ext : 1 <;> simp [add_smul] ; ring
  zero_smul _ := by ext : 1 <;> simp

instance : Algebra (ZMod 2) BB :=
  Algebra.ofModule
    (fun r x y => by
      ext : 1
      · simp; ring
      · funext i; simp; ring
      · funext i j
        simp only [mul_qd, smul_qd, smul_lam, smul_lin, Pi.smul_apply, smul_eq_mul]
        rw [nut_smul_left]
        ring)
    (fun r x y => by
      ext : 1
      · simp; ring
      · funext i; simp; ring
      · funext i j
        simp only [mul_qd, smul_qd, smul_lam, smul_lin, Pi.smul_apply, smul_eq_mul]
        rw [nut_smul_right]
        ring)

/-- The `lam` component is a ring homomorphism (the augmentation of `BB`). -/
def lamHom : BB →+* ZMod 2 where
  toFun := BB.lam
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end BB


/-! ### The algebra map `R_114 → BB` -/

theorem BB.triple_zero {u v w : BB} (hu : u.lam = 0) (hv : v.lam = 0) (hw : w.lam = 0) :
    u * v * w = 0 := by
  have h1 : (u * v).lam = 0 := by simp [hu]
  have h2 : (u * v).lin = 0 := by funext i; simp [hu, hv]
  ext : 1
  · simp [h1, hw]
  · funext i; simp [h1, hw, h2]
  · funext i j
    simp only [BB.mul_qd, h1, h2, hw, zero_mul, zero_add, BB.zero_qd, Pi.zero_apply]
    rw [nut_zero_left]
    simp

/-- The `lam` component as an `𝔽₂`-algebra map. -/
def lamAlgHom : BB →ₐ[ZMod 2] ZMod 2 where
  toFun := BB.lam
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one]; simp

/-- The image in `BB` of the `i`-th generator. -/
def genB (i : Fin 7) : BB := ⟨0, fun k => if k = i then 1 else 0, 0⟩

@[simp] theorem genB_lam (i : Fin 7) : (genB i).lam = 0 := rfl

/-- The free-algebra map `𝔽₂⟨a,b,c⟩ → BB`. -/
noncomputable def thetaFree : R_114Free →ₐ[ZMod 2] BB := FreeAlgebra.lift (ZMod 2) genB

@[simp] theorem thetaFree_ι (i : Fin 7) : thetaFree (FreeAlgebra.ι (ZMod 2) i) = genB i := by
  simp [thetaFree, FreeAlgebra.lift_ι_apply]

theorem lam_thetaFree (x : R_114Free) : (thetaFree x).lam = R_114.epsFree x := by
  have h : lamAlgHom.comp thetaFree = (R_114.epsFree : R_114Free →ₐ[ZMod 2] ZMod 2) := by
    refine FreeAlgebra.hom_ext ?_
    funext i
    simp [lamAlgHom, R_114.epsFree, FreeAlgebra.lift_ι_apply]
  exact congrArg (fun f : R_114Free →ₐ[ZMod 2] ZMod 2 => f x) h

@[simp] theorem thetaFree_A (j : Fin 3) :
    thetaFree (R_114.A j) = genB (Fin.castLE (by omega) j) := by simp [R_114.A]

@[simp] theorem thetaFree_B (i : Fin 3) :
    thetaFree (R_114.B i) = genB ⟨3 + (i : ℕ), by omega⟩ := by simp [R_114.B]

theorem gA0 : thetaFree (R_114.A 0) = genB 0 := by
  simp only [R_114.A, thetaFree_ι]; rfl
theorem gA1 : thetaFree (R_114.A 1) = genB 1 := by
  simp only [R_114.A, thetaFree_ι]; rfl
theorem gA2 : thetaFree (R_114.A 2) = genB 2 := by
  simp only [R_114.A, thetaFree_ι]; rfl
theorem gB0 : thetaFree (R_114.B 0) = genB 3 := by
  simp only [R_114.B, thetaFree_ι]; rfl
theorem gB1 : thetaFree (R_114.B 1) = genB 4 := by
  simp only [R_114.B, thetaFree_ι]; rfl
theorem gB2 : thetaFree (R_114.B 2) = genB 5 := by
  simp only [R_114.B, thetaFree_ι]; rfl

@[simp] theorem genB_mul_lam (i j : Fin 7) : (genB i * genB j).lam = 0 := by
  simp [BB.mul_lam]

@[simp] theorem genB_mul_lin (i j : Fin 7) (k : Fin 7) : (genB i * genB j).lin k = 0 := by
  simp [BB.mul_lin, genB]

@[simp] theorem genB_mul_qd (i j k l : Fin 7) :
    (genB i * genB j).qd k l = nut (genB i).lin (genB j).lin k l := by
  simp [BB.mul_qd, genB]

theorem thetaFree_rel {x y : R_114Free} (hxy : R_114.Rel x y) :
    thetaFree x = thetaFree y := by
  have aug : ∀ r : R_114Free, R_114.IsAug r → (thetaFree r).lam = 0 := by
    intro r hr
    rw [lam_thetaFree]; exact hr
  cases hxy with
  | a0b0 =>
      rw [map_mul, gA0, gB0, map_zero]
      ext : 1
      · simp
      · funext k; simp
      · funext k l
        simp only [BB.zero_qd, Pi.zero_apply,
          genB_mul_qd]
        fin_cases k <;> fin_cases l <;> simp [genB, nut]
  | a1b2_a2b1 =>
      rw [map_add, map_mul, map_mul, gA1, gB2, gA2, gB1, map_zero]
      ext : 1
      · simp
      · funext k; simp
      · funext k l
        simp only [BB.add_qd, Pi.add_apply, BB.zero_qd, Pi.zero_apply,
          genB_mul_qd]
        fin_cases k <;> fin_cases l <;>
          simp only [nut, genB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Fin.reduceEq, or_self, or_false, or_true, and_self, and_false, and_true, ↓reduceIte,
            zero_ne_one, one_ne_zero, mul_zero, mul_one, add_zero, zero_add] ; decide
  | a0b1_a1b0 =>
      rw [map_add, map_mul, map_mul, gA0, gB1, gA1, gB0, map_zero]
      ext : 1
      · simp
      · funext k; simp
      · funext k l
        simp only [BB.add_qd, Pi.add_apply, BB.zero_qd, Pi.zero_apply,
          genB_mul_qd]
        fin_cases k <;> fin_cases l <;>
          simp only [nut, genB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Fin.reduceEq, or_self, or_false, or_true, and_self, and_false, and_true, ↓reduceIte,
            zero_ne_one, one_ne_zero, mul_zero, mul_one, add_zero, zero_add] ; decide
  | a0b2_a1b1_a2b0 =>
      rw [map_add, map_add, map_mul, map_mul, map_mul, gA0, gB2, gA1, gB1, gA2, gB0,
        map_zero]
      ext : 1
      · simp
      · funext k; simp
      · funext k l
        simp only [BB.add_qd, Pi.add_apply, BB.zero_qd, Pi.zero_apply,
          genB_mul_qd]
        fin_cases k <;> fin_cases l <;>
          simp only [nut, genB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Fin.reduceEq, or_self, or_false, or_true, and_self, and_false, and_true, ↓reduceIte,
            zero_ne_one, one_ne_zero, mul_zero, mul_one, add_zero, zero_add] <;> decide
  | a2b2 =>
      rw [map_mul, gA2, gB2, map_zero]
      ext : 1
      · simp
      · funext k; simp
      · funext k l
        simp only [BB.zero_qd, Pi.zero_apply,
          genB_mul_qd]
        fin_cases k <;> fin_cases l <;> simp [genB, nut]
  | a0rb0 r hr =>
      simp only [map_mul, map_zero, R_114.A, R_114.B, thetaFree_ι]
      exact BB.triple_zero (genB_lam _) (aug r hr) (genB_lam _)
  | a2rb2 r hr =>
      simp only [map_mul, map_zero, R_114.A, R_114.B, thetaFree_ι]
      exact BB.triple_zero (genB_lam _) (aug r hr) (genB_lam _)
  | asumrbsum r hr =>
      simp only [map_mul, map_add, map_zero, R_114.A, R_114.B, thetaFree_ι]
      exact BB.triple_zero (by simp) (aug r hr) (by simp)
  | quartic r₁ r₂ r₃ r₄ h₁ h₂ h₃ h₄ =>
      simp only [map_mul, map_zero]
      rw [BB.triple_zero (aug r₁ h₁) (aug r₂ h₂) (aug r₃ h₃), zero_mul]

/-- The truncation map `R_114 → BB`. -/
noncomputable def theta : R_114 →ₐ[ZMod 2] BB :=
  RingQuot.liftAlgHom (ZMod 2) ⟨thetaFree, fun _ _ h => thetaFree_rel h⟩

@[simp] theorem theta_mk (x : R_114Free) : theta (R_114.mk x) = thetaFree x := by
  rw [theta, R_114.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem lam_theta (u : R_114) : (theta u).lam = R_114.eps u := by
  obtain ⟨x, rfl⟩ := R_114.mk_surjective u
  rw [theta_mk, lam_thetaFree, R_114.eps_mk]

@[simp] theorem theta_a (j : Fin 3) : theta (R_114.a j) = genB (Fin.castLE (by omega) j) := by
  simp [R_114.a, R_114.A]

@[simp] theorem theta_b (i : Fin 3) : theta (R_114.b i) = genB ⟨3 + (i : ℕ), by omega⟩ := by
  simp [R_114.b, R_114.B]

end R_114T

end DartLean
