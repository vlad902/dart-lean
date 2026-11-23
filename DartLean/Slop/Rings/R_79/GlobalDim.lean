module

public import DartLean.Slop.Rings.R_79.P_71
public import DartLean.Slop.Rings.R_166.Dimension
public import DartLean.Slop.Rings.R_79.Properties

@[expose] public section

/-! # Global dimension of `RING_000079` (Cohn's `V_{2,3}` over `ℤ`)

`S = ℤ⟨A, B⟩/(AB - I₂, BA - I₃)`.  We show `gl.dim S ≤ 2` by the method of G. M. Bergman and
W. Dicks, *Universal derivations and universal ring constructions*, Pacific J. Math. **79** (1978)
293–337, §3 (the exact sequence `(61)`/`(62)`, `0 → Ω_K(S) → S ⊗_K S → S → 0`, with `K = ℤ`).

For the presentation of `S`, `Ω_ℤ(S)` is the free `S`-bimodule on the six symbols `d b_{kl}`
(`dA = -A·dB·A` is forced by `d(AB) = 0`, and then `d(BA) = 0` holds automatically).  Tensoring
with a left `S`-module `M` this gives a short exact sequence of left `S`-modules

  `0 → S ⊗_ℤ M⁶ →ᵈ S ⊗_ℤ M →ᵉ M → 0`,
  `d(x ⊗ v) = ∑_{kl} (x b_{kl} ⊗ v_{kl} - x ⊗ b_{kl} v_{kl})`,  `ε(x ⊗ m) = x m`,

which we verify directly:

* `ε ∘ d = 0`;
* `ker ε ⊆ im d`: `x ⊗ m ≡ 1 ⊗ x m` modulo `im d`, by induction on `x` (the `b`'s are the
  definition of `d`; for an `a_{ij}` use `AB = I₂` and `BA = I₃`);
* `d` is injective: it has an additive left inverse `θ(s ⊗ m) = D_s(m)`, where
  `s ↦ [[s, D_s], [0, s]]` is the representation of `S` on `(S ⊗_ℤ M⁶) × M` sending `b_{kl}` to
  `(y, m) ↦ (b_{kl} y + 1 ⊗ e_{kl} m, b_{kl} m)` and `a_{ij}` to
  `(y, m) ↦ (a_{ij} y - ∑ a_{ik} ⊗ e_{kl} (a_{lj} m), a_{ij} m)` (this is the universal
  derivation `S → Ω_ℤ(S)`, made concrete).

Since `S` is torsion-free, hence flat, over `ℤ`, and `gl.dim ℤ = 1`, every `S ⊗_ℤ N` has
projective dimension `≤ 1`; so `pd M ≤ 2`.

Over a field this argument gives Bergman's theorem that `V_{m,n}` is hereditary; over `ℤ` it
gives `≤ 2`, and `2` is attained: `S` is left coherent but not left semihereditary.
-/

namespace DartLean

namespace R_79.GlDim

open TensorProduct

/-- The index set of the generators `b_{kl}`. -/
abbrev G : Type := Fin 3 × Fin 2

/-- `b_{kl}` in `R_79`. -/
def bg (g : G) : R_79 := B_79 g.1 g.2

variable {M : Type} [AddCommGroup M] [Module R_79 M]

/-! ### Upgrading additive maps out of `R_79 ⊗[ℤ] N` to `R_79`-linear maps -/

/-- An additive map `R_79 ⊗[ℤ] N → P` that commutes with left multiplication on pure tensors is
`R_79`-linear. -/
noncomputable def mkS {N P : Type} [AddCommGroup N] [AddCommGroup P] [Module R_79 P]
    (f : R_79 ⊗[ℤ] N →+ P) (h : ∀ (s x : R_79) (n : N), f ((s * x) ⊗ₜ n) = s • f (x ⊗ₜ n)) :
    R_79 ⊗[ℤ] N →ₗ[R_79] P where
  toFun := f
  map_add' := f.map_add
  map_smul' s z := by
    induction z with
    | tmul x n => rw [TensorProduct.smul_tmul', smul_eq_mul, h]; rfl
    | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]

theorem mkS_apply {N P : Type} [AddCommGroup N] [AddCommGroup P] [Module R_79 P]
    (f : R_79 ⊗[ℤ] N →+ P) (h) (z : R_79 ⊗[ℤ] N) : mkS f h z = f z := rfl

/-! ### The augmentation `ε` -/

/-- `ε(x ⊗ m) = x m`, additively. -/
noncomputable def εZ : R_79 ⊗[ℤ] M →+ M :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (x : R_79) (m : M) => x • m)
    (fun _ _ _ => add_smul _ _ _) (fun c x m => by rw [smul_assoc])
    (fun _ _ _ => smul_add _ _ _) (fun c x m => by rw [smul_comm]))).toAddMonoidHom

theorem εZ_tmul (x : R_79) (m : M) : εZ (x ⊗ₜ m) = x • m := rfl

/-- The augmentation `ε : R_79 ⊗[ℤ] M → M`. -/
noncomputable def ε : R_79 ⊗[ℤ] M →ₗ[R_79] M :=
  mkS εZ fun s x n => by rw [εZ_tmul, εZ_tmul, mul_smul]

theorem ε_tmul (x : R_79) (m : M) : ε (x ⊗ₜ m) = x • m := rfl

theorem ε_surjective : Function.Surjective (ε (M := M)) :=
  fun m => ⟨(1 : R_79) ⊗ₜ m, by rw [ε_tmul, one_smul]⟩

/-! ### The map `d` -/

/-- `d(x ⊗ v) = ∑_g (x b_g ⊗ v_g - x ⊗ b_g v_g)`, additively. -/
noncomputable def dZ : R_79 ⊗[ℤ] (G → M) →+ R_79 ⊗[ℤ] M :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun (x : R_79) (v : G → M) => ∑ g, ((x * bg g) ⊗ₜ v g - x ⊗ₜ (bg g • v g)))
    (fun x x' v => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [add_mul, add_tmul, add_tmul]; abel)
    (fun c x v => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_sub, smul_mul_assoc, TensorProduct.smul_tmul', TensorProduct.smul_tmul'])
    (fun x v v' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.add_apply, smul_add, tmul_add, tmul_add]; abel)
    (fun c x v => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_sub, Pi.smul_apply, smul_comm, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_smul]))).toAddMonoidHom

theorem dZ_tmul (x : R_79) (v : G → M) :
    dZ (x ⊗ₜ v) = ∑ g, ((x * bg g) ⊗ₜ v g - x ⊗ₜ (bg g • v g)) := rfl

/-- The map `d : R_79 ⊗[ℤ] M⁶ → R_79 ⊗[ℤ] M`. -/
noncomputable def d : R_79 ⊗[ℤ] (G → M) →ₗ[R_79] R_79 ⊗[ℤ] M :=
  mkS dZ fun s x v => by
    rw [dZ_tmul, dZ_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_assoc]

theorem d_tmul (x : R_79) (v : G → M) :
    d (x ⊗ₜ v) = ∑ g, ((x * bg g) ⊗ₜ v g - x ⊗ₜ (bg g • v g)) := rfl

theorem d_tmul_single (x : R_79) (g : G) (m : M) :
    d (x ⊗ₜ Pi.single g m) = (x * bg g) ⊗ₜ m - x ⊗ₜ (bg g • m) := by
  classical
  rw [d_tmul, Finset.sum_eq_single g]
  · rw [Pi.single_eq_same]
  · intro g' _ hg'
    rw [Pi.single_eq_of_ne hg', smul_zero, tmul_zero, tmul_zero, sub_zero]
  · simp

theorem ε_comp_d : (ε (M := M)).comp d = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z with
  | tmul x v =>
    rw [LinearMap.comp_apply, d_tmul, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_sub, ε_tmul, ε_tmul, mul_smul, sub_self]
  | add z z' hz hz' =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_add] at hz hz' ⊢
    rw [hz, hz', add_zero]

/-! ### `ker ε ⊆ im d` -/

/-- `δ s m = s ⊗ m - 1 ⊗ s m`. -/
noncomputable def δ (s : R_79) (m : M) : R_79 ⊗[ℤ] M := s ⊗ₜ m - (1 : R_79) ⊗ₜ (s • m)

theorem δ_add_left (s t : R_79) (m : M) : δ (s + t) m = δ s m + δ t m := by
  simp only [δ, add_tmul, add_smul, tmul_add]; abel

theorem δ_add_right (s : R_79) (m m' : M) : δ s (m + m') = δ s m + δ s m' := by
  simp only [δ, tmul_add, smul_add]; abel

theorem δ_zero_right (s : R_79) : δ s (0 : M) = 0 := by simp [δ]

theorem δ_sum_right {ι : Type} (t : Finset ι) (s : R_79) (f : ι → M) :
    δ s (∑ i ∈ t, f i) = ∑ i ∈ t, δ s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [δ_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, δ_add_right, ih]

theorem δ_sum_left {ι : Type} (t : Finset ι) (f : ι → R_79) (m : M) :
    δ (∑ i ∈ t, f i) m = ∑ i ∈ t, δ (f i) m := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [δ]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, δ_add_left, ih]

theorem δ_mul (s t : R_79) (m : M) : δ (s * t) m = s • δ t m + δ s (t • m) := by
  simp only [δ, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_smul]; abel

theorem δ_intCast (r : ℤ) (m : M) : δ (r : R_79) m = 0 := by
  rw [δ, sub_eq_zero, Int.cast_smul_eq_zsmul, ← zsmul_one, TensorProduct.smul_tmul]

theorem δ_one (m : M) : δ (1 : R_79) m = 0 := by
  simpa using δ_intCast (M := M) 1 m

theorem δ_matrix_one {n : Type} [DecidableEq n] (i j : n) (m : M) :
    δ ((1 : Matrix n n R_79) i j) m = 0 := by
  rw [Matrix.one_apply]
  split_ifs
  · exact δ_one m
  · simpa using δ_intCast (M := M) 0 m

theorem δ_bg_mem (g : G) (m : M) : δ (bg g) m ∈ LinearMap.range (d (M := M)) :=
  ⟨(1 : R_79) ⊗ₜ Pi.single g m, by rw [d_tmul_single, one_mul, δ]⟩

theorem δ_A_mem (i : Fin 2) (j₀ : Fin 3) (m : M) :
    δ (A_79 i j₀) m ∈ LinearMap.range (d (M := M)) := by
  set D := LinearMap.range (d (M := M))
  set n : Fin 2 → M := fun l => A_79 l j₀ • m
  -- `∑_j δ(a_ij)((B n)_j) ∈ D`
  have key : ∑ j, δ (A_79 i j) (∑ l, B_79 j l • n l) ∈ D := by
    have h1 : ∀ j l, δ (A_79 i j) (B_79 j l • n l) =
        δ (A_79 i j * B_79 j l) (n l) - A_79 i j • δ (B_79 j l) (n l) := by
      intro j l; rw [δ_mul]; abel
    have h2 : ∑ j, δ (A_79 i j) (∑ l, B_79 j l • n l) =
        (∑ l, δ ((A_79 * B_79) i l) (n l)) - ∑ j, ∑ l, A_79 i j • δ (B_79 j l) (n l) := by
      simp_rw [δ_sum_right, h1, Finset.sum_sub_distrib, Matrix.mul_apply, δ_sum_left]
      rw [Finset.sum_comm]
    rw [h2, A_mul_B_79]
    simp_rw [δ_matrix_one, Finset.sum_const_zero, zero_sub]
    refine D.neg_mem (D.sum_mem fun j _ => D.sum_mem fun l _ => D.smul_mem _ ?_)
    exact δ_bg_mem (j, l) (n l)
  have hBn : ∀ j, ∑ l, B_79 j l • n l = (1 : Matrix (Fin 3) (Fin 3) R_79) j j₀ • m := by
    intro j
    simp_rw [n, ← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, B_mul_A_79]
  simp_rw [hBn, Matrix.one_apply, ite_smul, one_smul, zero_smul] at key
  classical
  rw [Finset.sum_eq_single j₀] at key
  · simpa using key
  · intro j _ hj; rw [ite_eq_right hj, δ_zero_right]
  · simp

theorem δ_mem (s : R_79) (m : M) : δ s m ∈ LinearMap.range (d (M := M)) := by
  obtain ⟨f, rfl⟩ := π_79_surjective s
  induction f using FreeAlgebra.induction generalizing m with
  | grade0 r =>
    rw [eq_intCast (algebraMap ℤ F_79) r, map_intCast, δ_intCast]
    exact Submodule.zero_mem _
  | grade1 x =>
    rcases x with ⟨i, j⟩ | g
    · exact δ_A_mem i j m
    · exact δ_bg_mem g m
  | mul a b ha hb =>
    rw [map_mul, δ_mul]
    exact add_mem (Submodule.smul_mem _ _ (hb m)) (ha _)
  | add a b ha hb =>
    rw [map_add, δ_add_left]
    exact add_mem (ha m) (hb m)

theorem exact_d_ε : Function.Exact (d (M := M)) ε := by
  have h : ∀ z : R_79 ⊗[ℤ] M, z - (1 : R_79) ⊗ₜ ε z ∈ LinearMap.range (d (M := M)) := by
    intro z
    induction z with
      | tmul x m => exact δ_mem x m
      | add z z' hz hz' =>
        have : z + z' - (1 : R_79) ⊗ₜ ε (z + z') =
            (z - (1 : R_79) ⊗ₜ ε z) + (z' - (1 : R_79) ⊗ₜ ε z') := by
          rw [map_add, tmul_add]; abel
        rw [this]; exact add_mem hz hz'
  intro z
  constructor
  · intro hz
    have := h z
    rwa [hz, tmul_zero, sub_zero] at this
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun ε_comp_d w

/-! ### `d` is injective: the universal derivation -/

/-- The `ℤ`-module `(R_79 ⊗ M⁶) × M` on which `R_79` acts by `[[s, D_s], [0, s]]`. -/
abbrev X (M : Type) [AddCommGroup M] : Type := (R_79 ⊗[ℤ] (G → M)) × M

/-- `m ↦ 1 ⊗ e_g m`. -/
noncomputable def E (g : G) : M →+ R_79 ⊗[ℤ] (G → M) :=
  ((TensorProduct.mk ℤ R_79 (G → M) 1).toAddMonoidHom).comp (AddMonoidHom.single (fun _ : G => M) g)

omit [Module R_79 M] in
theorem E_apply (g : G) (m : M) : E g m = (1 : R_79) ⊗ₜ Pi.single g m := rfl

/-- `D_{a_{ij}}(m) = -∑_{k,l} a_{ik} ⊗ e_{kl} (a_{lj} m)`. -/
noncomputable def θa (i : Fin 2) (j : Fin 3) (m : M) : R_79 ⊗[ℤ] (G → M) :=
  -∑ k, ∑ l, A_79 i k • E (k, l) (A_79 l j • m)

theorem θa_add (i : Fin 2) (j : Fin 3) (m m' : M) : θa i j (m + m') = θa i j m + θa i j m' := by
  simp only [θa, smul_add, map_add, Finset.sum_add_distrib, neg_add]

/-- A generator acting on `X`, given its action on `R_79`, on `M` and its derivation. -/
noncomputable def gAct (s : R_79) (D : M →+ R_79 ⊗[ℤ] (G → M)) : Module.End ℤ (X M) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun p => (s • p.1 + D p.2, s • p.2)
      map_zero' := by simp
      map_add' := fun p q => by
        ext
        · simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add]; abel
        · simp only [Prod.snd_add, smul_add] }

theorem gAct_apply (s : R_79) (D : M →+ R_79 ⊗[ℤ] (G → M)) (y : R_79 ⊗[ℤ] (G → M)) (m : M) :
    gAct s D (y, m) = (s • y + D m, s • m) := rfl

/-- `θa` as an additive map. -/
noncomputable def θaHom (i : Fin 2) (j : Fin 3) : M →+ R_79 ⊗[ℤ] (G → M) :=
  { toFun := θa i j
    map_zero' := by simp [θa]
    map_add' := θa_add i j }

/-- The images of the generators. -/
noncomputable def ψgen : Gen_79 → Module.End ℤ (X M)
  | Sum.inl (i, j) => gAct (A_79 i j) (θaHom i j)
  | Sum.inr g => gAct (bg g) (E g)

/-- The representation of the free algebra on `X`. -/
noncomputable def Ψ0 : F_79 →ₐ[ℤ] Module.End ℤ (X M) := FreeAlgebra.lift ℤ ψgen

theorem Ψ0_A (i : Fin 2) (j : Fin 3) :
    Ψ0 (M := M) (A_free i j) = gAct (A_79 i j) (θaHom i j) := by
  rw [Ψ0, A_free, FreeAlgebra.lift_ι_apply]; rfl

theorem Ψ0_B (k : Fin 3) (l : Fin 2) :
    Ψ0 (M := M) (B_free k l) = gAct (bg (k, l)) (E (k, l)) := by
  rw [Ψ0, B_free, FreeAlgebra.lift_ι_apply]; rfl

theorem bg_eq (k : Fin 3) (l : Fin 2) : bg (k, l) = B_79 k l := rfl

omit [Module R_79 M] in
theorem E_zero (g : G) : E g (0 : M) = 0 := map_zero _

/-- The relation `AB = I₂` on `X`. -/
theorem AB_apply (i l : Fin 2) (y : R_79 ⊗[ℤ] (G → M)) (m : M) :
    ∑ k, gAct (A_79 i k) (θaHom i k) (gAct (bg (k, l)) (E (k, l)) (y, m)) =
      ((1 : Matrix (Fin 2) (Fin 2) R_79) i l • y, (1 : Matrix (Fin 2) (Fin 2) R_79) i l • m) := by
  have h1 : ∀ (l' : Fin 2) (z : M), ∑ k, A_79 l' k • B_79 k l • z =
      (1 : Matrix (Fin 2) (Fin 2) R_79) l' l • z := by
    intro l' z
    simp_rw [← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, A_mul_B_79]
  have h1y : ∑ k, A_79 i k • B_79 k l • y = (1 : Matrix (Fin 2) (Fin 2) R_79) i l • y := by
    simp_rw [← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, A_mul_B_79]
  have hθ : ∑ k, θa i k (B_79 k l • m) = -∑ k', A_79 i k' • E (k', l) m := by
    simp only [θa]
    rw [Finset.sum_neg_distrib]
    congr 1
    calc ∑ k, ∑ k', ∑ l', A_79 i k' • E (k', l') (A_79 l' k • B_79 k l • m)
        = ∑ k', ∑ l', A_79 i k' • E (k', l') (∑ k, A_79 l' k • B_79 k l • m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [map_sum, Finset.smul_sum]
      _ = ∑ k', A_79 i k' • E (k', l) m := by
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp_rw [h1, Matrix.one_apply, ite_smul, one_smul, zero_smul]
          rw [Finset.sum_eq_single l (fun l' _ hl' => by rw [ite_eq_right hl', E_zero, smul_zero])
            (by simp), ite_eq_left rfl]
  simp only [gAct_apply, bg_eq]
  ext
  · rw [Prod.fst_sum]
    simp only [smul_add, Finset.sum_add_distrib]
    change ∑ k, A_79 i k • B_79 k l • y + ∑ k, A_79 i k • E (k, l) m +
      ∑ k, θa i k (B_79 k l • m) = _
    rw [hθ, h1y]
    abel
  · rw [Prod.snd_sum]
    exact h1 i m

/-- The relation `BA = I₃` on `X`. -/
theorem BA_apply (j j' : Fin 3) (y : R_79 ⊗[ℤ] (G → M)) (m : M) :
    ∑ l, gAct (bg (j, l)) (E (j, l)) (gAct (A_79 l j') (θaHom l j') (y, m)) =
      ((1 : Matrix (Fin 3) (Fin 3) R_79) j j' • y, (1 : Matrix (Fin 3) (Fin 3) R_79) j j' • m) := by
  have h1 : ∀ (k : Fin 3) (z : R_79 ⊗[ℤ] (G → M)), ∑ l, B_79 j l • A_79 l k • z =
      (1 : Matrix (Fin 3) (Fin 3) R_79) j k • z := by
    intro k z
    simp_rw [← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, B_mul_A_79]
  have h1' : ∀ (z : M), ∑ l, B_79 j l • A_79 l j' • z =
      (1 : Matrix (Fin 3) (Fin 3) R_79) j j' • z := by
    intro z
    simp_rw [← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, B_mul_A_79]
  have hθ : ∑ l, B_79 j l • θa l j' m = -∑ l'', E (j, l'') (A_79 l'' j' • m) := by
    simp only [θa, smul_neg, Finset.smul_sum]
    rw [Finset.sum_neg_distrib]
    congr 1
    calc ∑ l, ∑ k, ∑ l'', B_79 j l • A_79 l k • E (k, l'') (A_79 l'' j' • m)
        = ∑ k, ∑ l'', ∑ l, B_79 j l • A_79 l k • E (k, l'') (A_79 l'' j' • m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ k, ∑ l'', (1 : Matrix (Fin 3) (Fin 3) R_79) j k • E (k, l'') (A_79 l'' j' • m) := by
          simp_rw [h1]
      _ = ∑ l'', E (j, l'') (A_79 l'' j' • m) := by
          rw [Finset.sum_eq_single j (fun k _ hk => by
            simp [Ne.symm hk]) (by simp)]
          simp
  simp only [gAct_apply, bg_eq]
  ext
  · rw [Prod.fst_sum]
    simp only [smul_add, Finset.sum_add_distrib]
    change ∑ l, B_79 j l • A_79 l j' • y + ∑ l, B_79 j l • θa l j' m +
      ∑ l, E (j, l) (A_79 l j' • m) = _
    rw [hθ, h1 j' y]
    abel
  · rw [Prod.snd_sum]
    exact h1' m

theorem Ψ0_one_apply {n : Type} [DecidableEq n] (i j : n) (p : X M) :
    Ψ0 (M := M) ((1 : Matrix n n F_79) i j) p =
      ((1 : Matrix n n R_79) i j • p.1, (1 : Matrix n n R_79) i j • p.2) := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · simp
  · simp; rfl

theorem rel_map0 : ∀ ⦃x y : F_79⦄, Rel_79 x y → Ψ0 (M := M) x = Ψ0 y := by
  rintro _ _ (⟨i, l⟩ | ⟨j, j'⟩)
  · refine LinearMap.ext fun p => ?_
    obtain ⟨y, m⟩ := p
    rw [Matrix.mul_apply, map_sum, LinearMap.sum_apply, Ψ0_one_apply]
    simp_rw [map_mul, mul_apply_eq_comp, Ψ0_A, Ψ0_B]
    exact AB_apply i l y m
  · refine LinearMap.ext fun p => ?_
    obtain ⟨y, m⟩ := p
    rw [Matrix.mul_apply, map_sum, LinearMap.sum_apply, Ψ0_one_apply]
    simp_rw [map_mul, mul_apply_eq_comp, Ψ0_A, Ψ0_B]
    exact BA_apply j j' y m

/-- The representation `s ↦ [[s, D_s], [0, s]]` of `R_79` on `X`. -/
noncomputable def Ψ : R_79 →+* Module.End ℤ (X M) :=
  RingQuot.lift ⟨(Ψ0 (M := M) : F_79 →+* Module.End ℤ (X M)), rel_map0⟩

theorem Ψ_π (f : F_79) : Ψ (M := M) (π_79 f) = Ψ0 f :=
  RingQuot.lift_mkRingHom_apply _ _ _

/-- The shape invariant: `Ψ s (y, m) = (s y + D_s m, s m)`. -/
theorem Ψ0_apply (f : F_79) (y : R_79 ⊗[ℤ] (G → M)) (m : M) :
    Ψ0 f (y, m) = (π_79 f • y + (Ψ0 f (0, m)).1, π_79 f • m) := by
  induction f using FreeAlgebra.induction generalizing y m with
  | grade0 r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      eq_intCast (algebraMap ℤ F_79) r, map_intCast]
    simp [Int.cast_smul_eq_zsmul]
  | grade1 x =>
    rcases x with ⟨i, j⟩ | g
    · rw [Ψ0, FreeAlgebra.lift_ι_apply]
      simp only [ψgen, gAct_apply, smul_zero, zero_add]
      rfl
    · rw [Ψ0, FreeAlgebra.lift_ι_apply]
      simp only [ψgen, gAct_apply, smul_zero, zero_add]
      rfl
  | mul a b ha hb =>
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, hb 0, ha, ha (π_79 b • 0 + _)]
    simp only [map_mul, mul_smul, smul_add, smul_zero, zero_add, add_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, map_add]
    simp only [Prod.mk_add_mk, add_smul, Prod.fst_add]
    abel_nf

theorem Ψ_apply (s : R_79) (y : R_79 ⊗[ℤ] (G → M)) (m : M) :
    Ψ s (y, m) = (s • y + (Ψ s (0, m)).1, s • m) := by
  obtain ⟨f, rfl⟩ := π_79_surjective s
  rw [Ψ_π, Ψ0_apply]

theorem Ψ_bg (g : G) (m : M) : Ψ (bg g) ((0 : R_79 ⊗[ℤ] (G → M)), m) = (E g m, bg g • m) := by
  change Ψ (π_79 (B_free g.1 g.2)) _ = _
  rw [Ψ_π, Ψ0_B]
  simp [gAct_apply, bg]

/-- `θ(s ⊗ m) = D_s m`. -/
noncomputable def θ : R_79 ⊗[ℤ] M →+ R_79 ⊗[ℤ] (G → M) :=
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (s : R_79) (m : M) => (Ψ s (0, m)).1)
    (fun s s' m => by rw [map_add, LinearMap.add_apply, Prod.fst_add])
    (fun c s m => by rw [map_zsmul, LinearMap.smul_apply, Prod.smul_fst])
    (fun s m m' => by
      rw [show ((0 : R_79 ⊗[ℤ] (G → M)), m + m') = (0, m) + (0, m') by simp, map_add,
        Prod.fst_add])
    (fun c s m => by
      rw [show ((0 : R_79 ⊗[ℤ] (G → M)), c • m) = c • (0, m) by simp, map_zsmul,
        Prod.smul_fst]))).toAddMonoidHom

theorem θ_tmul (s : R_79) (m : M) : θ (s ⊗ₜ m) = (Ψ s (0, m)).1 := rfl

theorem θ_d (z : R_79 ⊗[ℤ] (G → M)) : θ (d z) = z := by
  induction z with
  | tmul x v =>
    rw [d_tmul, map_sum]
    have h : ∀ g, θ ((x * bg g) ⊗ₜ v g - x ⊗ₜ (bg g • v g)) = x ⊗ₜ Pi.single g (v g) := by
      intro g
      rw [map_sub, θ_tmul, θ_tmul, map_mul, mul_apply_eq_comp, Ψ_bg, Ψ_apply, E_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact add_sub_cancel_right _ _
    simp_rw [h, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

theorem d_injective : Function.Injective (d (M := M)) :=
  Function.LeftInverse.injective (g := θ) θ_d

/-! ### Projective dimensions -/

open CategoryTheory

/-- `R_79` is torsion-free, hence flat, over `ℤ`. -/
instance flat_int : Module.Flat ℤ R_79 := by
  have := R_79_isDomain
  refine (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr (eq_bot_iff.mpr fun x hx => ?_)
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
  have ha0 : (a : R_79) ≠ 0 := R_79.intCast_ne_zero (nonZeroDivisors.ne_zero ha)
  change a • x = 0 at hax
  rw [zsmul_eq_mul] at hax
  exact (Submodule.mem_bot ℤ).mpr ((mul_eq_zero.mp hax).resolve_left ha0)

/-- **`pd_{R_79} (R_79 ⊗_ℤ N) ≤ 1`** for every abelian group `N`: resolve `N` by free abelian
groups `0 → K → ℤ^{(N)} → N → 0` (`K` is projective as `gl.dim ℤ = 1`) and tensor with the flat
`ℤ`-module `R_79`. -/
theorem hasProjectiveDimensionLT_tensor (N : Type) [AddCommGroup N] :
    HasProjectiveDimensionLT (ModuleCat.of R_79 (R_79 ⊗[ℤ] N)) 2 := by
  let p : (N →₀ ℤ) →ₗ[ℤ] N := Finsupp.linearCombination ℤ id
  have hp : Function.Surjective p := fun y => ⟨Finsupp.single y 1, by simp [p]⟩
  have hS := LinearMap.shortExact_shortComplexKer hp
  have hF : HasProjectiveDimensionLT (ModuleCat.of ℤ (N →₀ ℤ)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := ℤ) (N →₀ ℤ)).mp inferInstance)
  have hN : HasProjectiveDimensionLT (ModuleCat.of ℤ N) 2 :=
    (globalDimension_le_iff ℤ 1).mp (by exact_mod_cast R_166.globalDimension_int_le_one) _
  have hK : HasProjectiveDimensionLT (ModuleCat.of ℤ (LinearMap.ker p)) 1 :=
    hS.hasProjectiveDimensionLT_X₁ 1 hF hN
  have : Module.Projective ℤ (LinearMap.ker p) :=
    (IsProjective.iff_projective (R := ℤ) (LinearMap.ker p)).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr hK)
  have h1 : HasProjectiveDimensionLT (ModuleCat.of R_79 (R_79 ⊗[ℤ] LinearMap.ker p)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R_79) (R_79 ⊗[ℤ] LinearMap.ker p)).mp inferInstance)
  have h2 : HasProjectiveDimensionLT (ModuleCat.of R_79 (R_79 ⊗[ℤ] (N →₀ ℤ))) 2 := by
    have := projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R_79) (R_79 ⊗[ℤ] (N →₀ ℤ))).mp inferInstance)
    exact hasProjectiveDimensionLT_of_ge _ 1 2 (by omega)
  have h0 : (p.baseChange R_79).comp ((LinearMap.ker p).subtype.baseChange R_79) = 0 := by
    rw [← LinearMap.baseChange_comp, LinearMap.exact_subtype_ker_map p |>.linearMap_comp_eq_zero,
      LinearMap.baseChange_zero]
  have hex : Function.Exact ((LinearMap.ker p).subtype.baseChange R_79) (p.baseChange R_79) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact lTensor_exact R_79 (LinearMap.exact_subtype_ker_map p) hp
  have hinj : Function.Injective ((LinearMap.ker p).subtype.baseChange R_79) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker p).injective_subtype
  have hsurj : Function.Surjective (p.baseChange R_79) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective R_79 hp
  have hS' := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ h0) hex hinj hsurj
  exact hS'.hasProjectiveDimensionLT_X₃ 1 h1 h2

/-- **`l.gl.dim R_79 ≤ 2`** (Bergman–Dicks over `ℤ`). -/
theorem globalDimension_le_two : globalDimension.{0} R_79 ≤ 2 := by
  have := (globalDimension_le_iff R_79 2).mpr fun M => by
    have hS := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero (d (M := M)) ε ε_comp_d) exact_d_ε d_injective
      ε_surjective
    have h2 : HasProjectiveDimensionLT (ModuleCat.of R_79 (R_79 ⊗[ℤ] M)) 3 := by
      have := hasProjectiveDimensionLT_tensor M
      exact hasProjectiveDimensionLT_of_ge _ 2 3 (by omega)
    exact hS.hasProjectiveDimensionLT_X₃ 2 (hasProjectiveDimensionLT_tensor (G → M)) h2
  exact_mod_cast this

/-- `w.gl.dim R_79 ≥ 2`: `R_79` is left coherent but not left semihereditary. -/
theorem two_le_weakGlobalDim : 2 ≤ weakGlobalDim R_79 := by
  refine DartLean.two_le_of_not_le_one fun h => not_P_71_left_R_79 fun I hI => ?_
  have : Module.FinitePresentation R_79 I := P_87_left_R_79 I hI
  exact projective_of_isFlat_of_finitePresentation (isFlat_ideal_of_weakGlobalDim_le_one h I)

end R_79.GlDim

end DartLean
