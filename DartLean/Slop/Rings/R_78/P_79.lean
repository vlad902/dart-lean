module

public import DartLean.Slop.Rings.R_57.Properties
public import DartLean.Slop.Rings.R_78.Def
public import DartLean.Slop.RingTheorems.T_344
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

namespace DartLean

variable {prm : R_78.Param}

/-! # `RING_000078 × PROP_000079` — Page's ring is left FPF but not right FPF

DART records `PROP_000079` ("finitely pseudo-Frobenius": every finitely generated faithful module
is a generator) for `RING_000078` as `has_on_left = true`, `has_on_right = false`, citing
Faith & Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series
**88**, CUP 1984, page 5.4 (PDF page 128 of Faith–Page 1984).

**The source, verbatim (5.2 EXAMPLE, Page [83b], chapter page 5.3):** *"Let `Q` be a
non-semisimple injective regular commutative ring and `M` an essential maximal right ideal of `Q`.
Let `S = Q/M` and `D = End_Q(S)`.  Let `R` be the ring of **lower** triangular matrices of the form
`(q 0; s d)` … The right singular ideal is the matrices of the form `(0 0; s 0)` and the left
singular ideal is zero. … The ring `R` is also right strongly bounded and hence right FPF … To see
that `R` is not left FPF notice that the closure of the right singular ideal is `e₂R`, and `e₂R` is
not a ring direct summand of `R`."*

DART's `RING_000078` is the **upper** triangular `[[Q,S],[0,D]]`, i.e. the opposite of Faith–Page's
ring; all of DART's recorded data for it is the consistent transpose (left singular ideal
`[[0,S],[0,0]]`, right singular ideal `0`, left FPF and not right FPF).  The two proofs below are
*not* Faith–Page's (which routes through their Theorem 5.1 on the closure of the singular ideal);
they are direct, and in particular the right-hand refutation needs nothing about `Q` at all.

* `not_P_79_right_R_78`: the right ideal `e·R` (`e = [[1,0],[0,0]]`) is cyclic and faithful — faithful
  because `S_D ≅ D_D` is a faithful right `D`-module — but every `R`-map out of it lands in the
  proper two-sided ideal `ReR = [[Q,S],[0,0]]`, so it is not a generator.
* `P_79_left_R_78`: the mirror-image module `Rf` is *not* faithful (`ann(Rf) = [[M,0],[0,0]] ≠ 0`,
  since `ann_Q(S) = M`), and that asymmetry is exactly what makes the left side work.  See the
  docstring of `P_79_left_R_78`.
-/

namespace R_78.FPF

open MulOpposite

/-! ### `Q` acts on every `R_78`-module through a unital section -/

/-- The unital ring section `s : Q → R_78`, `q ↦ [[q, 0], [0, q mod M]]`.  This exhibits `R_78`
as a `Q`-algebra, which is what lets `Q`'s FPF-ness be applied to an `R_78`-module directly. -/
noncomputable def s78 (prm : R_78.Param) : Q_78 →+* (R_78 prm) where
  toFun q := mk78 q (Ideal.Quotient.mk (I_39 prm) q) 0
  map_one' := by rw [map_one]; exact mk78_one
  map_mul' q q' := by rw [mk78_mul_mk78, map_mul]; simp
  map_zero' := by rw [map_zero]; exact mk78_zero
  map_add' q q' := by rw [map_add, mk78_add, add_zero]

@[simp] theorem s78_apply (q : Q_78) : (s78 prm) q = mk78 q (Ideal.Quotient.mk (I_39 prm) q) 0 := rfl

theorem s78_injective : Function.Injective (s78 prm) := fun _ _ h => (mk78_eq_iff.mp h).1

theorem s78_of_mem {q : Q_78} (hq : q ∈ (I_39 prm)) : (s78 prm) q = mk78 q 0 0 := by
  rw [s78_apply, (Ideal.Quotient.eq_zero_iff_mem).mpr hq]

/-- `ann_Q(M) = 0`: `M = I_39` is essential in `Q`, and `Q` is Boolean. -/
theorem eq_zero_of_I_39_mul {x : Q_78} (h : ∀ q ∈ (I_39 prm), q * x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨b, hb0, hbI⟩ := (I_39_isEssential_elementwise prm) x hx
  have h1 : (x * b) * x = 0 := h _ hbI
  refine hb0 ?_
  calc x * b = (x * x) * b := by rw [Q_78_sq]
    _ = (x * b) * x := by ring
    _ = 0 := h1

section Modules

/-- Restriction of scalars along `s78`.  Not an instance (`prm` cannot be read off the goal
`Module Q_78 M`); it is installed with `let` where needed, except on `R_78` itself
(`qmodSelf`). -/
noncomputable abbrev qmod (prm : R_78.Param) (M : Type) [AddCommGroup M] [Module (R_78 prm) M] :
    Module Q_78 M :=
  Module.compHom M (s78 prm)

/-- `R_78` as a `Q`-module through `s78`. -/
noncomputable local instance qmodSelf : Module Q_78 (R_78 prm) := qmod prm (R_78 prm)

theorem qmod_isScalarTower (M : Type) [AddCommGroup M] [Module (R_78 prm) M] :
    letI := qmod prm M
    IsScalarTower Q_78 (R_78 prm) M :=
  letI := qmod prm M
  ⟨fun q r m => show (s78 prm q * r) • m = s78 prm q • r • m by rw [mul_smul]⟩

variable {M : Type} [AddCommGroup M] [Module (R_78 prm) M] [Module Q_78 M]
  [IsScalarTower Q_78 (R_78 prm) M]

theorem qsmul_def (q : Q_78) (m : M) : q • m = (s78 prm) q • m := by
  rw [← smul_one_smul (R_78 prm) q m]
  exact congrArg (· • m) (mul_one _)

theorem qsmul_e78 (q : Q_78) : q • (e78 prm) = mk78 q 0 0 := by
  rw [show q • e78 prm = s78 prm q • e78 prm from rfl, smul_eq_mul, s78_apply, e78,
    mk78_mul_mk78]; simp

theorem qsmul_f78 (q : Q_78) : q • (f78 prm) = mk78 0 (Ideal.Quotient.mk (I_39 prm) q) 0 := by
  rw [show q • f78 prm = s78 prm q • f78 prm from rfl, smul_eq_mul, s78_apply, f78,
    mk78_mul_mk78]; simp

theorem qsmul_o78 (q : Q_78) : q • (o78 prm) = mk78 0 0 (q • (n78 prm)) := by
  rw [show q • o78 prm = s78 prm q • o78 prm from rfl, smul_eq_mul, s78_apply, o78,
    mk78_mul_mk78]; simp

theorem R_78_finite_over_Q : Module.Finite Q_78 (R_78 prm) := by
  classical
  refine ⟨Submodule.fg_def.mpr ⟨{(e78 prm), (f78 prm), (o78 prm)}, Set.toFinite _, ?_⟩⟩
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨q₂, hq₂⟩ := Ideal.Quotient.mk_surjective (I := (I_39 prm)) x.fst.2
  obtain ⟨q₃, hq₃⟩ := Ideal.Quotient.mk_surjective (I := (I_39 prm)) x.snd.val.val
  have hn : (q₃ • (n78 prm) : (R_78N prm)) = x.snd.val := by
    refine R_78N_val_inj ?_
    rw [R_78N_val_smul, hq₃]; simp
  have hx : x = x.fst.1 • (e78 prm) + q₂ • (f78 prm) + q₃ • (o78 prm) := by
    rw [qsmul_e78, qsmul_f78, qsmul_o78, hn, mk78_add, mk78_add]
    conv_lhs => rw [← mk78_fst_snd x]
    exact mk78_eq_iff.mpr ⟨by simp, by simp [hq₂], by simp⟩
  rw [hx]
  refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_) <;> exact Submodule.subset_span (by simp)

theorem qmod_finite [Module.Finite (R_78 prm) M] : Module.Finite Q_78 M := by
  have := R_78_finite_over_Q (prm := prm)
  exact Module.Finite.trans (R_78 prm) M

theorem qmod_faithful [FaithfulSMul (R_78 prm) M] : FaithfulSMul Q_78 M :=
  ⟨fun {q q'} h => (s78_injective (prm := prm)) (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => by
    rw [← qsmul_def, ← qsmul_def]; exact h m)⟩

omit [Module (R_78 prm) M] [IsScalarTower Q_78 (R_78 prm) M] in
/-- A `Q`-functional kills every element annihilated by the ideal `M = I_39`. -/
theorem theta_eq_zero (θ : M →ₗ[Q_78] Q_78) {x : M}
    (hx : ∀ q ∈ (I_39 prm), (q : Q_78) • x = 0) : θ x = 0 := by
  refine eq_zero_of_I_39_mul (prm := prm) fun q hq => ?_
  have hq' : θ (q • x) = q * θ x := by rw [map_smul, smul_eq_mul]
  rw [hx q hq, map_zero] at hq'
  exact hq'.symm

/-- **Every `Q`-functional on an `R_78`-module is automatically `R_78`-linear into `Q_π`.**
This is the step that makes `Q`'s FPF-ness produce `R_78`-linear maps onto `R_78 e`. -/
theorem theta_smul (θ : M →ₗ[Q_78] Q_78) (t : (R_78 prm)) (m : M) : θ (t • m) = t.fst.1 * θ m := by
  have hdec : t = (s78 prm) t.fst.1 + (mk78 0 (t.fst.2 - Ideal.Quotient.mk (I_39 prm) t.fst.1) 0
      + mk78 0 0 t.snd.val) := by
    rw [mk78_add, s78_apply, mk78_add]
    conv_lhs => rw [← mk78_fst_snd t]
    exact mk78_eq_iff.mpr ⟨by simp, by simp, by simp⟩
  have h1 : θ ((mk78 0 (t.fst.2 - Ideal.Quotient.mk (I_39 prm) t.fst.1) 0) • m) = 0 := by
    refine theta_eq_zero (prm := prm) θ fun q hq => ?_
    rw [qsmul_def (prm := prm), smul_smul, s78_of_mem hq, mk78_mul_mk78]
    simp
  have h2 : θ ((mk78 0 0 t.snd.val) • m) = 0 := by
    refine theta_eq_zero (prm := prm) θ fun q hq => ?_
    rw [qsmul_def (prm := prm), smul_smul, s78_of_mem hq, mk78_mul_mk78]
    simp [R_78N_smul_eq_zero_of_mem hq]
  conv_lhs => rw [hdec]
  rw [add_smul, add_smul, map_add, map_add, h1, h2, add_zero, add_zero,
    ← qsmul_def (prm := prm), map_smul, smul_eq_mul]


theorem exists_functional_eq_one {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]
    (hK : IsField K) {v : V} (hv : v ≠ 0) : ∃ f : V →ₗ[K] K, f v = 1 := by
  let _ : Field K := hK.toField
  set e := LinearEquiv.toSpanNonzeroSingleton K V v hv with he
  obtain ⟨g, hg⟩ := e.symm.toLinearMap.exists_extend
  refine ⟨g, ?_⟩
  have h0 := congrArg (fun h => h ⟨v, Submodule.mem_span_singleton_self v⟩) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at h0
  rw [h0]
  have hv' : (⟨v, Submodule.mem_span_singleton_self v⟩ : ↥(K ∙ v)) = e 1 :=
    (LinearEquiv.toSpanNonzeroSingleton_one K V v hv).symm
  rw [hv']
  exact e.symm_apply_apply 1

omit [Module Q_78 M] [IsScalarTower Q_78 (R_78 prm) M] in
/-- **Part (a): `M` generates the corner `R_78 · e ≅ Q`.**  `M` is finitely generated and
faithful over `Q` (through the section `s78`), `Q = ∏F₂` is FPF (`T_344_left` from commutative +
self-injective), and every `Q`-functional on `M` is automatically `R_78`-linear into `Q_π`
(`theta_smul`). -/
theorem exists_corner_surj [Module.Finite (R_78 prm) M] [FaithfulSMul (R_78 prm) M] :
    ∃ (p : ℕ) (Ξ : (Fin p → M) →ₗ[R_78 prm] (R_78 prm)), ∀ a : Q_78, ∃ v, Ξ v = mk78 a 0 0 := by
  have hQ : P_79.left Q_78 := T_344_left P_1_R_57 P_80_left_R_57
  let _ : Module Q_78 M := qmod prm M
  have _ := qmod_isScalarTower (prm := prm) M
  obtain ⟨p, Θ, hΘ⟩ := hQ M (qmod_finite (prm := prm)) (qmod_faithful (prm := prm))
  set θ : Fin p → (M →ₗ[Q_78] Q_78) :=
    fun j => Θ ∘ₗ LinearMap.single Q_78 (fun _ : Fin p => M) j with hθ
  have hexp : ∀ u : Fin p → M, Θ u = ∑ j, θ j (u j) := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    rfl
  have hΘsmul : ∀ (t : (R_78 prm)) (v : Fin p → M), Θ (t • v) = t.fst.1 * Θ v := by
    intro t v
    rw [hexp, hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact theta_smul (θ j) t (v j)
  refine ⟨p, ?_, ?_⟩
  · exact
      { toFun := fun v => mk78 (Θ v) 0 0
        map_add' := fun v w => by rw [map_add, mk78_add, add_zero, add_zero]
        map_smul' := fun t v => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [hΘsmul, R_78_mul]
          simp }
  · intro a
    obtain ⟨v, hv⟩ := hΘ a
    exact ⟨v, by simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hv]⟩

omit [Module Q_78 M] [IsScalarTower Q_78 (R_78 prm) M] in
/-- **Part (b): `M` generates the corner `R_78 · f = [[0,S],[0,D]]`.**

`o78 = [[0,1],[0,0]]` is nonzero, so faithfulness gives `m₀` with `w = o78 • m₀ ≠ 0`; `w` is
annihilated by `M = I_39` (because `M · S = 0`), so `ann_Q(w) = M` by maximality, so `w ∉ M·M`
(`Q` is Boolean: a relation `w = ∑ mᵢ xᵢ` is killed by `∏(1 - mᵢ) ∉ M`).  The residue of `w` in
the `Q/M`-vector space `M/M·M` is therefore nonzero and carries a functional `Λ` with `Λ w = 1`;
`m ↦ [[0, Λ(e·m)],[0, Λ(o·m)]]` is then `R_78`-linear onto `R_78 f`. -/
theorem exists_offdiag_surj [FaithfulSMul (R_78 prm) M] :
    ∃ φ : M →ₗ[R_78 prm] (R_78 prm), ∀ (b : (D_78 prm)) (n : (R_78N prm)), ∃ m : M, φ m = mk78 0 b n := by
  let _ : Module Q_78 M := qmod prm M
  have _ := qmod_isScalarTower (prm := prm) M
  have hmax : (I_39 prm).IsMaximal := I_39_isMaximal
  have hfield : IsField (A_39 prm) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient (I_39 prm)).mp hmax
  have ho : ∃ m₀ : M, (o78 prm) • m₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : (mk78 0 0 (n78 prm) : (R_78 prm)) = mk78 0 0 0 :=
      (FaithfulSMul.eq_of_smul_eq_smul (α := M)
        (fun m => by rw [hcon m, zero_smul]) : (o78 prm) = (0 : (R_78 prm))).trans mk78_zero.symm
    exact n78_ne_zero (mk78_eq_iff.mp h0).2.2
  obtain ⟨m₀, hm₀⟩ := ho
  set w : M := (o78 prm) • m₀ with hw
  -- `M = I_39` annihilates `w`
  have hIw : ∀ q ∈ (I_39 prm), (q : Q_78) • w = 0 := by
    intro q hq
    rw [hw, qsmul_def (prm := prm), smul_smul, s78_of_mem hq]
    rw [show (o78 prm) = mk78 0 0 (n78 prm) from rfl, mk78_mul_mk78]
    simp [R_78N_smul_eq_zero_of_mem hq]
  -- hence `ann_Q(w) = I_39` exactly
  have hann : ∀ s : Q_78, s • w = 0 → s ∈ (I_39 prm) := by
    intro s hs
    by_contra hsI
    obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hsI
    refine hm₀ ?_
    calc w = (1 : Q_78) • w := (one_smul _ _).symm
      _ = (y * s + i) • w := by rw [hyi]
      _ = y • (s • w) + i • w := by rw [add_smul, mul_smul]
      _ = 0 := by rw [hs, hIw i hi, smul_zero, add_zero]
  -- `w ∉ M · M`
  have hwN : w ∉ ((I_39 prm) • (⊤ : Submodule Q_78 M)) := by
    intro hmem
    have key : ∀ x ∈ ((I_39 prm) • (⊤ : Submodule Q_78 M)), ∃ s : Q_78, s ∉ (I_39 prm) ∧ s • x = 0 := by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr u _
        refine ⟨1 - r, ?_, ?_⟩
        · intro hc
          refine (I_39_ne_top (prm := prm)) (Ideal.eq_top_iff_one _ |>.mpr ?_)
          simpa using (I_39 prm).add_mem hc hr
        · rw [smul_smul, show (1 - r) * r = 0 by rw [sub_mul, one_mul, Q_78_sq, sub_self],
            zero_smul]
      · rintro x y ⟨s₁, hs₁, hx₁⟩ ⟨s₂, hs₂, hy₂⟩
        refine ⟨s₁ * s₂, ?_, ?_⟩
        · intro hc
          rcases (hmax.isPrime).mem_or_mem hc with h | h
          exacts [hs₁ h, hs₂ h]
        · have e1 : (s₁ * s₂) • x = s₂ • (s₁ • x) := by rw [mul_comm, mul_smul]
          have e2 : (s₁ * s₂) • y = s₁ • (s₂ • y) := by rw [mul_smul]
          rw [smul_add, e1, e2, hx₁, hy₂, smul_zero, smul_zero, add_zero]
    obtain ⟨s, hsI, hsw⟩ := key w hmem
    exact hsI (hann s hsw)
  -- a functional on `M/M·M` hitting `w`
  have hwbar : (Submodule.Quotient.mk w : M ⧸ ((I_39 prm) • (⊤ : Submodule Q_78 M))) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact hwN
  obtain ⟨lam, hlam⟩ := exists_functional_eq_one (K := (A_39 prm))
    (V := M ⧸ ((I_39 prm) • (⊤ : Submodule Q_78 M))) hfield hwbar
  set Λ : M → (A_39 prm) := fun m => lam (Submodule.Quotient.mk m) with hΛ
  have hΛadd : ∀ m m' : M, Λ (m + m') = Λ m + Λ m' := by
    intro m m'; rw [hΛ]; simp
  have hΛsmul : ∀ (q : Q_78) (m : M), Λ (q • m) = (Ideal.Quotient.mk (I_39 prm) q) * Λ m := by
    intro q m
    change lam (Submodule.Quotient.mk (q • m)) = _
    rw [show (Submodule.Quotient.mk (q • m) : M ⧸ ((I_39 prm) • (⊤ : Submodule Q_78 M)))
        = (Ideal.Quotient.mk (I_39 prm) q) • (Submodule.Quotient.mk m : M ⧸ ((I_39 prm) • (⊤ : Submodule Q_78 M))) from rfl,
      map_smul, smul_eq_mul]
  -- the two structure constants of the map
  have hstep : ∀ (t : (R_78 prm)) (m : M),
      Λ ((o78 prm) • (t • m)) = t.fst.2 * Λ ((o78 prm) • m) ∧
      (R_78N.of (Λ ((e78 prm) • (t • m))) : (R_78N prm))
        = t.fst.1 • (R_78N.of (Λ ((e78 prm) • m)) : (R_78N prm))
          + (op (Λ ((o78 prm) • m)) : (D_78 prm)ᵐᵒᵖ) • t.snd.val := by
    intro t m
    obtain ⟨bt, hbt⟩ := Ideal.Quotient.mk_surjective (I := (I_39 prm)) t.fst.2
    obtain ⟨nt, hnt⟩ := Ideal.Quotient.mk_surjective (I := (I_39 prm)) t.snd.val.val
    have hoT : (o78 prm) * t = (s78 prm) bt * (o78 prm) := by
      rw [show (o78 prm) = mk78 0 0 (n78 prm) from rfl, R_78_mul, s78_apply, mk78_mul_mk78]
      simp only [mk78_fst, mk78_snd_val]
      refine mk78_eq_iff.mpr ⟨by simp, by simp, R_78N_val_inj ?_⟩
      simp [R_78N_val_smul, R_78N_val_op_smul, hbt]
    have heT : (e78 prm) * t = (s78 prm) t.fst.1 * (e78 prm) + (s78 prm) nt * (o78 prm) := by
      rw [show (e78 prm) = mk78 1 0 0 from rfl, R_78_mul, s78_apply, s78_apply,
        show (o78 prm) = mk78 0 0 (n78 prm) from rfl, mk78_mul_mk78, mk78_mul_mk78, mk78_add]
      simp only [mk78_fst, mk78_snd_val]
      refine mk78_eq_iff.mpr ⟨by simp, by simp, R_78N_val_inj ?_⟩
      simp [R_78N_val_smul, hnt]
    refine ⟨?_, ?_⟩
    · rw [smul_smul, hoT, ← smul_smul, ← qsmul_def (prm := prm), hΛsmul, hbt]
    · refine R_78N_val_inj ?_
      rw [smul_smul, heT, add_smul, ← smul_smul, ← smul_smul, ← qsmul_def (prm := prm),
        ← qsmul_def (prm := prm), hΛadd, hΛsmul, hΛsmul, hnt]
      simp only [R_78N_val_add, R_78N_val_smul, R_78N_val_op_smul, R_78N.val_of]
      ring_nf
  obtain ⟨φ, hφ⟩ : ∃ φ : M →ₗ[R_78 prm] (R_78 prm),
      ∀ m, φ m = mk78 0 (Λ ((o78 prm) • m)) (R_78N.of (Λ ((e78 prm) • m))) :=
    ⟨{ toFun := fun m => mk78 0 (Λ ((o78 prm) • m)) (R_78N.of (Λ ((e78 prm) • m)))
       map_add' := fun m m' => by
         rw [smul_add, smul_add, hΛadd, hΛadd, mk78_add, zero_add]
         rfl
       map_smul' := fun t m => by
         simp only [RingHom.id_apply, smul_eq_mul]
         rw [R_78_mul]
         simp only [mk78_fst, mk78_snd_val]
         exact mk78_eq_iff.mpr ⟨by simp, (hstep t m).1, (hstep t m).2⟩ }, fun _ => rfl⟩
  refine ⟨φ, fun b n => ⟨(mk78 0 b n) • m₀, ?_⟩⟩
  have hΛw : Λ w = 1 := hlam
  have hφm₀ : φ m₀ = mk78 0 1 (R_78N.of (Λ ((e78 prm) • m₀))) := by
    rw [hφ, ← hw, hΛw]
  rw [map_smul, smul_eq_mul, hφm₀, mk78_mul_mk78]
  simp

end Modules

/-- **`R_78` is left FPF** (DART's `RING_000078 × PROP_000079`, `has_on_left = true`).

Let `N` be a finitely generated faithful left `R_78`-module.  Writing `T = [[Q,S],[0,D]]`,
`e = [[1,0],[0,0]]` and `f = [[0,0],[0,1]]`, one has `T = Te ⊕ Tf` as left modules, so it is
enough to cover the two corners:

* `Te ≅ Q`: `N` is finitely generated and faithful **over `Q`** through the unital section
  `s : Q → T`, `Q = ∏F₂` is FPF, and every `Q`-functional on `N` is automatically `T`-linear
  into `Q` (`theta_smul`), because `Tf` and the off-diagonal are annihilated by the ideal `M`
  and `ann_Q(M) = 0`.  See `exists_corner_surj`.
* `Tf`: see `exists_offdiag_surj`. -/
@[dart_ring_property]
theorem P_79_left_R_78 (prm : R_78.Param) : P_79.left (R_78 prm) := by
  intro N _ _ hfin hfaith
  have := hfin
  have := hfaith
  obtain ⟨p, Ξ₁, hΞ₁⟩ := exists_corner_surj (prm := prm) (M := N)
  obtain ⟨φ, hφ⟩ := exists_offdiag_surj (prm := prm) (M := N)
  refine ⟨p + 1, Ξ₁ ∘ₗ (LinearMap.pi fun j : Fin p =>
      LinearMap.proj (R := (R_78 prm)) (φ := fun _ : Fin (p + 1) => N) j.castSucc)
    + φ ∘ₗ LinearMap.proj (R := (R_78 prm)) (φ := fun _ : Fin (p + 1) => N) (Fin.last p), ?_⟩
  intro t
  obtain ⟨v, hv⟩ := hΞ₁ t.fst.1
  obtain ⟨m, hm⟩ := hφ t.fst.2 t.snd.val
  refine ⟨Fin.snoc v m, ?_⟩
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
    Fin.snoc_last]
  have hres : (LinearMap.pi fun j : Fin p =>
      LinearMap.proj (R := (R_78 prm)) (φ := fun _ : Fin (p + 1) => N) j.castSucc)
      (Fin.snoc v m) = v := by
    funext j; simp
  rw [hres, hv, hm, mk78_add, add_zero, zero_add, zero_add]
  exact mk78_fst_snd t


/-! ### The right-hand refutation: `e · R_78` is a f.g. faithful non-generator -/

theorem e78_mul_self : (e78 prm) * (e78 prm) = (e78 prm) := by
  rw [show (e78 prm) = mk78 1 0 0 from rfl, mk78_mul_mk78]; simp

theorem e78_mul_o78 : (e78 prm) * (o78 prm) = (o78 prm) := by
  rw [show (e78 prm) = mk78 1 0 0 from rfl, show (o78 prm) = mk78 0 0 (n78 prm) from rfl, mk78_mul_mk78]; simp

/-- `x = 0` as soon as `e·x = 0` and `[[0,1],[0,0]]·x = 0`: the first kills the first column and
the off-diagonal entry, the second kills the `(2,2)`-entry because `S_D` is faithful. -/
theorem eq_zero_of_e78_o78 {x : (R_78 prm)} (h1 : (e78 prm) * x = 0) (h2 : (o78 prm) * x = 0) : x = 0 := by
  rw [show (e78 prm) = mk78 1 0 0 from rfl, R_78_mul] at h1
  rw [show (o78 prm) = mk78 0 0 (n78 prm) from rfl, R_78_mul] at h2
  simp only [mk78_fst, mk78_snd_val] at h1 h2
  obtain ⟨ha, -, hn⟩ := mk78_eq_zero_iff.mp h1
  obtain ⟨-, -, hb⟩ := mk78_eq_zero_iff.mp h2
  rw [one_mul] at ha
  have hb' : x.fst.2 = 0 := by
    have := congrArg R_78N.val hb
    simpa [R_78N_val_op_smul] using this
  have hn' : x.snd.val = 0 := by simpa using hn
  conv_lhs => rw [← mk78_fst_snd x]
  rw [ha, hb', hn', mk78_zero]

/-- `u = op e`: the generator of the right ideal `e·R_78`, read inside `R_78ᵐᵒᵖ`. -/
noncomputable def u78 (prm : R_78.Param) : (R_78 prm)ᵐᵒᵖ := op (e78 prm)
/-- `op [[0,1],[0,0]]`, the second element needed to see that `e·R_78` is faithful. -/
noncomputable def w78 (prm : R_78.Param) : (R_78 prm)ᵐᵒᵖ := op (o78 prm)

theorem u78_mul_self : (u78 prm) * (u78 prm) = (u78 prm) := by rw [u78, ← op_mul, e78_mul_self]

/-- The right ideal `e · R_78`, as a left `R_78ᵐᵒᵖ`-module. -/
abbrev Mod78 (prm : R_78.Param) : Type := ↥(Ideal.span ({(u78 prm)} : Set (R_78 prm)ᵐᵒᵖ))

theorem u78_mem : (u78 prm) ∈ Ideal.span ({(u78 prm)} : Set (R_78 prm)ᵐᵒᵖ) :=
  Submodule.mem_span_singleton_self (u78 prm)

theorem w78_mem : (w78 prm) ∈ Ideal.span ({(u78 prm)} : Set (R_78 prm)ᵐᵒᵖ) := by
  refine Submodule.mem_span_singleton.mpr ⟨op (o78 prm), ?_⟩
  rw [smul_eq_mul, u78, ← op_mul, e78_mul_o78]
  rfl

instance : Module.Finite (R_78 prm)ᵐᵒᵖ (Mod78 prm) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (u78 prm))

theorem coe_smul (r : (R_78 prm)ᵐᵒᵖ) (m : (Mod78 prm)) : ((r • m : (Mod78 prm)) : (R_78 prm)ᵐᵒᵖ) = r * (m : (R_78 prm)ᵐᵒᵖ) := rfl

instance : FaithfulSMul (R_78 prm)ᵐᵒᵖ (Mod78 prm) := by
  refine ⟨fun {r₁ r₂} h => ?_⟩
  have key : ∀ z (hz : z ∈ Ideal.span ({(u78 prm)} : Set (R_78 prm)ᵐᵒᵖ)), (r₁ - r₂) * z = 0 := by
    intro z hz
    have h2 : ((r₁ • (⟨z, hz⟩ : (Mod78 prm)) : (Mod78 prm)) : (R_78 prm)ᵐᵒᵖ)
        = ((r₂ • (⟨z, hz⟩ : (Mod78 prm)) : (Mod78 prm)) : (R_78 prm)ᵐᵒᵖ) := by rw [h ⟨z, hz⟩]
    rw [coe_smul, coe_smul] at h2
    rw [sub_mul, h2, sub_self]
  have h1 : (e78 prm) * (r₁ - r₂).unop = 0 := by
    have hk' : ((r₁ - r₂) * (u78 prm)).unop = 0 := by rw [key (u78 prm) u78_mem]; rfl
    rwa [u78, unop_mul, unop_op] at hk'
  have h2 : (o78 prm) * (r₁ - r₂).unop = 0 := by
    have hk' : ((r₁ - r₂) * (w78 prm)).unop = 0 := by rw [key (w78 prm) w78_mem]; rfl
    rwa [w78, unop_mul, unop_op] at hk'
  have hsub : r₁ - r₂ = 0 := by
    conv_lhs => rw [show (r₁ - r₂) = op ((r₁ - r₂).unop) from rfl]
    rw [eq_zero_of_e78_o78 h1 h2]
    rfl
  exact sub_eq_zero.mp hsub

/-- The `(2,2)`-entry, as an additive map on `R_78ᵐᵒᵖ`.  It vanishes on the two-sided ideal
`R e R` and is `1` at `1`, which is what obstructs `e·R_78` from being a generator. -/
noncomputable def chi : (R_78 prm)ᵐᵒᵖ →+ (D_78 prm) where
  toFun z := (z.unop : (R_78 prm)).fst.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem chi_one : chi (prm := prm) 1 = 1 := rfl

theorem chi_mul_u78_mul (a c : (R_78 prm)ᵐᵒᵖ) : chi (a * (u78 prm) * c) = 0 := by
  change ((a * (u78 prm) * c).unop : (R_78 prm)).fst.2 = 0
  rw [unop_mul, unop_mul, u78, unop_op, R_78_fst_mul, R_78_fst_mul,
    show ((e78 prm) : (R_78 prm)).fst = (1, 0) from mk78_fst 1 0 0]
  simp

/-- **`R_78` is not right FPF** (DART's `RING_000078 × PROP_000079`, `has_on_right = false`).

`M = e·R_78` (`e = [[1,0],[0,0]]`) is cyclic, and faithful: `[[q,s],[0,0]]·[[a,n],[0,b]] = 0` for
all `q, s` forces `a = n = 0` (take `q = 1`) and then `s·b = 0` for all `s ∈ S`, i.e. `b = 0`,
because `S` is a faithful right `D`-module (indeed `S_D ≅ D_D`).  But every `R_78`-linear
`g : M → R_78` has `g(x) = g(e)·x ∈ ReR`, and `ReR = [[Q,S],[0,0]]` is a *proper* two-sided ideal
(its `(2,2)`-entry is always `0`), so no finite family of such maps can hit `1`. -/
@[dart_ring_property]
theorem not_P_79_right_R_78 (prm : R_78.Param) : ¬ P_79.right (R_78 prm) := by
  intro hFPF
  obtain ⟨n, f, hf⟩ := hFPF (Mod78 prm) inferInstance inferInstance
  obtain ⟨v, hv⟩ := hf 1
  set g : Fin n → ((Mod78 prm) →ₗ[(R_78 prm)ᵐᵒᵖ] (R_78 prm)ᵐᵒᵖ) :=
    fun j => f ∘ₗ LinearMap.single (R_78 prm)ᵐᵒᵖ (fun _ : Fin n => (Mod78 prm)) j with hg
  have hsum : ∑ j, g j (v j) = 1 := by
    have hh : ∑ j, f (Pi.single j (v j)) = f (∑ j, Pi.single j (v j)) := (map_sum f _ _).symm
    simpa [hg, Finset.univ_sum_single, hv] using hh
  have hz : ∀ j, chi (g j (v j)) = 0 := by
    intro j
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (v j).property
    have hvj : v j = r • (⟨(u78 prm), u78_mem⟩ : (Mod78 prm)) := by
      apply Subtype.ext
      rw [coe_smul]
      simpa [smul_eq_mul] using hr.symm
    have hu : (⟨(u78 prm), u78_mem⟩ : (Mod78 prm)) = (u78 prm) • (⟨(u78 prm), u78_mem⟩ : (Mod78 prm)) := by
      apply Subtype.ext
      rw [coe_smul]
      simp [u78_mul_self]
    have hgj : g j (v j) = r * ((u78 prm) * (g j ⟨(u78 prm), u78_mem⟩)) := by
      rw [hvj, map_smul, smul_eq_mul]
      congr 1
      conv_lhs => rw [hu]
      rw [map_smul, smul_eq_mul]
    rw [hgj, ← mul_assoc]
    exact chi_mul_u78_mul r _
  have hchi : chi (1 : (R_78 prm)ᵐᵒᵖ) = 0 := by
    rw [← hsum, map_sum]
    simp [hz]
  rw [chi_one] at hchi
  exact one_ne_zero hchi

end R_78.FPF

end DartLean
