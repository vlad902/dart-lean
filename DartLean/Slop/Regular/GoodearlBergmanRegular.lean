module

public import DartLean.Slop.Regular.GoodearlBergman
public import DartLean.Slop.Regular.RegularIdeal
public import DartLean.Slop.Regular.EndVonNeumannRegular
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.HahnSeries.Summable

@[expose] public section

namespace DartLean

universe u v

/-! # Regularity of Bergman's ring `Q = R + J` and of its subring `R = R₁ ∩ R₂`

Goodearl, *Von Neumann Regular Rings*, Pitman, 1979, Example 5.12
(p. 54) — the construction is set up in `DartLean/Slop/Regular/GoodearlBergman.lean`; this file proves the
two regularity statements of that example:

* `GoodearlBergman.isVonNeumannRegular_Rsub` — `R = R₁ ∩ R₂` (DaRT's `RING_000082`) is von
  Neumann regular;
* `GoodearlBergman.isVonNeumannRegular_Qsub` — `Q = R + J` (DaRT's `RING_000081`) is von Neumann
  regular.

Both run through `isVonNeumannRegular_of_quotient` (Goodearl, Lemma 1.3, already in
`DartLean/Slop/Regular/RegularIdeal.lean`) applied to the kernel of `ψ`:

* `ψ` is a ring map into the field `K = F((t))` (`GoodearlBergman.psiHom`), and it is already
  **surjective on `R`**: `mulSplit a = p_T ∘ (a ·) ∘ p_T + p_V ∘ (a ·) ∘ p_V` is an element of
  `R₁ ∩ R₂` with `ψ = a` for every `a ∈ K`.  So `R/ker ψ ≅ Q/ker ψ ≅ K` is a field, hence regular
  — this replaces Goodearl's detour through the ring `S` of his Example 4.26 (whose regularity is
  proved by exactly the same two steps one level down).
* `ker ψ` is a regular ideal in both rings.  Its elements have **finite rank**
  (`GoodearlBergman.isJ_of_mem_Rsub_of_psi_eq_zero`), and for a finite-rank `x` a quasi-inverse
  that again lies in the ring is assembled from three pieces:
  * any quasi-inverse `g` of `x` in `End_F(K)` (which is regular, `EndVNR`);
  * a projection `π` that is the identity on the finite-dimensional `range x` and kills `tᵏT`
    for a `k` with `range x ⊓ tᵏT = 0` (`GoodearlBergman.exists_Tge_disjoint`) — this is what
    makes `g * x * g * π` kill `tᵏT`, i.e. lie in `J`;
  * for `R` (not for `Q`) a further conjugation by the projections `p_T`, `p_V` of `K = T ⊕ V`,
    which is harmless because every element of `R₁` *commutes* with `p_V`
    (`GoodearlBergman.projV_comm`), and which restores `x(V) ⊆ V`, `x(T) ⊆ T`.

`DartLean/Slop/Rings/R_82/Properties.lean` and the two `Subsets.lean` files are the DaRT cells this
feeds. -/

/-! ## Two general lemmas -/

section General

variable {F : Type u} [Field F] {W : Type v} [AddCommGroup W] [Module F W]

/-- Given two disjoint subspaces `U`, `D` of a vector space, there is an endomorphism which is the
identity on `U` and kills `D`: the composite `W → W ⧸ D → U → W`, where the middle map is a left
inverse of the (injective, because `U ⊓ D = ⊥`) map `U → W ⧸ D`. -/
theorem exists_end_eq_id_on_of_disjoint {U D : Submodule F W} (h : Disjoint U D) :
    ∃ π : Module.End F W, (∀ u ∈ U, π u = u) ∧ ∀ d ∈ D, π d = 0 := by
  set m : U →ₗ[F] (W ⧸ D) := D.mkQ ∘ₗ U.subtype with hm
  have hker : LinearMap.ker m = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ hzero
    have : y ∈ D := by
      have : D.mkQ y = 0 := hzero
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact Subtype.ext (h.le_bot ⟨hy, this⟩)
  obtain ⟨L, hL⟩ := m.exists_leftInverse_of_injective hker
  refine ⟨U.subtype ∘ₗ L ∘ₗ D.mkQ, fun y hy => ?_, fun d hd => ?_⟩
  · have : L (m ⟨y, hy⟩) = ⟨y, hy⟩ := LinearMap.congr_fun hL ⟨y, hy⟩
    simpa [hm] using congrArg (Subtype.val) this
  · have : D.mkQ d = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hd
    simp [this]

end General

section Jac

variable {R : Type u} [Ring R]

/-- A von Neumann regular ring is semiprimitive.  If `x ∈ J(R)` and `x = x * y * x`, then
`e = y * x` is an idempotent in `J(R)`, so `R * (1 - e) = R` (otherwise a maximal left ideal would
contain both `1 - e` and `e`), and `a * (1 - e) = 1` gives `e = a * (1 - e) * e = 0`; hence
`x = x * e = 0`. -/
theorem jacobson_eq_bot_of_isVonNeumannRegular (h : IsVonNeumannRegular R) :
    Ring.jacobson R = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, hy⟩ := h x
  set e : R := y * x with he
  have hej : e ∈ Ring.jacobson R := Ideal.mul_mem_left _ y hx
  have hidem : e * e = e := by
    calc e * e = y * (x * y * x) := by rw [he]; noncomm_ring
      _ = y * x := by rw [← hy]
      _ = e := rfl
  have htop : Ideal.span ({1 - e} : Set R) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have h1 : (1 - e) ∈ M := hle (Ideal.subset_span rfl)
    have h2 : e ∈ M := by
      have := Ring.jacobson_eq_sInf_isMaximal (R := R) ▸ hej
      exact (Submodule.mem_sInf.mp this) M hM
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by simpa using M.add_mem h1 h2))
  have hone : (1 : R) ∈ Ideal.span ({1 - e} : Set R) := htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hone
  have hae : a * (1 - e) = 1 := by simpa [smul_eq_mul] using ha
  have hzero : e = 0 := by
    calc e = (a * (1 - e)) * e := by rw [hae, one_mul]
      _ = a * (e - e * e) := by noncomm_ring
      _ = 0 := by rw [hidem]; simp
  have : x = 0 := by
    calc x = x * y * x := hy
      _ = x * e := by rw [he, mul_assoc]
      _ = 0 := by rw [hzero, mul_zero]
  simp [this]

/-- **Regularity from a surjection onto a regular ring with regular kernel.**  A packaged form of
`isVonNeumannRegular_of_quotient` (Goodearl, Lemma 1.3): no quotient ring needs to be exhibited,
only a surjective ring map whose target is regular and whose kernel elements have quasi-inverses
in `R`. -/
theorem isVonNeumannRegular_of_surjective_of_ker {S : Type v} [Ring S] (f : R →+* S)
    (hsurj : Function.Surjective f) (hS : IsVonNeumannRegular S)
    (hker : ∀ y : R, f y = 0 → ∃ z : R, y * z * y = y) : IsVonNeumannRegular R := by
  refine isVonNeumannRegular_of_quotient (B := RingHom.ker f) (fun y hy => hker y hy) ?_
  have hiso : (R ⧸ RingHom.ker f) ≃+* S := RingHom.quotientKerEquivOfSurjective hsurj
  intro q
  obtain ⟨z, hz⟩ := hS (hiso q)
  refine ⟨hiso.symm z, ?_⟩
  have := congrArg hiso.symm hz
  simpa using this

end Jac


namespace GoodearlBergman

/-! ## Truncation, the splitting `K = V ⊕ T`, and finite-dimensionality -/

variable (F : Type u) [Field F]

/-- `Tlt c`: the Laurent series with no coefficients in degrees `≥ c`.  `Tlt 0` is `V`
(`Tlt_zero_eq_V`), and `Tge d ⊓ Tlt c` is the (finite-dimensional) space of series supported in
`[d, c)`. -/
def Tlt (c : ℤ) : Submodule F (K F) where
  carrier := {x | ∀ i : ℤ, c ≤ i → x.coeff i = 0}
  add_mem' hx hy i hi := by simp [HahnSeries.coeff_add, hx i hi, hy i hi]
  zero_mem' i _ := HahnSeries.coeff_zero
  smul_mem' r x hx i hi := by simp [HahnSeries.coeff_smul, hx i hi]

variable {F}

theorem mem_Tlt {x : K F} {c : ℤ} : x ∈ Tlt F c ↔ ∀ i : ℤ, c ≤ i → x.coeff i = 0 := Iff.rfl

theorem Tlt_zero_eq_V : Tlt F 0 = V F := by
  rw [V_eq]; rfl

theorem Tlt_monotone {c c' : ℤ} (h : c ≤ c') : Tlt F c ≤ Tlt F c' := by
  intro x hx i hi
  exact hx i (le_trans h hi)

/-- The space of Laurent series supported in `[d, c)` is finite-dimensional: a series in it is
determined by its finitely many coefficients on `Finset.Ico d c`. -/
theorem finiteDimensional_Tge_inf_Tlt (d c : ℤ) :
    FiniteDimensional F ↥(Tge F d ⊓ Tlt F c) := by
  classical
  let φ : ↥(Tge F d ⊓ Tlt F c) →ₗ[F] ((Finset.Ico d c) → F) :=
    { toFun := fun x i => (x : K F).coeff i
      map_add' := fun x y => by funext i; simp [HahnSeries.coeff_add]
      map_smul' := fun r x => by funext i; simp [HahnSeries.coeff_smul] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (HahnSeries.coeff_inj.mp (funext fun i => ?_))
    rcases lt_or_ge i d with hi | hi
    · exact x.property.1 i hi
    · rcases lt_or_ge i c with hi' | hi'
      · have : φ x ⟨i, Finset.mem_Ico.mpr ⟨hi, hi'⟩⟩ = 0 := by rw [hx]; rfl
        exact this
      · exact x.property.2 i hi'
  exact FiniteDimensional.of_injective φ hinj

/-- Every finite-dimensional subspace of `K` misses `tᵏT` for some `k > 0`.  The dimensions
`dim (U ⊓ tⁿT)` are antitone in `n`, so they are eventually constant, and a series lying in
`tⁿT` for *every* `n` is `0`. -/
theorem exists_Tge_disjoint (U : Submodule F (K F)) [FiniteDimensional F U] :
    ∃ k : ℤ, 0 < k ∧ Disjoint U (Tge F k) := by
  classical
  have hfd : ∀ n : ℕ, FiniteDimensional F ↥(U ⊓ Tge F (n : ℤ)) := fun n =>
    Submodule.finiteDimensional_of_le inf_le_left
  set d : ℕ → ℕ := fun n => Module.finrank F ↥(U ⊓ Tge F (n : ℤ)) with hd
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ n, d k₀ ≤ d n := by
    obtain ⟨k₀, hk₀⟩ := Nat.sInf_mem (⟨d 0, 0, rfl⟩ : (Set.range d).Nonempty)
    exact ⟨k₀, fun n => by rw [hk₀]; exact Nat.sInf_le ⟨n, rfl⟩⟩
  have hstab : ∀ n : ℕ, k₀ ≤ n → U ⊓ Tge F (n : ℤ) = U ⊓ Tge F (k₀ : ℤ) := by
    intro n hn
    have hle : U ⊓ Tge F (n : ℤ) ≤ U ⊓ Tge F (k₀ : ℤ) :=
      inf_le_inf_left _ (Tge_antitone (by exact_mod_cast hn))
    have := hfd k₀
    exact Submodule.eq_of_le_of_finrank_le hle (hk₀ n)
  have hbot : U ⊓ Tge F (k₀ : ℤ) = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    have hall : ∀ n : ℕ, k₀ ≤ n → x ∈ Tge F (n : ℤ) := by
      intro n hn
      have : x ∈ U ⊓ Tge F (n : ℤ) := by rw [hstab n hn]; exact hx
      exact this.2
    have : x = 0 := by
      refine HahnSeries.coeff_inj.mp (funext fun i => ?_)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k₀ ≤ n ∧ i < (n : ℤ) := ⟨max k₀ (i.toNat + 1), by omega, by omega⟩
      exact (hall n hn.1) i hn.2
    simp [this]
  refine ⟨max (k₀ : ℤ) 1, by omega, ?_⟩
  rw [disjoint_iff]
  refine le_antisymm (le_trans (inf_le_inf_left _ (Tge_antitone (le_max_left _ _))) hbot.le) bot_le

/-! ## Truncation and the projection onto `V` along `T` -/

variable (F)

/-- Truncation below degree `c`: keep the coefficients in degrees `< c`, kill the rest.  This is
the one construction Goodearl's `K = V ⊕ T` needs; `projV = trunc 0`. -/
noncomputable def trunc (c : ℤ) : E F where
  toFun x := ⟨fun i => if i < c then x.coeff i else 0, x.isPWO_support.mono (by
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    by_cases h : i < c
    · simpa [h] using hi
    · simp [h] at hi)⟩
  map_add' x y := by
    refine HahnSeries.coeff_inj.mp (funext fun i => ?_)
    by_cases h : i < c <;> simp [h, HahnSeries.coeff_add]
  map_smul' r x := by
    refine HahnSeries.coeff_inj.mp (funext fun i => ?_)
    by_cases h : i < c <;> simp [h, HahnSeries.coeff_smul]

variable {F}

theorem trunc_coeff (c i : ℤ) (x : K F) :
    (trunc F c x).coeff i = if i < c then x.coeff i else 0 := rfl

theorem trunc_mem_Tlt (c : ℤ) (x : K F) : trunc F c x ∈ Tlt F c :=
  mem_Tlt.mpr fun i hi => by simp [trunc_coeff, not_lt.mpr hi]

theorem sub_trunc_mem_Tge (c : ℤ) (x : K F) : x - trunc F c x ∈ Tge F c :=
  mem_Tge.mpr fun i hi => by simp [HahnSeries.coeff_sub, trunc_coeff, hi]

theorem trunc_mem_Tge {d : ℤ} (c : ℤ) {x : K F} (hx : x ∈ Tge F d) : trunc F c x ∈ Tge F d :=
  mem_Tge.mpr fun i hi => by rw [trunc_coeff]; split <;> simp [mem_Tge.mp hx i hi]

theorem trunc_eq_self_of_mem_Tlt {c : ℤ} {x : K F} (hx : x ∈ Tlt F c) : trunc F c x = x := by
  refine HahnSeries.coeff_inj.mp (funext fun i => ?_)
  rw [trunc_coeff]
  by_cases h : i < c
  · simp [h]
  · simp [h, mem_Tlt.mp hx i (not_lt.mp h)]

theorem trunc_eq_zero_of_mem_Tge {c : ℤ} {x : K F} (hx : x ∈ Tge F c) : trunc F c x = 0 := by
  refine HahnSeries.coeff_inj.mp (funext fun i => ?_)
  rw [trunc_coeff, HahnSeries.coeff_zero]
  by_cases h : i < c
  · simp [h, mem_Tge.mp hx i h]
  · simp [h]

variable (F)

/-- The projection of `K = V ⊕ T` onto `V` (Goodearl's `p`). -/
noncomputable def projV : E F := trunc F 0

variable {F}

theorem projV_mem_V (x : K F) : projV F x ∈ V F := by
  rw [← Tlt_zero_eq_V]; exact trunc_mem_Tlt 0 x

theorem sub_projV_mem_T (x : K F) : x - projV F x ∈ Tge F 0 := sub_trunc_mem_Tge 0 x

theorem projV_eq_self_of_mem_V {x : K F} (hx : x ∈ V F) : projV F x = x :=
  trunc_eq_self_of_mem_Tlt (by rw [Tlt_zero_eq_V]; exact hx)

theorem projV_eq_zero_of_mem_T {x : K F} (hx : x ∈ Tge F 0) : projV F x = 0 :=
  trunc_eq_zero_of_mem_Tge hx

theorem projV_mem_Tge {d : ℤ} {x : K F} (hx : x ∈ Tge F d) : projV F x ∈ Tge F d :=
  trunc_mem_Tge 0 hx

/-- Every element of `R₁` commutes with the projection `p_V`, because it preserves both summands
of `K = V ⊕ T`. -/
theorem projV_comm {x : E F} (hx : x ∈ R1 F) : projV F * x = x * projV F := by
  refine LinearMap.ext fun z => ?_
  simp only [mul_apply_eq_comp]
  have hsplit : x z = x (projV F z) + x (z - projV F z) := by
    rw [← map_add]; congr 1; abel
  rw [hsplit, map_add, projV_eq_self_of_mem_V (hx.1 _ (projV_mem_V z)),
    projV_eq_zero_of_mem_T (hx.2 _ (sub_projV_mem_T z)), add_zero]

/-! ## `ψ` is surjective already on `R = R₁ ∩ R₂` -/

/-- Multiplication in `K` respects the filtration by `tᵈT`. -/
theorem mul_mem_Tge {a z : K F} {c d : ℤ} (ha : a ∈ Tge F c) (hz : z ∈ Tge F d) :
    a * z ∈ Tge F (c + d) := by
  rw [mem_Tge_iff_orderTop] at ha hz ⊢
  refine le_trans ?_ HahnSeries.orderTop_add_le_mul
  push_cast
  exact add_le_add ha hz

variable (F)

/-- The "block-diagonal" multiplication by `a ∈ K`: `p_T ∘ (a ·) ∘ p_T + p_V ∘ (a ·) ∘ p_V`.  It
preserves `V` and `T` by construction, and it agrees with multiplication by `a` on `tⁿT` for `n`
large, so it lies in `R = R₁ ∩ R₂` with `ψ = a`.  This is what makes `ψ` surjective on `R`. -/
noncomputable def mulSplit (a : K F) : E F :=
  (1 - projV F) * mulLin a * (1 - projV F) + projV F * mulLin a * projV F

variable {F}

theorem mulSplit_apply (a z : K F) :
    mulSplit F a z = (a * (z - projV F z) - projV F (a * (z - projV F z)))
      + projV F (a * projV F z) := by
  simp only [mulSplit, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self, mulLin_apply]

theorem mulSplit_zero : mulSplit F (0 : K F) = 0 := by
  refine LinearMap.ext fun z => ?_
  simp [mulSplit_apply]

theorem mulSplit_mem_R1 (a : K F) : mulSplit F a ∈ R1 F := by
  constructor
  · intro y hy
    rw [mulSplit_apply, projV_eq_self_of_mem_V hy, sub_self, mul_zero, map_zero, sub_zero,
      zero_add]
    exact projV_mem_V _
  · intro y hy
    rw [mulSplit_apply, projV_eq_zero_of_mem_T hy, sub_zero, mul_zero, map_zero, add_zero]
    exact sub_projV_mem_T _

theorem self_mem_Tge_order (a : K F) : a ∈ Tge F a.order :=
  mem_Tge.mpr fun _ hi => HahnSeries.coeff_eq_zero_of_lt_order hi

/-- `mulSplit a` agrees with multiplication by `a` far enough down the filtration, and differs
from it by something bounded below: it lies in `R₂` with `ψ = a`. -/
theorem mulSplit_isR2At (a : K F) : IsR2At (mulSplit F a) a (max 1 (-a.order)) := by
  set n : ℤ := max 1 (-a.order) with hn
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn2 : -a.order ≤ n := le_max_right _ _
  refine ⟨by omega, fun y hy => ?_, fun y => ?_⟩
  · have hyT : y ∈ Tge F 0 := Tge_antitone (by omega) hy
    have hay : a * y ∈ Tge F 0 :=
      Tge_antitone (by omega) (mul_mem_Tge (self_mem_Tge_order a) hy)
    rw [mulSplit_apply, projV_eq_zero_of_mem_T hyT, sub_zero, mul_zero, map_zero, add_zero,
      projV_eq_zero_of_mem_T hay, sub_zero]
  · have h1' : a * (y - projV F y) ∈ Tge F a.order := by
      simpa using mul_mem_Tge (self_mem_Tge_order a) (sub_projV_mem_T y)
    have h1 : projV F (a * (y - projV F y)) ∈ Tge F (-n) :=
      Tge_antitone (show -n ≤ a.order by omega) (projV_mem_Tge h1')
    have h2 : a * projV F y - projV F (a * projV F y) ∈ Tge F (-n) :=
      Tge_antitone (show (-n : ℤ) ≤ 0 by omega) (sub_projV_mem_T (a * projV F y))
    have hrw : mulSplit F a y - a * y
        = -projV F (a * (y - projV F y)) - (a * projV F y - projV F (a * projV F y)) := by
      rw [mulSplit_apply]; ring
    rw [hrw]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ h1) h2

theorem mulSplit_mem_R2 (a : K F) : IsR2 (mulSplit F a) := ⟨a, _, mulSplit_isR2At a⟩

theorem mulSplit_mem_Rsub (a : K F) : mulSplit F a ∈ Rsub F :=
  ⟨mulSplit_mem_R1 a, mulSplit_mem_R2 a⟩

theorem psi_mulSplit (a : K F) : psi (mulSplit F a) = a := psi_eq (mulSplit_isR2At a)

/-! ## `ψ` as a ring map -/

variable (F)

/-- `ψ : R₂ → K` as a ring homomorphism (Goodearl: "`ψ` is a ring map of `R₂` into `K`"). -/
noncomputable def psiHom : ↥(R2 F) →+* K F where
  toFun x := psi (x : E F)
  map_one' := psi_eq isR2At_one
  map_zero' := psi_eq isR2At_zero
  map_add' x y := by
    obtain ⟨n, hn⟩ := exists_isR2At_psi (mem_R2.mp x.property)
    obtain ⟨m, hm⟩ := exists_isR2At_psi (mem_R2.mp y.property)
    exact psi_eq (F := F) (x := ((x : E F) + (y : E F))) (hn.add hm)
  map_mul' x y := by
    obtain ⟨n, hn⟩ := exists_isR2At_psi (mem_R2.mp x.property)
    obtain ⟨m, hm⟩ := exists_isR2At_psi (mem_R2.mp y.property)
    obtain ⟨N, hN⟩ := hn.mul hm
    exact psi_eq (F := F) (x := ((x : E F) * (y : E F))) hN

theorem psiHom_apply (x : ↥(R2 F)) : psiHom F x = psi (x : E F) := rfl

/-- `ψ` on `R = R₁ ∩ R₂`. -/
noncomputable def psiR : ↥(Rsub F) →+* K F := (psiHom F).comp (Subring.inclusion Rsub_le_R2)

/-- `ψ` on `Q = R + J`. -/
noncomputable def psiQ : ↥(Qsub F) →+* K F := (psiHom F).comp (Subring.inclusion Qsub_le_R2)

variable {F}

theorem psiR_apply (x : ↥(Rsub F)) : psiR F x = psi (x : E F) := rfl

theorem psiQ_apply (x : ↥(Qsub F)) : psiQ F x = psi (x : E F) := rfl

theorem psiR_surjective : Function.Surjective (psiR F) := fun a =>
  ⟨⟨mulSplit F a, mulSplit_mem_Rsub a⟩, psi_mulSplit a⟩

theorem psiQ_surjective : Function.Surjective (psiQ F) := fun a =>
  ⟨⟨mulSplit F a, Rsub_le_Qsub (mulSplit_mem_Rsub a)⟩, psi_mulSplit a⟩


/-! ## `ker ψ` consists of finite-rank maps -/

theorem psi_add {x y : E F} (hx : IsR2 x) (hy : IsR2 y) : psi (x + y) = psi x + psi y := by
  obtain ⟨n, hn⟩ := exists_isR2At_psi hx
  obtain ⟨m, hm⟩ := exists_isR2At_psi hy
  exact psi_eq (hn.add hm)

theorem mem_Qsub_of_isJ {x : E F} (h : IsJ x) : x ∈ Qsub F :=
  ⟨0, zero_mem _, x, h, by rw [zero_add]⟩

/-- **An element of `R` killed by `ψ` lies in `J`.**  Goodearl: it kills `tⁿT`, so its restriction
to `T` factors through the `n`-dimensional `T/tⁿT`; and it maps `V` into `V ∩ t⁻ⁿT`, which is
`n`-dimensional.  So its range is finite-dimensional. -/
theorem isJ_of_mem_Rsub_of_psi_eq_zero {x : E F} (hx : x ∈ Rsub F) (h0 : psi x = 0) : IsJ x := by
  obtain ⟨n, hn⟩ := exists_isR2At_psi (mem_R2.mp (Rsub_le_R2 hx))
  rw [h0] at hn
  obtain ⟨hnpos, hkill, hrange⟩ := hn
  have hkill' : ∀ y ∈ Tge F n, x y = 0 := fun y hy => by rw [hkill y hy, zero_mul]
  have hrange' : ∀ y : K F, x y ∈ Tge F (-n) := fun y => by
    have h := hrange y; rwa [zero_mul, sub_zero] at h
  refine ⟨?_, n, hnpos, hkill'⟩
  have hV : Submodule.map x (V F) ≤ Tge F (-n) ⊓ Tlt F 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hrange' z, by rw [Tlt_zero_eq_V]; exact hx.1.1 z hz⟩
  have hT : Submodule.map x (Tge F 0) ≤ Submodule.map x (Tge F 0 ⊓ Tlt F n) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨trunc F n z, ⟨trunc_mem_Tge n hz, trunc_mem_Tlt n z⟩, ?_⟩
    have h := hkill' _ (sub_trunc_mem_Tge n z)
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have : FiniteDimensional F ↥(Tge F (-n) ⊓ Tlt F 0) := finiteDimensional_Tge_inf_Tlt _ _
  have hfdV : FiniteDimensional F ↥(Submodule.map x (V F)) :=
    Submodule.finiteDimensional_of_le hV
  have : FiniteDimensional F ↥(Tge F 0 ⊓ Tlt F n) := finiteDimensional_Tge_inf_Tlt _ _
  have : FiniteDimensional F ↥(Submodule.map x (Tge F 0 ⊓ Tlt F n)) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (((Submodule.fg_iff_finiteDimensional _).mpr inferInstance).map x)
  have hfdT : FiniteDimensional F ↥(Submodule.map x (Tge F 0)) :=
    Submodule.finiteDimensional_of_le hT
  have hle : LinearMap.range x ≤ Submodule.map x (V F) ⊔ Submodule.map x (Tge F 0) := by
    rintro _ ⟨z, rfl⟩
    have hz : x z = x (projV F z) + x (z - projV F z) := by
      rw [← map_add]; congr 1; abel
    rw [hz]
    exact Submodule.add_mem_sup ⟨projV F z, projV_mem_V z, rfl⟩
      ⟨z - projV F z, sub_projV_mem_T z, rfl⟩
  have : FiniteDimensional F ↥(Submodule.map x (V F) ⊔ Submodule.map x (Tge F 0)) :=
    Submodule.finiteDimensional_sup _ _
  exact Submodule.finiteDimensional_of_le hle

/-- The same for `Q = R + J`: `ψ` kills exactly `J` there (Goodearl's `J = Q ∩ ker ψ`). -/
theorem isJ_of_mem_Qsub_of_psi_eq_zero {x : E F} (hx : x ∈ Qsub F) (h0 : psi x = 0) : IsJ x := by
  obtain ⟨r, hr, j, hj, rfl⟩ := hx
  have hpsi : psi r = 0 := by
    have := psi_add (Rsub_le_R2 hr) hj.isR2
    rw [h0, hj.psi_eq_zero, add_zero] at this
    exact this.symm
  exact (isJ_of_mem_Rsub_of_psi_eq_zero hr hpsi).add hj


/-! ## Quasi-inverses inside `J`, inside `Q`, and inside `R` -/

theorem projV_idem : projV F * projV F = projV F :=
  LinearMap.ext fun z => projV_eq_self_of_mem_V (projV_mem_V z)

/-- **A finite-rank endomorphism of `K` has a quasi-inverse in `J`.**  Take any quasi-inverse `g`
of `x` in the (regular) ring `End_F(K)`, and a projection `π` which is the identity on the
finite-dimensional `range x` and kills `tᵏT` for a `k` with `range x ⊓ tᵏT = 0`.  Then
`g * x * g * π` kills `tᵏT`, has range inside `g (range x)` — so it lies in `J` — and
`x * (g * x * g * π) * x = x` because `π * x = x`. -/
theorem exists_quasiInverse_isJ {x : E F} (hfd : FiniteDimensional F ↥(LinearMap.range x)) :
    ∃ y : E F, IsJ y ∧ x * y * x = x := by
  obtain ⟨k, hk, hdisj⟩ := exists_Tge_disjoint (LinearMap.range x)
  obtain ⟨π, hπ1, hπ2⟩ := exists_end_eq_id_on_of_disjoint hdisj
  obtain ⟨g, hg⟩ := EndVNR.exists_comp_comp_eq (K := F) (V := K F) (W := K F) x
  have hg' : x * g * x = x := by
    refine LinearMap.ext fun z => ?_
    have h := LinearMap.congr_fun hg z
    simpa [mul_apply_eq_comp] using h
  have hπx : π * x = x :=
    LinearMap.ext fun z => hπ1 (x z) (LinearMap.mem_range_self x z)
  refine ⟨g * x * g * π, ⟨?_, k, hk, ?_⟩, ?_⟩
  · have hle : LinearMap.range (g * x * g * π) ≤ Submodule.map g (LinearMap.range x) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨x (g (π z)), LinearMap.mem_range_self _ _, rfl⟩
    have : FiniteDimensional F ↥(Submodule.map g (LinearMap.range x)) :=
      (Submodule.fg_iff_finiteDimensional _).mp
        (((Submodule.fg_iff_finiteDimensional _).mpr hfd).map g)
    exact Submodule.finiteDimensional_of_le hle
  · intro z hz
    change g (x (g (π z))) = 0
    rw [hπ2 z hz]
    simp
  · calc x * (g * x * g * π) * x = (x * g * x) * g * (π * x) := by noncomm_ring
      _ = (x * g * x) * g * x := by rw [hπx]
      _ = x := by rw [hg', hg']

/-- **A quasi-inverse inside `R = R₁ ∩ R₂`** for an element of `R` killed by `ψ`.  Such an element
has finite rank (`isJ_of_mem_Rsub_of_psi_eq_zero`), so it has a quasi-inverse `y₀ ∈ J`; `y₀` need
not preserve `V` and `T`, but its "block-diagonal part"
`(1 - p_V) y₀ (1 - p_V) + p_V y₀ p_V` does, and it is still a quasi-inverse because `x` itself
*commutes* with `p_V` (`projV_comm`). -/
theorem exists_quasiInverse_mem_Rsub {x : E F} (hx : x ∈ Rsub F) (h0 : psi x = 0) :
    ∃ y ∈ Rsub F, x * y * x = x := by
  obtain ⟨hfd, m, hm, hmkill⟩ := isJ_of_mem_Rsub_of_psi_eq_zero hx h0
  obtain ⟨y₀, hy₀J, hy₀⟩ := exists_quasiInverse_isJ hfd
  obtain ⟨hy₀fd, n, hn, hnkill⟩ := hy₀J
  set p : E F := projV F with hp
  have hpp : p * p = p := projV_idem
  have hcx : x * p = p * x := (projV_comm hx.1).symm
  have hc1 : x * (1 - p) = (1 - p) * x := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hcx]
  have hpp1 : (1 - p) * (1 - p) = 1 - p := by
    have h : (1 - p) * (1 - p) = 1 - p - p + p * p := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [h, hpp]; abel
  have conj : ∀ e : E F, x * e = e * x → x * (e * y₀ * e) * x = e * (x * y₀ * x) * e := by
    intro e he
    calc x * (e * y₀ * e) * x = (x * e) * y₀ * (e * x) := by noncomm_ring
      _ = (e * x) * y₀ * (x * e) := by simp only [he]
      _ = e * (x * y₀ * x) * e := by noncomm_ring
  refine ⟨(1 - p) * y₀ * (1 - p) + p * y₀ * p, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- maps `V` into `V`
    intro z hz
    have hz' : p z = z := projV_eq_self_of_mem_V hz
    have : ((1 - p) * y₀ * (1 - p) + p * y₀ * p) z = p (y₀ z) := by
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
        one_apply_eq_self, hz', sub_self, map_zero]
      simp
    rw [this]
    exact projV_mem_V _
  · -- maps `T` into `T`
    intro z hz
    have hz' : p z = 0 := projV_eq_zero_of_mem_T hz
    have : ((1 - p) * y₀ * (1 - p) + p * y₀ * p) z = y₀ z - p (y₀ z) := by
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
        one_apply_eq_self, hz', sub_zero, map_zero]
      simp
    rw [this]
    exact sub_projV_mem_T _
  · -- lies in `R₂` (indeed in `J`)
    refine IsJ.isR2 ⟨?_, n, hn, fun z hz => ?_⟩
    · have hle : LinearMap.range ((1 - p) * y₀ * (1 - p) + p * y₀ * p)
          ≤ Submodule.map (1 - p) (LinearMap.range y₀) ⊔ Submodule.map p (LinearMap.range y₀) := by
        rintro _ ⟨z, rfl⟩
        exact Submodule.add_mem_sup ⟨y₀ ((1 - p) z), LinearMap.mem_range_self _ _, rfl⟩
          ⟨y₀ (p z), LinearMap.mem_range_self _ _, rfl⟩
      have : FiniteDimensional F ↥(Submodule.map (1 - p) (LinearMap.range y₀)) :=
        (Submodule.fg_iff_finiteDimensional _).mp
          (((Submodule.fg_iff_finiteDimensional _).mpr hy₀fd).map (1 - p))
      have : FiniteDimensional F ↥(Submodule.map p (LinearMap.range y₀)) :=
        (Submodule.fg_iff_finiteDimensional _).mp
          (((Submodule.fg_iff_finiteDimensional _).mpr hy₀fd).map p)
      have : FiniteDimensional F
          ↥(Submodule.map (1 - p) (LinearMap.range y₀) ⊔ Submodule.map p (LinearMap.range y₀)) :=
        Submodule.finiteDimensional_sup _ _
      exact Submodule.finiteDimensional_of_le hle
    · have hzT : z ∈ Tge F 0 := Tge_antitone (by omega) hz
      have hz' : p z = 0 := projV_eq_zero_of_mem_T hzT
      have hy : y₀ z = 0 := hnkill z hz
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
        one_apply_eq_self, hz', sub_zero, hy, map_zero]
      simp
  · -- the quasi-inverse equation
    have e1 := conj (1 - p) hc1
    have e2 := conj p hcx
    calc x * ((1 - p) * y₀ * (1 - p) + p * y₀ * p) * x
        = x * ((1 - p) * y₀ * (1 - p)) * x + x * (p * y₀ * p) * x := by noncomm_ring
      _ = (1 - p) * (x * y₀ * x) * (1 - p) + p * (x * y₀ * x) * p := by rw [e1, e2]
      _ = (1 - p) * x * (1 - p) + p * x * p := by rw [hy₀]
      _ = x * (1 - p) * (1 - p) + x * p * p := by rw [← hc1, ← hcx]
      _ = x * ((1 - p) * (1 - p)) + x * (p * p) := by noncomm_ring
      _ = x * (1 - p) + x * p := by rw [hpp1, hpp]
      _ = x := by rw [mul_sub, mul_one]; abel

/-! ## The two regularity theorems -/

theorem isVonNeumannRegular_K : IsVonNeumannRegular (K F) := by
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  · exact ⟨a⁻¹, by field_simp⟩

variable (F)

/-- **`R = R₁ ∩ R₂` (DaRT's `RING_000082`) is von Neumann regular** — Goodearl, *Von Neumann
Regular Rings*, Example 5.12. -/
theorem isVonNeumannRegular_Rsub : IsVonNeumannRegular ↥(Rsub F) := by
  refine isVonNeumannRegular_of_surjective_of_ker (psiR F) psiR_surjective
    isVonNeumannRegular_K ?_
  intro y hy
  obtain ⟨z, hz, hzeq⟩ := exists_quasiInverse_mem_Rsub y.property hy
  exact ⟨⟨z, hz⟩, Subtype.ext hzeq⟩

/-- **`Q = R + J` (DaRT's `RING_000081`) is von Neumann regular** — Goodearl, *Von Neumann
Regular Rings*, Example 5.12. -/
theorem isVonNeumannRegular_Qsub : IsVonNeumannRegular ↥(Qsub F) := by
  refine isVonNeumannRegular_of_surjective_of_ker (psiQ F) psiQ_surjective
    isVonNeumannRegular_K ?_
  intro y hy
  obtain ⟨z, hzJ, hzeq⟩ := exists_quasiInverse_isJ (isJ_of_mem_Qsub_of_psi_eq_zero y.property hy).1
  exact ⟨⟨z, mem_Qsub_of_isJ hzJ⟩, Subtype.ext hzeq⟩

variable {F}


end GoodearlBergman

end DartLean
