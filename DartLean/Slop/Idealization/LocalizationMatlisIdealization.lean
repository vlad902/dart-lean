module

public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Idealization.TrivSqZeroExtSelfInjective
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.PowerSeries.PowerSeriesInjective
public import DartLean.Slop.RingTheorems.T_83
public import DartLean.Slop.RingTheorems.T_85
public import DartLean.Slop.RingTheorems.T_155
public import DartLean.Slop.RingTheorems.T_246
public import DartLean.Slop.RingTheorems.T_581
public import DartLean.Slop.RingTheorems.T_587
public import DartLean.Slop.Framework.RingRelation

@[expose] public section

universe u

noncomputable section

namespace DartLean

namespace LocMatlis

open PowerSeries

/-! # Matlis duality in two variables: `k⟦x⟧⟦y⟧ ⋉ E(k)` is self-injective

`A = K⟦x⟧⟦y⟧` (`x = C X` the inner variable, `y = X` the outer one), `J n` the ideal of series
with no monomial `xʲyⁱ` of total degree `i + j < n`, and `E` the **continuous dual**
`{Λ : A →ₗ[K] K | Λ (J n) = 0 for some n}` with `(a • Λ) b = Λ (a b)` — the injective hull
`E_A(K)` of the residue field (Matlis).

* `injective` — `E` is injective (Baer).  A map `g : I → E` from an ideal has finitely many
  values on generators, all killing some `J m`; Artin–Rees (`Ideal.exists_pow_inf_eq_pow_smul`)
  with `J n = 𝔪ⁿ` (`J_eq_pow`) makes `λ = (g ·) 1` vanish on `I ∩ J N`, so `λ` extends to a
  functional `Λ` killing `J N`, and `a ↦ a • Λ` extends `g`.
* `exists_eq_smul` — every `A`-endomorphism of `E` is multiplication by some `a ∈ A`
  (completeness: the coefficients of `a` are read off on the coefficient functionals).
* `faithful` — `E` is faithful.
So Faith's lemma (`TrivSqZeroExt.injective_self_of_injective_of_end`) makes `R = A ⋉ E`
self-injective, and `R` has the minimum nonzero ideal `R · (0, ε)`, `ε = ` constant coefficient.
Every element of `E` is killed by a power of `x`, so `R[1/(x,0)] ≅ A[1/x]`, a domain that is not
a field. Fossum–Griffith–Reiten, *Trivial Extensions of Abelian Categories*, LNM 456 (1975);
Matlis, Pacific J. Math. 8 (1958). -/

variable (K : Type u) [Field K]

/-- `K⟦x⟧⟦y⟧`. -/
abbrev MA : Type u := PowerSeries (PowerSeries K)

variable {K}

/-- The coefficient of `yⁱ xʲ`. -/
def cf (i j : ℕ) (f : MA K) : K := coeff j (coeff i f)

theorem cf_mul (i j : ℕ) (f g : MA K) :
    cf i j (f * g) = ∑ p ∈ Finset.antidiagonal i, ∑ q ∈ Finset.antidiagonal j,
      cf p.1 q.1 f * cf p.2 q.2 g := by
  simp only [cf, coeff_mul, map_sum]

theorem cf_add (i j : ℕ) (f g : MA K) : cf i j (f + g) = cf i j f + cf i j g := by
  simp [cf]

/-- The set of series of order `≥ n`. -/
def Jset (n : ℕ) : Set (MA K) := {f | ∀ i j, i + j < n → cf i j f = 0}

theorem mul_mem_Jset {a b : ℕ} {f g : MA K} (hf : f ∈ Jset a) (hg : g ∈ Jset b) :
    f * g ∈ Jset (a + b) := by
  intro i j hij
  rw [cf_mul]
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hp hq
  by_cases h : p.1 + q.1 < a
  · rw [hf _ _ h, zero_mul]
  · rw [hg _ _ (by omega), mul_zero]

variable (K) in
/-- The ideal `J n` of series of order `≥ n`. -/
def J (n : ℕ) : Ideal (MA K) where
  carrier := Jset n
  add_mem' {f g} hf hg i j h := by rw [cf_add, hf i j h, hg i j h, add_zero]
  zero_mem' _ _ _ := by simp [cf]
  smul_mem' c f hf := by
    have := mul_mem_Jset (a := 0) (f := c) (fun i j h => absurd h (Nat.not_lt_zero _)) hf
    simpa using this

theorem mem_J {n : ℕ} {f : MA K} : f ∈ J K n ↔ ∀ i j, i + j < n → cf i j f = 0 := Iff.rfl

theorem mul_mem_J {a b : ℕ} {f g : MA K} (hf : f ∈ J K a) (hg : g ∈ J K b) :
    f * g ∈ J K (a + b) := mul_mem_Jset hf hg

theorem J_zero : J K 0 = ⊤ := eq_top_iff.mpr fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)

theorem J_anti {m n : ℕ} (h : m ≤ n) : J K n ≤ J K m := fun _ hf i j hij => hf i j (by omega)

variable (K) in
/-- `𝔪 = (x, y)`. -/
def mm : Ideal (MA K) := Ideal.span {C X, X}

theorem mm_le_J_one : mm K ≤ J K 1 := by
  rw [mm, Ideal.span_le]
  rintro f (rfl | rfl) <;> intro i j h <;>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  · simp [cf, coeff_C]
  · simp [cf]

theorem pow_le_J (n : ℕ) : mm K ^ n ≤ J K n := by
  induction n with
  | zero => simp [J_zero]
  | succ n ih =>
    rw [pow_succ']
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    simpa [add_comm] using mul_mem_J (mm_le_J_one hr) (ih hs)

theorem J_succ_le (n : ℕ) : J K (n + 1) ≤ mm K * J K n := by
  intro f hf
  set g : MA K := mk fun p => coeff (p + 1) f
  set h0 : PowerSeries K := mk fun p => coeff (p + 1) (constantCoeff f)
  have hf0 : constantCoeff (constantCoeff f) = 0 := by
    have := hf 0 0 (by omega)
    simpa [cf] using this
  have e1 : f = X * g + C X * C h0 := by
    have h1 := eq_X_mul_shift_add_const f
    have h2 := eq_X_mul_shift_add_const (constantCoeff f)
    rw [hf0, map_zero, add_zero] at h2
    rw [← map_mul, ← h2]
    exact h1
  have hg : g ∈ J K n := fun i j h => by
    simpa [cf, g] using hf (i + 1) j (by omega)
  have hh : C h0 ∈ J K n := fun i j h => by
    rcases i with _ | i
    · simpa [cf, h0, coeff_C] using hf 0 (j + 1) (by omega)
    · simp [cf]
  rw [e1]
  refine Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hg)
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hh)

theorem J_le_pow (n : ℕ) : J K n ≤ mm K ^ n := by
  induction n with
  | zero => simp [J_zero]
  | succ n ih =>
    rw [pow_succ']
    exact (J_succ_le n).trans (Ideal.mul_mono_right ih)

theorem J_eq_pow (n : ℕ) : J K n = mm K ^ n := le_antisymm (J_le_pow n) (pow_le_J n)

/-! ### The continuous dual `E` -/

variable (K) in
/-- `Hom_K(A, K)`, with `A` acting by `(a • Λ) b = Λ (a * b)`. -/
abbrev D : Type u := MA K →ₗ[K] K

/-- Evaluation of a functional. -/
def ev (Λ : D K) (b : MA K) : K := (Λ : MA K →ₗ[K] K) b

theorem D.ext {Λ Λ' : D K} (h : ∀ b, ev Λ b = ev Λ' b) : Λ = Λ' :=
  LinearMap.ext h

theorem ev_add (Λ Λ' : D K) (b : MA K) : ev (Λ + Λ') b = ev Λ b + ev Λ' b := rfl

theorem ev_zero (b : MA K) : ev (0 : D K) b = 0 := rfl

theorem ev_map_add (Λ : D K) (b b' : MA K) : ev Λ (b + b') = ev Λ b + ev Λ b' :=
  map_add (Λ : MA K →ₗ[K] K) b b'

theorem ev_map_smul (Λ : D K) (c : K) (b : MA K) : ev Λ (c • b) = c * ev Λ b :=
  map_smul (Λ : MA K →ₗ[K] K) c b

theorem ev_map_sub (Λ : D K) (b b' : MA K) : ev Λ (b - b') = ev Λ b - ev Λ b' :=
  map_sub (Λ : MA K →ₗ[K] K) b b'

theorem ev_map_sum {ι : Type*} (Λ : D K) (s : Finset ι) (b : ι → MA K) :
    ev Λ (∑ i ∈ s, b i) = ∑ i ∈ s, ev Λ (b i) :=
  map_sum (Λ : MA K →ₗ[K] K) b s

theorem ev_algebraMap (Λ : D K) (c : K) (b : MA K) :
    ev Λ (algebraMap K (MA K) c * b) = c * ev Λ b := by
  rw [← Algebra.smul_def, ev_map_smul]

instance : Module (MA K) (D K) where
  smul a Λ := (Λ : MA K →ₗ[K] K) ∘ₗ LinearMap.mulLeft K a
  one_smul Λ := D.ext fun b => by
    change ev Λ (1 * b) = _
    rw [one_mul]
  mul_smul a a' Λ := D.ext fun b => by
    change ev Λ (a * a' * b) = ev Λ (a' * (a * b))
    ring_nf
  smul_zero a := rfl
  smul_add a Λ Λ' := rfl
  add_smul a a' Λ := D.ext fun b => by
    change ev Λ ((a + a') * b) = ev Λ (a * b) + ev Λ (a' * b)
    rw [add_mul, ev_map_add]
  zero_smul Λ := D.ext fun b => by
    change ev Λ (0 * b) = 0
    rw [zero_mul]
    exact map_zero (Λ : MA K →ₗ[K] K)

theorem ev_smul (a : MA K) (Λ : D K) (b : MA K) : ev (a • Λ) b = ev Λ (a * b) := rfl

variable (K) in
/-- The functionals killing `J m`. -/
def Kill (m : ℕ) : Submodule (MA K) (D K) where
  carrier := {Λ | ∀ f ∈ J K m, ev Λ f = 0}
  add_mem' {Λ Λ'} h h' f hf := by rw [ev_add, h f hf, h' f hf, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a Λ h f hf := h _ ((J K m).mul_mem_left a hf)

theorem mem_Kill {m : ℕ} {Λ : D K} : Λ ∈ Kill K m ↔ ∀ f ∈ J K m, ev Λ f = 0 := Iff.rfl

theorem Kill_mono {m n : ℕ} (h : m ≤ n) : Kill K m ≤ Kill K n :=
  fun _ hΛ f hf => hΛ f (J_anti h hf)

variable (K) in
/-- `E = ⋃ₘ Kill m`, the continuous dual: the injective hull of `K`. -/
def Esub : Submodule (MA K) (D K) where
  carrier := {Λ | ∃ m, Λ ∈ Kill K m}
  add_mem' := by
    rintro Λ Λ' ⟨m, h⟩ ⟨m', h'⟩
    exact ⟨max m m', add_mem (Kill_mono (le_max_left _ _) h) (Kill_mono (le_max_right _ _) h')⟩
  zero_mem' := ⟨0, zero_mem _⟩
  smul_mem' := by
    rintro a Λ ⟨m, h⟩
    exact ⟨m, Submodule.smul_mem _ a h⟩

variable (K) in
/-- The module `E`. -/
abbrev EM : Type u := Esub K

instance : Module (MA K)ᵐᵒᵖ (EM K) :=
  Module.compHom (EM K) (RingEquiv.toOpposite (MA K)).symm.toRingHom
instance : IsCentralScalar (MA K) (EM K) := ⟨fun _ _ => rfl⟩
instance : SMulCommClass (MA K) (MA K)ᵐᵒᵖ (EM K) :=
  ⟨fun a b e => by
    change a • (b.unop • e) = b.unop • (a • e)
    rw [smul_smul, smul_smul, mul_comm]⟩

theorem op_smul_eq (a : MA K) (e : EM K) : MulOpposite.op a • e = a • e := rfl

theorem EM.ext {e e' : EM K} (h : ∀ b, ev e.val b = ev e'.val b) : e = e' :=
  Subtype.ext (D.ext h)

theorem ee_smul (a : MA K) (e : EM K) (b : MA K) : ev (a • e).val b = ev e.val (a * b) := rfl

/-! ### Baer's criterion -/

/-- **`E` is injective.** -/
theorem injective : Module.Injective (MA K) (EM K) := by
  classical
  refine Module.Baer.injective fun I g => ?_
  -- a uniform level `m` for the values of `g`
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  choose lev hlev using fun x : I => (g x).property
  let m : ℕ := S.sup fun s => if hs : s ∈ I then lev ⟨s, hs⟩ else 0
  have hm : ∀ x : I, (g x).val ∈ Kill K m := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span (MA K) (S : Set (MA K)) := hS ▸ hx
    refine Submodule.span_induction (p := fun y hy => (g ⟨y, hS ▸ hy⟩).val ∈ Kill K m)
      (fun s hs => ?_) ?_ (fun y y' hy hy' h h' => ?_) (fun a y hy h => ?_) hx'
    · have hsI : s ∈ I := hS ▸ Submodule.subset_span hs
      refine Kill_mono ?_ (hlev ⟨s, hsI⟩)
      have := Finset.le_sup (f := fun s => if hs : s ∈ I then lev ⟨s, hs⟩ else 0) hs
      simpa [hsI] using this
    · have : (⟨0, _⟩ : I) = 0 := rfl
      rw [this, map_zero]
      exact zero_mem _
    · have : (⟨y + y', hS ▸ Submodule.add_mem _ hy hy'⟩ : I) = ⟨y, hS ▸ hy⟩ + ⟨y', hS ▸ hy'⟩ :=
        rfl
      rw [this, map_add]
      exact add_mem h h'
    · have : (⟨a • y, hS ▸ Submodule.smul_mem _ a hy⟩ : I) = a • ⟨y, hS ▸ hy⟩ := rfl
      rw [this, map_smul]
      exact Submodule.smul_mem _ a h
  -- `λ = (g ·) 1` vanishes on `𝔪ᵐ I`
  have hZ : ∀ f ∈ mm K ^ m • I, ∃ hf : f ∈ I, ev (g ⟨f, hf⟩).val 1 = 0 := by
    intro f hf
    refine Submodule.smul_induction_on hf (fun r hr s hs => ?_) (fun x y ⟨hx, h⟩ ⟨hy, h'⟩ => ?_)
    · refine ⟨I.smul_mem r hs, ?_⟩
      have : (⟨r • s, I.smul_mem r hs⟩ : I) = r • ⟨s, hs⟩ := rfl
      rw [this, map_smul, ee_smul, mul_one]
      exact hm ⟨s, hs⟩ r (pow_le_J m hr)
    · refine ⟨I.add_mem hx hy, ?_⟩
      have : (⟨x + y, I.add_mem hx hy⟩ : I) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add]
      exact (ev_add _ _ _).trans (by rw [h, h', add_zero])
  -- Artin–Rees
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (mm K) (I : Submodule (MA K) (MA K))
  set N := m + k
  have hIJ : ∀ f (hf : f ∈ I), f ∈ J K N → ev (g ⟨f, hf⟩).val 1 = 0 := by
    intro f hfI hfJ
    have h1 : f ∈ mm K ^ N • (⊤ : Submodule (MA K) (MA K)) ⊓ I := by
      refine ⟨?_, hfI⟩
      rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
      exact J_le_pow N hfJ
    rw [hk N (by omega)] at h1
    have h2 : f ∈ mm K ^ m • I := by
      have : N - k = m := by omega
      rw [this] at h1
      exact Submodule.smul_mono le_rfl inf_le_right h1
    obtain ⟨_, h⟩ := hZ f h2
    exact h
  -- the `K`-linear functional `λ` on `I`
  let IK : Submodule K (MA K) := I.restrictScalars K
  let lam : IK →ₗ[K] K :=
    { toFun := fun x => ev (g ⟨x.val, x.property⟩).val 1
      map_add' := fun x y => by
        have : (⟨(x + y).val, (x + y).property⟩ : I) = ⟨x.val, x.property⟩ + ⟨y.val, y.property⟩ := rfl
        rw [this, map_add]; rfl
      map_smul' := fun c x => by
        have : (⟨(c • x).val, (c • x).property⟩ : I) = algebraMap K (MA K) c • ⟨x.val, x.property⟩ := by
          apply Subtype.ext
          change c • x.val = algebraMap K (MA K) c * x.val
          rw [Algebra.smul_def]
        rw [this, map_smul, ee_smul, RingHom.id_apply, mul_one]
        rw [← mul_one (algebraMap K (MA K) c), ev_algebraMap, smul_eq_mul] }
  let f0 : MA K →ₗ.[K] K := ⟨IK, lam⟩
  let g0 : MA K →ₗ.[K] K := ⟨(J K N).restrictScalars K, 0⟩
  have hcompat : ∀ (x : f0.domain) (y : g0.domain), (x : MA K) = y → f0 x = g0 y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl : x = y)
    exact hIJ x hx hy
  let F := f0.sup g0 hcompat
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend F.toFun
  have hΛF : ∀ z : F.domain, Λ z = F z := fun z => congrArg (· z) hΛ
  have hΛJ : Λ ∈ Kill K N := by
    intro y hy
    have := (LinearPMap.right_le_sup f0 g0 hcompat).2 (x := ⟨y, hy⟩)
      (y := ⟨y, Submodule.mem_sup_right hy⟩) rfl
    change ev Λ y = 0
    exact (hΛF ⟨y, Submodule.mem_sup_right hy⟩).trans this.symm
  have hΛI : ∀ y (hy : y ∈ I), ev Λ y = ev (g ⟨y, hy⟩).val 1 := by
    intro y hy
    have := (LinearPMap.left_le_sup f0 g0 hcompat).2 (x := ⟨y, hy⟩)
      (y := ⟨y, Submodule.mem_sup_left hy⟩) rfl
    exact (hΛF ⟨y, Submodule.mem_sup_left hy⟩).trans this.symm
  let e : EM K := ⟨Λ, N, hΛJ⟩
  refine ⟨LinearMap.toSpanSingleton (MA K) (EM K) e, fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply]
  refine EM.ext fun b => ?_
  rw [ee_smul]
  have hbx : b * x ∈ I := I.mul_mem_left b hx
  change ev Λ (x * b) = _
  rw [mul_comm, hΛI _ hbx]
  have : (⟨b * x, hbx⟩ : I) = b • ⟨x, hx⟩ := rfl
  rw [this, map_smul, ee_smul, mul_one]

/-! ### Coefficient functionals and `End(E) = A` -/

theorem cf_smul (i j : ℕ) (c : K) (f : MA K) : cf i j (c • f) = c * cf i j f := by
  simp [cf]

variable (K) in
/-- The coefficient functional `f ↦ cf i j f`. -/
def cfL (i j : ℕ) : MA K →ₗ[K] K where
  toFun := cf i j
  map_add' := cf_add i j
  map_smul' := cf_smul i j

/-- `yⁱ xʲ`. -/
def mono (i j : ℕ) : MA K := monomial i (monomial j 1)

theorem cf_mono (i j i' j' : ℕ) :
    cf i j (mono i' j' : MA K) = if i = i' then (if j = j' then 1 else 0) else 0 := by
  simp only [cf, mono, coeff_monomial]
  split_ifs <;> simp_all [coeff_monomial]

theorem cf_sub (i j : ℕ) (f g : MA K) : cf i j (f - g) = cf i j f - cf i j g := by
  simp [cf]

/-- A functional killing `J n` only sees the coefficients of total degree `< n`. -/
theorem ev_expand {n : ℕ} {Λ : D K} (hΛ : Λ ∈ Kill K n) (b : MA K) :
    ev Λ b = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cf i j b * ev Λ (mono i j) := by
  set T : MA K := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cf i j b • mono i j
  have hcT : ∀ i j, i < n → j < n → cf i j T = cf i j b := by
    intro i j hi hj
    change cfL K i j T = _
    simp only [T, map_sum, map_smul]
    change ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, cf x y b • cf i j (mono x y) = _
    simp only [cf_mono, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp [hi])]
    simp [hj]
  have hbT : b - T ∈ J K n := fun i j hij => by
    rw [cf_sub, hcT i j (by omega) (by omega), sub_self]
  have h1 : ev Λ b = ev Λ (b - T) + ev Λ T := by rw [← ev_map_add, sub_add_cancel]
  rw [h1, hΛ _ hbT, zero_add]
  simp only [T, ev_map_sum, ev_map_smul]

variable (K) in
/-- The coefficient functionals, as elements of `E`. -/
def cfE (i j : ℕ) : EM K := ⟨cfL K i j, i + j + 1, fun _ hf => hf i j (by omega)⟩

theorem ev_cfE (i j : ℕ) (b : MA K) : ev (cfE K i j).val b = cf i j b := rfl

variable (K) in
/-- Evaluation at `b`, additively. -/
def evAt (b : MA K) : EM K →+ K where
  toFun e := ev e.val b
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evAt_apply (b : MA K) (e : EM K) : evAt K b e = ev e.val b := rfl

theorem ee_algebraMap_smul (c : K) (e : EM K) (b : MA K) :
    ev (algebraMap K (MA K) c • e).val b = c * ev e.val b := by
  rw [ee_smul, ev_algebraMap]

/-- **`End_A(E) = A`**: every `A`-endomorphism of `E` is multiplication by some `a ∈ A`. -/
theorem exists_eq_smul (φ : EM K →ₗ[MA K] EM K) : ∃ a : MA K, ∀ e, φ e = a • e := by
  let ψ : EM K →+ K := (evAt K 1).comp φ.toAddMonoidHom
  have hψ : ∀ e, ψ e = ev (φ e).val 1 := fun _ => rfl
  let a : MA K := mk fun i => mk fun j => ψ (cfE K i j)
  have cf_a : ∀ i j, cf i j a = ψ (cfE K i j) := fun i j => by simp [cf, a]
  have hψsmul : ∀ (c : K) e, ψ (algebraMap K (MA K) c • e) = c * ψ e := by
    intro c e
    rw [hψ, hψ, map_smul, ee_algebraMap_smul]
  have key : ∀ e : EM K, ψ e = ev e.val a := by
    intro e
    obtain ⟨n, hn⟩ := e.property
    have he : e = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        algebraMap K (MA K) (ev e.val (mono i j)) • cfE K i j := by
      refine EM.ext fun b => ?_
      rw [ev_expand hn b, ← evAt_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evAt_apply, ee_algebraMap_smul, ev_cfE, mul_comm]
    rw [ev_expand hn a]
    conv_lhs => rw [he]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hψsmul, cf_a, mul_comm]
  refine ⟨a, fun e => EM.ext fun b => ?_⟩
  rw [ee_smul]
  have h1 : ev (φ e).val b = ψ (b • e) := by
    rw [hψ, map_smul, ee_smul, mul_one]
  rw [h1, key, ee_smul, mul_comm]

/-- **`E` is faithful.** -/
theorem faithful (a : MA K) (h : ∀ e : EM K, a • e = 0) : a = 0 := by
  ext i j
  have := congrArg (fun e : EM K => ev e.val 1) (h (cfE K i j))
  simp only [ee_smul, mul_one, ev_cfE] at this
  exact this

/-! ### The ring `R = A ⋉ E` -/

variable (K) in
/-- `R = K⟦x⟧⟦y⟧ ⋉ E(K)`. -/
abbrev MR : Type u := TrivSqZeroExt (MA K) (EM K)

instance : CommRing (MR K) := TrivSqZeroExt.commRing

/-- **`R` is self-injective.** -/
theorem injective_MR : Module.Injective (MR K) (MR K) :=
  TrivSqZeroExt.injective_self_of_injective_of_end injective
    (fun φ => (exists_eq_smul φ).imp fun _ h e => h e) (fun a h => faithful a h)

/-! ### The minimum nonzero ideal `R · (0, ε)` -/

variable (K) in
/-- `ε`, the constant-coefficient functional: it spans the socle `K` of `E`. -/
def eps : EM K := cfE K 0 0

theorem eps_ne_zero : eps K ≠ 0 := fun h => by
  have := congrArg (fun e : EM K => ev e.val 1) h
  simp [eps, ev_cfE, cf, ev_zero] at this

/-- `E` is divisible: `ε ∈ a • E` for `a ≠ 0` (injectivity over a domain). -/
theorem exists_smul_eq_eps {a : MA K} (ha : a ≠ 0) : ∃ e : EM K, a • e = eps K := by
  let φ := LinearEquiv.toSpanNonzeroSingleton (MA K) (MA K) a ha
  let g : Ideal.span {a} →ₗ[MA K] EM K :=
    (LinearMap.toSpanSingleton (MA K) (EM K) (eps K)).comp φ.symm.toLinearMap
  obtain ⟨h, hh⟩ := Module.Baer.of_injective injective (Ideal.span {a}) g
  refine ⟨h 1, ?_⟩
  have h1 := hh a (Ideal.mem_span_singleton_self a)
  rw [← map_smul, smul_eq_mul, mul_one, h1]
  have : φ.symm ⟨a, Ideal.mem_span_singleton_self a⟩ = 1 := by
    apply φ.injective
    rw [LinearEquiv.apply_symm_apply]
    ext
    simp [φ]
  simp [g, this]

/-- A nonzero `Λ ∈ E` has a multiple equal to `ε` (the socle of `E` is `K ε`, essential). -/
theorem exists_smul_eq_eps_of_ne {e : EM K} (he : e ≠ 0) : ∃ b : MA K, b • e = eps K := by
  classical
  have hex : ∃ d, e.val ∈ Kill K d := e.property
  set d := Nat.find hex with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hd, h0] at this
    exact he (EM.ext fun b => by rw [this b (by simp [J_zero])]; rfl)
  have hnot : e.val ∉ Kill K (d - 1) := Nat.find_min hex (by omega)
  rw [mem_Kill] at hnot
  push Not at hnot
  obtain ⟨f, hf, hne⟩ := hnot
  have hfe : (f • e).val ∈ Kill K 1 := by
    intro c hc
    rw [ee_smul]
    exact Nat.find_spec hex _ (by simpa [show d - 1 + 1 = d by omega] using mul_mem_J hf hc)
  refine ⟨algebraMap K (MA K) (ev e.val f)⁻¹ * f, ?_⟩
  refine EM.ext fun b => ?_
  rw [mul_smul, ee_algebraMap_smul, ev_expand hfe b]
  simp only [Finset.range_one, Finset.sum_singleton, ee_smul]
  have : (mono 0 0 : MA K) = 1 := by simp [mono]
  rw [this, mul_one, eps, ev_cfE]
  field_simp

theorem inr_eps_mem {I : Ideal (MR K)} (hI : I ≠ ⊥) :
    (TrivSqZeroExt.inr (eps K) : MR K) ∈ I := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hf : r.fst = 0
  · have hsnd : r.snd ≠ 0 := fun h => hr0 (TrivSqZeroExt.ext hf h)
    obtain ⟨b, hb⟩ := exists_smul_eq_eps_of_ne hsnd
    have : (TrivSqZeroExt.inr (eps K) : MR K) = TrivSqZeroExt.inl b * r := by
      refine TrivSqZeroExt.ext (by simp [hf]) ?_
      simp [hf, hb]
    rw [this]
    exact I.mul_mem_left _ hr
  · obtain ⟨e, he⟩ := exists_smul_eq_eps hf
    have : (TrivSqZeroExt.inr (eps K) : MR K) = r * TrivSqZeroExt.inr e := by
      refine TrivSqZeroExt.ext (by simp) ?_
      simp [he]
    rw [this]
    exact I.mul_mem_right _ hr

theorem span_ne_bot : Ideal.span {(TrivSqZeroExt.inr (eps K) : MR K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact fun h => eps_ne_zero (congrArg TrivSqZeroExt.snd h)

theorem span_le {I : Ideal (MR K)} (hI : I ≠ ⊥) :
    Ideal.span {(TrivSqZeroExt.inr (eps K) : MR K)} ≤ I :=
  (Ideal.span_singleton_le_iff_mem I).mpr (inr_eps_mem hI)

/-! ### Properties of `R` -/

theorem P_80_MR : P_80.left (MR K) := injective_MR
theorem P_98_MR : P_98.left (MR K) := P_98_of_isLeast _ span_ne_bot fun _ hI => span_le hI
theorem P_101_MR : P_101.left (MR K) := P_101_of_isLeast _ span_ne_bot fun _ hI => span_le hI
theorem P_103_MR : P_103.left (MR K) := T_212.mpr ⟨P_101_MR, T_155 P_98_MR⟩
/-- `R` is pseudo-Frobenius. -/
theorem P_78_MR : P_78.left (MR K) := T_83.mpr ⟨P_103_MR, P_80_MR⟩
theorem P_91_MR : P_91.left (MR K) := (T_85.mp P_78_MR).1
theorem P_95_MR : P_95.left (MR K) := pInjective_of_injective injective_MR
theorem P_108_MR : P_108.left (MR K) := P_108_left_of_injective injective_MR
theorem P_178_MR : P_178 (MR K) := T_581 ⟨P_101_MR, P_98_MR⟩
theorem P_102_MR : P_102.{u}.left (MR K) :=
  ((T_587 ⟨inferInstanceAs (IsMulCommutative (MR K)), P_80_MR, P_178_MR⟩ :
    P_23 (MR K) ∧ (P_102.{u}.left (MR K) ∧ P_102.{u}.right (MR K)))).2.1

/-! ### The localization `R[1/(x, 0)] ≅ A[1/x]` -/

variable (K) in
/-- `s = (x, 0)`. -/
def sx : MR K := TrivSqZeroExt.inl (C X)

variable (K) in
/-- `T = R[1/s]`. -/
abbrev TL : Type u := Localization.Away (sx K)

theorem localizationOf : LocalizationOf (TL K) (MR K) :=
  ⟨Submonoid.powers (sx K), ⟨RingEquiv.refl _⟩⟩

theorem CX_pow_smul (n : ℕ) {e : EM K} (he : e.val ∈ Kill K n) : (C X : MA K) ^ n • e = 0 := by
  refine EM.ext fun b => ?_
  rw [ee_smul]
  refine (he _ (Ideal.mul_mem_right _ _ (pow_le_J n (Ideal.pow_mem_pow ?_ n)))).trans rfl
  exact Ideal.subset_span (by simp)

variable (K) in
/-- `(a, m) ↦ a ∈ Frac A`. -/
def gG : MR K →+* FractionRing (MA K) :=
  (algebraMap _ _).comp (TrivSqZeroExt.fstHom (MA K) (MA K) (EM K)).toRingHom

theorem gG_apply (r : MR K) : gG K r = algebraMap _ (FractionRing (MA K)) r.fst := rfl

theorem isUnit_gG_sx : IsUnit (gG K (sx K)) := by
  rw [isUnit_iff_ne_zero, gG_apply, sx, TrivSqZeroExt.fst_inl, Ne,
    IsFractionRing.to_map_eq_zero_iff]
  exact (map_ne_zero_iff _ C_injective).mpr X_ne_zero

variable (K) in
/-- `T ↪ Frac A`. -/
def iota : TL K →+* FractionRing (MA K) := IsLocalization.Away.lift (sx K) isUnit_gG_sx

theorem iota_injective : Function.Injective (iota K) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (sx K)) z
  have hy : IsUnit (gG K (y : MR K)) := LocNonLocal.isUnit_of_mem_powers _ isUnit_gG_sx y
  have hr : gG K r = 0 := by
    have h := hz
    simp only [iota, IsLocalization.Away.lift, IsLocalization.lift_mk'] at h
    exact (Units.mul_left_eq_zero _).mp h
  rw [gG_apply, IsFractionRing.to_map_eq_zero_iff] at hr
  rw [IsLocalization.mk'_eq_zero_iff]
  obtain ⟨n, hn⟩ := r.snd.property
  refine ⟨⟨sx K ^ n, n, rfl⟩, ?_⟩
  have hr' : r = TrivSqZeroExt.inr r.snd := TrivSqZeroExt.ext (by simp [hr]) (by simp)
  change sx K ^ n * r = 0
  rw [hr', sx, TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr, CX_pow_smul n hn,
    TrivSqZeroExt.inr_zero]

instance : Nontrivial (TL K) :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := FractionRing (MA K)) (by
    simpa only [map_zero, map_one] using congrArg (iota K) h)⟩⟩

instance : IsDomain (TL K) := (iota_injective (K := K)).isDomain

variable (K) in
/-- `(y, 0) / 1 ∈ T`. -/
def yT : TL K := algebraMap (MR K) (TL K) (TrivSqZeroExt.inl X)

theorem yT_ne_zero : yT K ≠ 0 := fun h => by
  have h' := congrArg (iota K) h
  rw [yT, iota, IsLocalization.Away.lift, IsLocalization.lift_eq, map_zero, gG_apply,
    TrivSqZeroExt.fst_inl, IsFractionRing.to_map_eq_zero_iff] at h'
  exact X_ne_zero h'

theorem not_isUnit_yT : ¬ IsUnit (yT K) := by
  let psi : MA K →+* FractionRing (PowerSeries K) := (algebraMap _ _).comp constantCoeff
  have h := LocNonLocal.not_isUnit_mk'_of_map (T := TL K) (M := Submonoid.powers (sx K))
    (psi.comp (TrivSqZeroExt.fstHom (MA K) (MA K) (EM K)).toRingHom)
    (LocNonLocal.isUnit_of_mem_powers _ ?_) (x := TrivSqZeroExt.inl X) ?_ 1
  · rwa [IsLocalization.mk'_one] at h
  · rw [isUnit_iff_ne_zero, RingHom.comp_apply, sx]
    change psi (C X) ≠ 0
    rw [RingHom.comp_apply, constantCoeff_C, Ne, IsFractionRing.to_map_eq_zero_iff]
    exact X_ne_zero
  · change psi X = 0
    simp [psi]

/-! ### A commutative domain that is not a field fails the whole family -/

section Domain

variable {T : Type u} [CommRing T] [IsDomain T] {y : T} (hy : y ≠ 0) (hu : ¬ IsUnit y)
include hy hu

theorem not_P_95_of_domain : ¬ P_95.left T := fun h => by
  obtain ⟨c, hc⟩ := (P_95_iff T).mp h y 1 fun x hx => by
    rw [mul_one]; exact (mul_eq_zero.mp hx).resolve_right hy
  exact hu (IsUnit.of_mul_eq_one c hc.symm)

theorem not_P_108_of_domain : ¬ P_108.left T := fun h => not_P_95_of_domain hy hu (T_160 h)

theorem not_P_78_of_domain : ¬ P_78.left T := fun h =>
  not_P_95_of_domain hy hu (pInjective_of_injective (T_83.mp h).2)

theorem not_P_91_of_domain : ¬ P_91.left T := fun h => by
  have h1 := h (Ideal.span {y})
  have hmem : (1 : T) ∈ ((Ideal.span {y} : Ideal T) : Set T) := by
    rw [← h1]
    intro z hz
    have := hz y (Ideal.mem_span_singleton_self y)
    rw [one_mul]
    exact (mul_eq_zero.mp this).resolve_left hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact hu (IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact hc))

theorem not_P_102_of_domain : ¬ P_102.{u}.left T := fun h =>
  hu ((T_246.mp ⟨h, (inferInstance : IsDomain T)⟩).forall_isUnit y hy)

end Domain

theorem not_P_78_TL : ¬ P_78.left (TL K) := not_P_78_of_domain yT_ne_zero not_isUnit_yT
theorem not_P_91_TL : ¬ P_91.left (TL K) := not_P_91_of_domain yT_ne_zero not_isUnit_yT
theorem not_P_95_TL : ¬ P_95.left (TL K) := not_P_95_of_domain yT_ne_zero not_isUnit_yT
theorem not_P_102_TL : ¬ P_102.{u}.left (TL K) :=
  not_P_102_of_domain yT_ne_zero not_isUnit_yT
theorem not_P_108_TL : ¬ P_108.left (TL K) := not_P_108_of_domain yT_ne_zero not_isUnit_yT

end LocMatlis

end DartLean

end
