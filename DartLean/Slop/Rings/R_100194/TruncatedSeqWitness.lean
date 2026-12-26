module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_46.Def

@[expose] public section

/-! # `K·1 + ⨁ᵢ K[t]/(t^{(i+1)²})`: locally nilpotent radical, completion not π-regular

Fix a field `K` and put `Aᵢ := K[t]/(t^{(i+1)²})` (local, maximal ideal `(t)` nilpotent of index
exactly `(i+1)²`).  Let

  `A := {a ∈ ∏ᵢ Aᵢ : a is eventually equal to a constant c ∈ K}`

(`R_100194.ring`), i.e. `A = K·1 + ⨁ᵢ Aᵢ`.

* **Every stalk of `A` has nilpotent Jacobson radical** (`P_21_stalk`): at a prime not containing
  the `i`-th coordinate idempotent `eᵢ` the maximal ideal is killed by `eᵢ` after raising to the
  power `(i+1)²`; at the remaining prime (which contains `⨁ Aᵢ`) it is `0`.
* **`J(A)` is not nilpotent** (`not_P_21`): `t eᵢ ∈ J(A)` and `(t eᵢ)^i ≠ 0`.
  Hence `¬ MP_11 P_21`.
* **`A` is strongly π-regular** (`P_45_ring`): each coordinate is a unit or nilpotent of index
  `≤ N²`, uniformly up to the stabilization index `N`.
* **The completion of `A` at `I = (t eᵢ : i ∈ ℕ)` is not π-regular** (`not_P_46_completion`): the
  partial sums `sₖ = ∑_{i<k} t^{i+1} eᵢ` are `I`-adically Cauchy, their limit lies in the kernel of
  `R̂ ↠ R/I` (hence in `J(R̂)`), and its `m`-th power is nonzero, as the `m`-th coordinate
  `t^{m(m+1)} ≠ 0` in `A_m`.  Hence `¬ MP_13 P_45`, `¬ MP_13 P_46`. -/

universe u

namespace DartLean

namespace R_100194

open Polynomial

/- On `A K` this instance searches `SMul (A K) (∀ i, Coord K i)` and blows up; the
`IsScalarTower (A K) (A K) (A K)` instances needed here come from `IsScalarTower.left`. -/
attribute [-instance] SetLike.instIsScalarTower

variable (K : Type u) [Field K]

/-- The `i`-th coordinate ring `K[t]/(t^{(i+1)²})`. -/
abbrev Coord (i : ℕ) : Type u := K[X] ⧸ Ideal.span {(X : K[X]) ^ ((i + 1) ^ 2)}

variable {K}

/-- The class of `t` in `Coord K i`. -/
noncomputable abbrev t (i : ℕ) : Coord K i := Ideal.Quotient.mk _ X

theorem t_pow_eq_zero_iff {i n : ℕ} : (t i : Coord K i) ^ n = 0 ↔ (i + 1) ^ 2 ≤ n := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pow_dvd_pow_iff X_ne_zero not_isUnit_X]

theorem t_pow_mem_span_iff {i n k : ℕ} (hn : n < (i + 1) ^ 2) :
    (t i : Coord K i) ^ n ∈ Ideal.span {(t i : Coord K i) ^ k} ↔ k ≤ n := by
  refine ⟨fun h => ?_, fun h => Ideal.mem_span_singleton.mpr (pow_dvd_pow _ h)⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hg
  by_contra hkn
  push Not at hkn
  have h1 : (X : K[X]) ^ (n + 1) ∣ X ^ k * g := dvd_trans (pow_dvd_pow _ hkn) (dvd_mul_right _ _)
  have h2 : (X : K[X]) ^ (n + 1) ∣ X ^ ((i + 1) ^ 2) := pow_dvd_pow _ hn
  have h3 : (X : K[X]) ^ (n + 1) ∣ X ^ n := by
    have := dvd_add (dvd_trans h2 hg) h1
    rwa [sub_add_cancel] at this
  exact absurd ((pow_dvd_pow_iff X_ne_zero not_isUnit_X).mp h3) (by omega)

instance (i : ℕ) : Nontrivial (Coord K i) := by
  refine ⟨⟨t i ^ 0, 0, fun h => ?_⟩⟩
  exact absurd (t_pow_eq_zero_iff.mp h) (Nat.not_le.mpr (pow_pos (Nat.succ_pos i) 2))

/-- **Dichotomy in `Coord K i`**: every element is in `(t)` or a unit. -/
theorem mem_span_t_or_isUnit {i : ℕ} (z : Coord K i) :
    z ∈ Ideal.span {t i} ∨ IsUnit z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hdvd : (X : K[X]) ∣ f - C (f.coeff 0) := by
    rw [X_dvd_iff]; simp
  obtain ⟨g, hg⟩ := hdvd
  have hf : f = C (f.coeff 0) + X * g := by rw [← hg]; ring
  by_cases h0 : f.coeff 0 = 0
  · left
    rw [hf, h0, C_0, zero_add, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · right
    rw [hf, map_add, map_mul]
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ ((i + 1) ^ 2)}) (C (f.coeff 0))) :=
      (isUnit_C.mpr (Ne.isUnit h0)).map _
    have hn : IsNilpotent (t i * Ideal.Quotient.mk _ g : Coord K i) :=
      (Commute.all _ _).isNilpotent_mul_right ⟨_, t_pow_eq_zero_iff.mpr le_rfl⟩
    exact hn.isUnit_add_left_of_commute hu (Commute.all _ _)

theorem pow_eq_zero_of_mem_span_t {i : ℕ} {z : Coord K i} (hz : z ∈ Ideal.span {t i})
    {n : ℕ} (hn : (i + 1) ^ 2 ≤ n) : z ^ n = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [mul_pow, t_pow_eq_zero_iff.mpr hn, zero_mul]

variable (K) in
/-- **The ring `A = K·1 + ⨁ᵢ Aᵢ`** of eventually-constant sequences. -/
def ring : Subring (∀ i, Coord K i) where
  carrier := {a | ∃ c : K, ∃ N, ∀ i ≥ N, a i = algebraMap K _ c}
  one_mem' := ⟨1, 0, fun i _ => (map_one _).symm⟩
  zero_mem' := ⟨0, 0, fun i _ => (map_zero _).symm⟩
  add_mem' := by
    rintro a b ⟨c, N, hN⟩ ⟨d, M, hM⟩
    exact ⟨c + d, max N M, fun i hi => by
      simp [hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi)]⟩
  mul_mem' := by
    rintro a b ⟨c, N, hN⟩ ⟨d, M, hM⟩
    exact ⟨c * d, max N M, fun i hi => by
      simp [hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi)]⟩
  neg_mem' := by
    rintro a ⟨c, N, hN⟩
    exact ⟨-c, N, fun i hi => by simp [hN i hi]⟩

variable (K) in
abbrev A := ↥(ring K)

/-- The element supported at `i` with value `v`. -/
noncomputable def single (i : ℕ) (v : Coord K i) : A K :=
  ⟨Pi.single i v, 0, i + 1, fun j hj => by
    rw [map_zero, Pi.single_eq_of_ne (by omega)]⟩

@[simp] theorem single_apply (i : ℕ) (v : Coord K i) (j : ℕ) :
    (single i v : ∀ i, Coord K i) j = Pi.single i v j := rfl

theorem mul_single (x : A K) (i : ℕ) (v : Coord K i) :
    x * single i v = single i ((x : ∀ i, Coord K i) i * v) := by
  refine Subtype.ext (funext fun j => ?_)
  change (x : ∀ i, Coord K i) j * Pi.single i v j = Pi.single i _ j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

theorem single_mul_single (i : ℕ) (v w : Coord K i) :
    single i v * single i w = single i (v * w) := by
  rw [mul_single]; simp

theorem single_pow (i : ℕ) (v : Coord K i) {n : ℕ} (hn : 0 < n) :
    single i v ^ n = single i (v ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · rw [pow_succ, ih hn', single_mul_single, ← pow_succ]

theorem single_eq_zero_iff {i : ℕ} {v : Coord K i} : single i v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact Subtype.ext (funext fun j => by simp)⟩
  have := congrFun (congrArg Subtype.val h) i
  simpa using this

/-- The coordinate evaluation `A → Aᵢ`. -/
noncomputable def ev (i : ℕ) : A K →+* Coord K i :=
  (Pi.evalRingHom (fun i => Coord K i) i).comp (ring K).subtype

@[simp] theorem ev_apply (i : ℕ) (x : A K) : ev i x = (x : ∀ i, Coord K i) i := rfl

theorem ext {x y : A K} (h : ∀ i, ev i x = ev i y) : x = y := Subtype.ext (funext h)

/-! ### Strong π-regularity of `A` -/

theorem P_45_ring : P_45 (A K) := by
  classical
  intro x
  obtain ⟨c, N, hN⟩ := x.property
  have hc : ∀ i ≥ N, ¬ IsUnit ((x : ∀ i, Coord K i) i) → c = 0 := fun i hi hu => by
    by_contra hc0
    exact hu (by rw [hN i hi]; exact (Ne.isUnit hc0).map _)
  let yf : ∀ i, Coord K i := fun i =>
    if h : IsUnit ((x : ∀ i, Coord K i) i) then ↑h.unit⁻¹ else 0
  have hy : yf ∈ ring K := by
    refine ⟨c⁻¹, N, fun i hi => ?_⟩
    simp only [yf]
    split_ifs with h
    · have hc0 : c ≠ 0 := fun h0 => by
        rw [hN i hi, h0, map_zero] at h; exact not_isUnit_zero h
      exact Units.inv_eq_of_mul_eq_one_right (by
        rw [IsUnit.unit_spec, hN i hi, ← map_mul, mul_inv_cancel₀ hc0, map_one])
    · rw [hc i hi h, inv_zero, map_zero]
  refine ⟨N ^ 2 + 1, ⟨yf, hy⟩, by positivity, ext fun i => ?_⟩
  simp only [map_pow, map_mul, ev_apply]
  simp only [yf]
  split_ifs with h
  · rw [pow_succ _ (N ^ 2 + 1), mul_assoc, IsUnit.mul_val_inv, mul_one]
  · rw [mul_zero]
    rcases lt_or_ge i N with hi | hi
    · exact pow_eq_zero_of_mem_span_t ((mem_span_t_or_isUnit _).resolve_right h)
        (by nlinarith)
    · rw [hN i hi, hc i hi h, map_zero, zero_pow (by positivity)]

/-! ### Stalks: locally nilpotent Jacobson radical -/

/-- A stalk has nilpotent Jacobson radical as soon as every element of `𝔭ᵏ` is killed by some
element outside `𝔭`. -/
theorem P_21_localization_of_forall {R : Type u} [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (k : ℕ)
    (h : ∀ z ∈ 𝔭 ^ k, ∃ s ∉ 𝔭, s * z = 0) :
    P_21 (Localization.AtPrime 𝔭) := by
  refine ⟨k, ?_⟩
  change Ring.jacobson _ ^ k = ⊥
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,
    ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro z hz
  obtain ⟨s, hs, hsz⟩ := h z hz
  rw [Ideal.mem_comap, Ideal.mem_bot]
  have hu : IsUnit (algebraMap R (Localization.AtPrime 𝔭) s) :=
    IsLocalization.map_units _ (⟨s, hs⟩ : 𝔭.primeCompl)
  exact (hu.mul_right_eq_zero).mp (by rw [← map_mul, hsz, map_zero])

/-- The constant sequences `K → A`. -/
noncomputable def cst : K →+* A K :=
  (RingHom.pi fun i => algebraMap K (Coord K i)).codRestrict (ring K) fun c => ⟨c, 0, fun _ _ => rfl⟩

@[simp] theorem ev_cst (i : ℕ) (c : K) : ev i (cst c) = algebraMap K (Coord K i) c := rfl

/-- The idempotent `eᵢ`. -/
noncomputable abbrev e (i : ℕ) : A K := single i 1

/-- The indicator of `[0, N)`. -/
noncomputable def ind (N : ℕ) : A K :=
  ⟨fun i => if i < N then 1 else 0, 0, N, fun i hi => by simp [show ¬ i < N by omega]⟩

theorem ind_succ (N : ℕ) : ind (K := K) (N + 1) = ind N + e N := by
  refine ext fun i => ?_
  simp only [ev_apply, ind, map_add, single_apply]
  rcases lt_trichotomy i N with h | rfl | h
  · simp [h, show i < N + 1 by omega, Pi.single_eq_of_ne (show i ≠ N by omega)]
  · simp
  · simp [show ¬ i < N by omega, show ¬ i < N + 1 by omega,
      Pi.single_eq_of_ne (show i ≠ N by omega)]

private theorem P_21_stalk_of_not_mem (𝔭 : Ideal (A K)) [𝔭.IsPrime] (i : ℕ) (hi : e i ∉ 𝔭) :
    P_21 (Localization.AtPrime 𝔭) := by
  classical
  -- every `x ∈ 𝔭` has `i`-th coordinate in `(t)`
  have hcoord : ∀ x ∈ 𝔭, ev i x ∈ Ideal.span {t i} := fun x hx => by
    refine (mem_span_t_or_isUnit _).resolve_right fun hu => hi ?_
    have : x * single i ↑hu.unit⁻¹ = e i := by
      rw [mul_single, ← ev_apply, IsUnit.mul_val_inv]
    exact this ▸ 𝔭.mul_mem_right _ hx
  refine P_21_localization_of_forall 𝔭 ((i + 1) ^ 2) fun z hz => ⟨e i, hi, ?_⟩
  have hmap : Ideal.map (ev i) 𝔭 ≤ Ideal.span {t i} :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => hcoord x hx
  have hz' : ev i z ∈ Ideal.span {t i} ^ ((i + 1) ^ 2) :=
    Ideal.pow_right_mono hmap _ (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hz)
  rw [Ideal.span_singleton_pow, t_pow_eq_zero_iff.mpr le_rfl, Ideal.span_singleton_eq_bot.mpr rfl,
    Ideal.mem_bot] at hz'
  refine ext fun j => ?_
  simp only [map_mul, map_zero, ev_apply, single_apply]
  rcases eq_or_ne j i with rfl | h
  · rw [← ev_apply, hz', mul_zero]
  · rw [Pi.single_eq_of_ne h, zero_mul]

private theorem P_21_stalk_of_forall_mem (𝔭 : Ideal (A K)) [𝔭.IsPrime] (hex : ∀ i, e i ∈ 𝔭) :
    P_21 (Localization.AtPrime 𝔭) := by
  classical
  have hind : ∀ N, ind (K := K) N ∈ 𝔭 := fun N => by
    induction N with
    | zero => exact (show ind (K := K) 0 = 0 from ext fun i => by simp [ind]) ▸ 𝔭.zero_mem
    | succ N ih => rw [ind_succ]; exact 𝔭.add_mem ih (hex N)
  refine P_21_localization_of_forall 𝔭 1 fun x hx => ?_
  rw [pow_one] at hx
  obtain ⟨c, N, hN⟩ := x.property
  have hs : 1 - ind N ∉ 𝔭 := fun h => (Ideal.IsPrime.ne_top ‹_›)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using 𝔭.add_mem h (hind N)))
  -- `(1 - 1_{[0,N)}) x = c (1 - 1_{[0,N)})`
  have hsx : (1 - ind N) * x = (cst c) * (1 - ind N) := by
    refine ext fun i => ?_
    simp only [map_mul, map_sub, map_one, ev_apply, ind]
    by_cases hi : i < N
    · simp [hi]
    · simp [hi, hN i (by omega), mul_comm]; rfl
  by_cases hc : c = 0
  · exact ⟨_, hs, by rw [hsx, hc, map_zero, zero_mul]⟩
  · exfalso
    refine hs ?_
    have h1 : cst c * (1 - ind N) ∈ 𝔭 := hsx ▸ 𝔭.mul_mem_left _ hx
    have h2 := 𝔭.mul_mem_left (cst c⁻¹) h1
    rwa [← mul_assoc, ← RingHom.map_mul, inv_mul_cancel₀ hc, RingHom.map_one, one_mul] at h2

theorem P_21_stalk (𝔭 : Ideal (A K)) [𝔭.IsPrime] : P_21 (Localization.AtPrime 𝔭) := by
  classical
  by_cases hex : ∃ i, e i ∉ 𝔭
  · obtain ⟨i, hi⟩ := hex
    exact P_21_stalk_of_not_mem 𝔭 i hi
  · push Not at hex
    exact P_21_stalk_of_forall_mem 𝔭 hex

/-! ### `J(A)` is not nilpotent -/

theorem single_t_mem_jacobson (i : ℕ) : single i (t i) ∈ Ring.jacobson (A K) := by
  rw [Ring.mem_jacobson_iff]
  intro y
  have hn : IsNilpotent (single i (t i) : A K) :=
    ⟨(i + 1) ^ 2, by rw [single_pow _ _ (by positivity), t_pow_eq_zero_iff.mpr le_rfl,
      single_eq_zero_iff]⟩
  have : IsNilpotent (single i (t i) * y) := by
    rw [mul_comm]; exact (Commute.all _ _).isNilpotent_mul_left hn
  exact this.isUnit_add_one

theorem not_P_21 : ¬ P_21 (A K) := by
  rintro ⟨k, hk⟩
  have hmem := Ideal.pow_le_pow_right (Nat.le_succ k)
    (Ideal.pow_mem_pow (single_t_mem_jacobson (K := K) (k + 1)) (k + 1))
  rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot, single_pow _ _ (by omega), single_eq_zero_iff,
    t_pow_eq_zero_iff] at hmem
  nlinarith

/-! ### The completion at `I = (t eᵢ : i ∈ ℕ)` is not π-regular -/

/-- Shortcut instance: keeps `Ideal (A K) ^ n` from searching through `SMul (A K) (∀ i, _)`. -/
noncomputable instance (priority := high) instPowIdealA : Pow (Ideal (A K)) ℕ :=
  Submodule.instPowNat (R := A K) (A := A K)

/-- `I = (t eᵢ : i ∈ ℕ)`. -/
noncomputable def I : Ideal (A K) := Ideal.span (Set.range fun i => single i (t i))

/-- `Q k = {z : every coordinate of z lies in (tᵏ)}`. -/
noncomputable def Q (k : ℕ) : Ideal (A K) := ⨅ i, Ideal.comap (ev i) (Ideal.span {t i ^ k})

theorem mem_Q {k : ℕ} {z : A K} : z ∈ Q (K := K) k ↔ ∀ i, ev i z ∈ Ideal.span {t i ^ k} := by
  simp [Q, Submodule.mem_iInf]

theorem I_le_Q_one : I (K := K) ≤ Q (K := K) 1 := by
  rw [I, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine mem_Q.mpr fun j => ?_
  rw [ev_apply, single_apply]
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h]; exact Ideal.zero_mem _

theorem Q_mul_le (a b : ℕ) : Q (K := K) a * Q (K := K) b ≤ Q (K := K) (a + b) := by
  refine Ideal.mul_le.mpr fun z hz w hw => mem_Q.mpr fun i => ?_
  rw [map_mul, pow_add, ← Ideal.span_singleton_mul_span_singleton]
  exact Ideal.mul_mem_mul (mem_Q.mp hz i) (mem_Q.mp hw i)

theorem I_pow_le_Q (k : ℕ) : I (K := K) ^ k ≤ Q (K := K) k := by
  induction k with
  | zero => exact fun z _ => mem_Q.mpr fun i => by simp
  | succ k ih => rw [pow_succ]; exact (Ideal.mul_mono ih I_le_Q_one).trans (Q_mul_le k 1)

theorem I_ne_top : I (K := K) ≠ ⊤ := fun h => by
  have h1 := mem_Q.mp (I_le_Q_one (h ▸ Submodule.mem_top : (1 : A K) ∈ I)) 0
  rw [map_one, ← pow_zero (t 0)] at h1
  exact absurd ((t_pow_mem_span_iff (by norm_num)).mp h1) (by norm_num)

/-- The partial sums `sₖ = ∑_{i<k} t^{i+1} eᵢ`. -/
noncomputable def s (k : ℕ) : A K := ∑ i ∈ Finset.range k, single i (t i ^ (i + 1))

theorem single_t_pow_mem (i : ℕ) : single i (t i ^ (i + 1)) ∈ I (K := K) ^ (i + 1) := by
  rw [← single_pow _ _ (by omega)]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := fun i => single i (t i)) i)) _

theorem ev_s {m L : ℕ} (h : m < L) : ev m (s (K := K) L) = t m ^ (m + 1) := by
  rw [s, map_sum]
  simp only [ev_apply, single_apply]
  rw [Finset.sum_eq_single m (fun b _ hb => Pi.single_eq_of_ne' hb _)
    (fun hm => absurd (Finset.mem_range.mpr h) hm)]
  simp

/-- The limit `x̂ = ∑ᵢ t^{i+1} eᵢ ∈ Â`. -/
noncomputable def xhat : AdicCompletion (I (K := K)) (A K) :=
  AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ s fun n => by
    rw [SModEq.sub_mem, s, s, Finset.sum_range_succ, sub_add_cancel_left, neg_mem_iff]
    have := Ideal.pow_le_pow_right (Nat.le_succ n) (single_t_pow_mem (K := K) n)
    simpa using this)

theorem xhat_mem_jacobson : xhat (K := K) ∈ Ring.jacobson (AdicCompletion (I (K := K)) (A K)) := by
  refine AdicCompletionEngines.ker_le_jacobson _ ?_
  change AdicCompletion.evalOneₐ _ xhat = 0
  rw [AdicCompletionEngines.evalOneₐ_eq_mk _ _ (s 1) (by rfl), Ideal.Quotient.eq_zero_iff_mem, s]
  simpa [I] using Ideal.subset_span (Set.mem_range_self (f := fun i => single (K := K) i (t i)) 0)

theorem xhat_pow_ne_zero {m : ℕ} (hm : 0 < m) : xhat (K := K) ^ m ≠ 0 := by
  intro h
  have := congrArg (AdicCompletion.evalₐ (I (K := K)) (m * (m + 1) + 1)) h
  rw [map_pow, map_zero, xhat, AdicCompletion.evalₐ_mk, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem] at this
  have h1 := mem_Q.mp (I_pow_le_Q _ this) m
  rw [map_pow, AdicCompletion.AdicCauchySequence.mk_coe, ev_s (by nlinarith), ← pow_mul] at h1
  have := (t_pow_mem_span_iff (by nlinarith)).mp h1
  nlinarith

/-- A power of an element of the Jacobson radical that is von Neumann regular is zero. -/
private theorem pow_eq_zero_of_mem_jacobson {R : Type*} [CommRing R] {x y : R} {n : ℕ}
    (hn : 0 < n) (hx : x ∈ Ring.jacobson R) (hy : x ^ n * y * x ^ n = x ^ n) : x ^ n = 0 := by
  have hJ : y * x ^ n ∈ Ring.jacobson R :=
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx _ hn)
  rw [Ring.mem_jacobson_iff] at hJ
  have hu := hJ (-1)
  rw [mul_neg_one, neg_add_eq_sub] at hu
  have : x ^ n * (1 - y * x ^ n) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hy, sub_self]
  exact (hu.mul_left_eq_zero).mp this

/-- **`R̂` is not π-regular**: `x̂ ∈ J(R̂)` is not nilpotent. -/
theorem not_P_46_completion : ¬ P_46 (AdicCompletion (I (K := K)) (A K)) := by
  intro h
  obtain ⟨y, n, hn, hy⟩ := h xhat
  exact xhat_pow_ne_zero (K := K) hn (pow_eq_zero_of_mem_jacobson hn xhat_mem_jacobson hy)

end R_100194

/-- **R_100194**: sequences in `∏ᵢ ℚ[t]/(t^{(i+1)²})` eventually equal to a constant in `ℚ`. -/
abbrev R_100194 : Type := R_100194.A ℚ

end DartLean
