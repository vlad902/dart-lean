module

public import DartLean.Slop.Rings.R_194.Def
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime

@[expose] public section

namespace DartLean

universe u

/-! # Heitmann's Lemma 2.2 for `RING_000194`: `R` is a PID whose nonzero primes are the `fᵢR`

R. C. Heitmann, *A locally Nagata PID that is not Nagata*, J. Pure Appl. Algebra **226** (2022),
no. 9, 106985, §2, Lemma 2.2 (p. 3).  Heitmann's proof is terse; the argument formalized here is:

* **(Representation)** every `a ∈ A` is `G(x, yₙ)` for some `G ∈ K[x][Y]`, for all large `n`
  (`R_194.exists_ev`), since `yₘ = fₘᵖ yₘ₊₁ + bₘ` makes `K[x, yₘ] ⊆ K[x, yₘ₊₁]`.
* **(Finiteness)** a nonzero `a ∈ A` lies in only finitely many `Pⱼ` (`R_194.finite_memP`):
  `q·a ∈ K[x, y]` for some nonzero `q ∈ K[x]`, and Lemma 2.1 (`Param.b_spec`) applies.
* **(Divisibility transfer)** for `ℓ < n` and `G ∈ K[x][Y]`, `G(x, yₙ) ∈ f_ℓA` forces
  `f_ℓ ∣ G` coefficientwise (`R_194.C_dvd_of_memP`).  Proof: substitute `y = cₙ + t·Fₙ`
  (`t ∈ K`), which sends `yₙ ↦ t` and every element of `A` into the local ring `K[x]_(f_ℓ)`
  (the denominators left are powers of `fₘ`, `m ≥ n > ℓ`); so `f_ℓ ∣ G(x, t)` for every `t ∈ K`,
  and `G mod f_ℓ ∈ (K[x]/f_ℓ)[Y]` has infinitely many roots.
* Hence each `Pℓ = fℓA` is prime (`R_194.P_isPrime`), `S = A − ⋃Pᵢ` is disjoint from every `Pᵢ`,
  and every nonzero element of `R` is a unit times a product of `fᵢ`'s (`R_194.exists_factor`),
  by induction on the degree of the leading coefficient.  Since distinct `fᵢ` are comaximal,
  every nonzero prime of `R` is some `fᵢR` (`R_194.isPrincipalIdealRing`). -/

namespace R_194

open R_194.Core Polynomial

variable (prm : R_194.Param.{u})

/-- `R`, as the underlying localization. -/
abbrev Loc : Type u := Localization (R_194.Sm prm)

instance instIsDomainLoc : IsDomain (Loc prm) := inferInstanceAs (IsDomain (R_194 prm))

/-- **`G ↦ G(x, yₙ)`**, `K[x][Y] → K(x, y)`. -/
noncomputable def ev (n : ℕ) : Polynomial (Polynomial prm.K) →+* Amb prm.K :=
  Polynomial.eval₂RingHom pol (ys prm.f prm.b prm.p n)

theorem ev_apply (n : ℕ) (G : Polynomial (Polynomial prm.K)) :
    ev prm n G = G.eval₂ pol (ys prm.f prm.b prm.p n) := rfl

theorem pol_f_ne_zero (m : ℕ) : (pol (prm.f m) : Amb prm.K) ≠ 0 :=
  pol_ne_zero (prm.f_irreducible m).ne_zero

/-- `yₘ = fₘᵖ·yₘ₊₁ + bₘ`. -/
theorem ys_eq (m : ℕ) : ys prm.f prm.b prm.p m =
    ys prm.f prm.b prm.p (m + 1) * pol (prm.f m) ^ prm.p + pol (Polynomial.C (prm.b m)) := by
  rw [ys_succ, div_mul_cancel₀ _ (pow_ne_zero _ (pol_f_ne_zero prm m))]
  ring

theorem ev_mem (n : ℕ) (G : Polynomial (Polynomial prm.K)) : ev prm n G ∈ R_194.Asub prm := by
  induction G using Polynomial.induction_on with
  | C a => simpa [ev_apply] using pol_mem_Asub prm.f prm.b prm.p a
  | add q r hq hr => rw [map_add]; exact Subalgebra.add_mem _ hq hr
  | monomial k a ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      refine Subalgebra.mul_mem _ ih ?_
      simpa [ev_apply] using ys_mem_Asub prm.f prm.b prm.p n

theorem ev_C (n : ℕ) (a : Polynomial prm.K) : ev prm n (Polynomial.C a) = pol a := by
  simp [ev_apply]

theorem ys_mem_range (d m : ℕ) : ys prm.f prm.b prm.p m ∈ (ev prm (m + d)).range := by
  induction d generalizing m with
  | zero => exact ⟨Polynomial.X, by simp [ev_apply]⟩
  | succ d ih =>
      obtain ⟨G, hG⟩ := ih (m + 1)
      refine ⟨G * Polynomial.C (prm.f m ^ prm.p) + Polynomial.C (Polynomial.C (prm.b m)), ?_⟩
      rw [show m + (d + 1) = m + 1 + d by omega, map_add, map_mul, hG, ev_C, ev_C, map_pow,
        ← ys_eq]

/-- **Representation**: every `a ∈ A` is `G(x, yₙ)` for all large `n`. -/
theorem exists_ev {a : Amb prm.K} (ha : a ∈ R_194.Asub prm) :
    ∃ m, ∀ n, m ≤ n → a ∈ (ev prm n).range := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with hx | ⟨k, rfl⟩
      · exact ⟨0, fun n _ => ⟨Polynomial.C Polynomial.X, by rw [ev_C, hx]; rfl⟩⟩
      · refine ⟨k, fun n hn => ?_⟩
        have := ys_mem_range prm (n - k) k
        rwa [show k + (n - k) = n by omega] at this
  | algebraMap r =>
      refine ⟨0, fun n _ => ⟨Polynomial.C (Polynomial.C r), ?_⟩⟩
      rw [ev_C]
      change incl (Polynomial.C (kxOf (Polynomial.C r))) = _
      rfl
  | add x y _ _ hx hy =>
      obtain ⟨m₁, h₁⟩ := hx
      obtain ⟨m₂, h₂⟩ := hy
      exact ⟨max m₁ m₂, fun n hn => add_mem (h₁ n (le_of_max_le_left hn))
        (h₂ n (le_of_max_le_right hn))⟩
  | mul x y _ _ hx hy =>
      obtain ⟨m₁, h₁⟩ := hx
      obtain ⟨m₂, h₂⟩ := hy
      exact ⟨max m₁ m₂, fun n hn => mul_mem (h₁ n (le_of_max_le_left hn))
        (h₂ n (le_of_max_le_right hn))⟩

/-- Every `a ∈ A` has a nonzero multiple `q·a ∈ K[x, y]` with `q ∈ K[x]`. -/
theorem exists_mul_mem_polY {a : Amb prm.K} (ha : a ∈ R_194.Asub prm) :
    ∃ q : Polynomial prm.K, q ≠ 0 ∧ pol q * a ∈ (polY (K := prm.K)).range := by
  have hpol : ∀ q : Polynomial prm.K, pol q ∈ (polY (K := prm.K)).range :=
    fun q => ⟨Polynomial.C q, polY_C q⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with hx | ⟨k, rfl⟩
      · exact ⟨1, one_ne_zero, by rw [map_one, one_mul, hx]; exact hpol _⟩
      · induction k with
        | zero => exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact ⟨X, polY_X⟩⟩
        | succ k ih =>
            obtain ⟨q, hq, hmem⟩ := ih
            refine ⟨q * prm.f k ^ prm.p, mul_ne_zero hq
              (pow_ne_zero _ (prm.f_irreducible k).ne_zero), ?_⟩
            have : pol (q * prm.f k ^ prm.p) * ys prm.f prm.b prm.p (k + 1) =
                pol q * ys prm.f prm.b prm.p k - pol q * pol (Polynomial.C (prm.b k)) := by
              rw [ys_succ, map_mul, map_pow]
              field_simp [pow_ne_zero prm.p (pol_f_ne_zero prm k)]
            rw [this]
            exact sub_mem hmem (mul_mem (hpol _) (hpol _))
  | algebraMap r =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, one_mul]
      exact ⟨Polynomial.C (Polynomial.C r), by rw [polY_C]; rfl⟩
  | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, h₁⟩ := hx
      obtain ⟨q₂, hq₂, h₂⟩ := hy
      refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
      have : pol (q₁ * q₂) * (x + y) = pol q₂ * (pol q₁ * x) + pol q₁ * (pol q₂ * y) := by
        rw [map_mul]; ring
      rw [this]
      exact add_mem (mul_mem (hpol _) h₁) (mul_mem (hpol _) h₂)
  | mul x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, h₁⟩ := hx
      obtain ⟨q₂, hq₂, h₂⟩ := hy
      refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
      have : pol (q₁ * q₂) * (x * y) = (pol q₁ * x) * (pol q₂ * y) := by
        rw [map_mul]; ring
      rw [this]
      exact mul_mem h₁ h₂

/-- **Finiteness** (from Lemma 2.1): a nonzero element of `A` lies in only finitely many `Pⱼ`. -/
theorem finite_memP {a : Amb prm.K} (ha : a ∈ R_194.Asub prm) (ha0 : a ≠ 0) :
    {j : ℕ | MemP prm.f prm.b prm.p j a}.Finite := by
  obtain ⟨q, hq, g, hg⟩ := exists_mul_mem_polY prm ha
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg
    exact mul_ne_zero (pol_ne_zero hq) ha0 hg.symm
  refine (prm.b_spec g hg0).subset fun j hj => ?_
  obtain ⟨c, hc, rfl⟩ := hj
  refine ⟨pol q * c, Subalgebra.mul_mem _ (pol_mem_Asub _ _ _ q) hc, ?_⟩
  rw [hg]
  ring

/-! ## Divisibility transfer -/

/-- `eval_ys'_mem_Wp` with an arbitrary base index `N > j` in place of `j + 1`. -/
theorem eval_ys'_mem_Wp_of {j N : ℕ} (hN : j < N) (γ : Kx prm.K)
    (h0 : Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p N))) (n : ℕ) :
    Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p n)) := by
  have hpr := f_prime prm.f prm.f_irreducible j
  have hup : ∀ k, Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p (N + k))) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
        have hne : j ≠ N + k := by omega
        rw [show N + (k + 1) = (N + k) + 1 by omega, eval_ys'_succ prm.f prm.b prm.p γ]
        exact Wp.mul_inv hpr
          (not_dvd_f_pow prm.f prm.p prm.f_irreducible prm.f_monic prm.f_injective hne)
          (Wp.sub hpr ih (Wp.of_poly hpr _))
  have hdown : ∀ k, k ≤ N → Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p (N - k))) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
        intro hk
        have h1 : Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p (N - k))) := ih (by omega)
        have heq : N - k = (N - (k + 1)) + 1 := by omega
        rw [heq] at h1
        rw [eval_ys'_eq prm.f prm.b prm.p prm.f_irreducible γ (N - (k + 1))]
        exact Wp.add hpr (Wp.mul hpr h1 (Wp.of_poly hpr _)) (Wp.of_poly hpr _)
  rcases le_or_gt n N with h | h
  · have := hdown (N - n) (by omega)
    rwa [show N - (N - n) = n by omega] at this
  · have := hup (n - N)
    rwa [show N + (n - N) = n by omega] at this

/-- `eval_mem_Wp` with an arbitrary base index `N > j`. -/
theorem eval_mem_Wp_of {j N : ℕ} (hN : j < N) (γ : Kx prm.K)
    (h0 : Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p N)))
    {a' : Poly1 prm.K} (ha' : a' ∈ Asub' prm.f prm.b prm.p) :
    Wp (prm.f j) (Polynomial.eval γ a') := by
  have hpr := f_prime prm.f prm.f_irreducible j
  induction ha' using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with hx | ⟨n, rfl⟩
      · subst hx
        simpa [xx'] using Wp.of_poly hpr Polynomial.X
      · exact eval_ys'_mem_Wp_of prm hN γ h0 n
  | algebraMap r =>
      have : Polynomial.eval γ (algebraMap prm.K (Poly1 prm.K) r)
          = kxOf (Polynomial.C r) := by
        simp [Polynomial.algebraMap_apply]
        rfl
      rw [this]
      exact Wp.of_poly hpr _
  | add x y _ _ hx hy => simpa using Wp.add hpr hx hy
  | mul x y _ _ hx hy => simpa using Wp.mul hpr hx hy

/-- `G(x, yₙ)` inside `K(x)[y]`. -/
noncomputable def ev' (n : ℕ) (G : Polynomial (Polynomial prm.K)) : Poly1 prm.K :=
  G.eval₂ (Polynomial.C.comp kxOf) (ys' prm.f prm.b prm.p n)

theorem incl_ev' (n : ℕ) (G : Polynomial (Polynomial prm.K)) :
    incl (ev' prm n G) = ev prm n G := by
  rw [ev', Polynomial.hom_eval₂, incl_ys' _ _ _ (fun i => (prm.f_irreducible i).ne_zero)]
  rfl

theorem eval_ev' (γ : Kx prm.K) (n : ℕ) (G : Polynomial (Polynomial prm.K)) :
    Polynomial.eval γ (ev' prm n G) =
      G.eval₂ kxOf (Polynomial.eval γ (ys' prm.f prm.b prm.p n)) := by
  rw [ev', ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => ?_
  simp

theorem eval_ys'_at (N : ℕ) (t : Polynomial prm.K) :
    Polynomial.eval (kxOf (cseq prm.f prm.b prm.p N + t * Fseq prm.f prm.p N))
      (ys' prm.f prm.b prm.p N) = kxOf t := by
  have h := eval_ys'_mul_Fseq prm.f prm.b prm.p prm.f_irreducible
    (kxOf (cseq prm.f prm.b prm.p N + t * Fseq prm.f prm.p N)) N
  have e : kxOf (cseq prm.f prm.b prm.p N + t * Fseq prm.f prm.p N) -
      kxOf (cseq prm.f prm.b prm.p N) = kxOf t * kxOf (Fseq prm.f prm.p N) := by
    rw [map_add, map_mul]; ring
  rw [e] at h
  exact mul_right_cancel₀ (kxOf_ne_zero (Fseq_ne_zero prm.f prm.p prm.f_irreducible N)) h

/-- **Divisibility transfer**: for `j < N`, `G(x, y_N) ∈ fⱼA` forces `fⱼ ∣ G` in `K[x][Y]`. -/
theorem C_dvd_of_memP {j N : ℕ} (hN : j < N) (G : Polynomial (Polynomial prm.K))
    (h : MemP prm.f prm.b prm.p j (ev prm N G)) : Polynomial.C (prm.f j) ∣ G := by
  classical
  have hpr := f_prime prm.f prm.f_irreducible j
  obtain ⟨a, ha, hga⟩ := h
  obtain ⟨a', ha', rfl⟩ :=
    exists_mem_Asub' prm.f prm.b prm.p (fun i => (prm.f_irreducible i).ne_zero) ha
  have hdesc : ev' prm N G = Polynomial.C (kxOf (prm.f j)) * a' := by
    refine incl_injective ?_
    rw [incl_ev', map_mul, incl_C]
    exact hga
  have hdvd : ∀ k : prm.K, prm.f j ∣ G.eval (Polynomial.C k) := by
    intro k
    set γ := kxOf (cseq prm.f prm.b prm.p N + Polynomial.C k * Fseq prm.f prm.p N) with hγ
    have hev := congrArg (Polynomial.eval γ) hdesc
    rw [eval_ev', hγ, eval_ys'_at, Polynomial.eval₂_at_apply, Polynomial.eval_mul,
      Polynomial.eval_C, ← hγ] at hev
    have h0 : Wp (prm.f j) (Polynomial.eval γ (ys' prm.f prm.b prm.p N)) := by
      rw [hγ, eval_ys'_at]; exact Wp.of_poly hpr _
    obtain ⟨u, w, hw, hr⟩ := eval_mem_Wp_of prm hN γ h0 ha'
    have key : G.eval (Polynomial.C k) * w = prm.f j * u := by
      refine kxOf_injective ?_
      rw [map_mul, map_mul, hev, mul_assoc, hr]
    exact (hpr.dvd_mul.mp ⟨u, key.symm ▸ rfl⟩).resolve_right hw
  have : Fact (Irreducible (prm.f j)) := ⟨prm.f_irreducible j⟩
  set π : Polynomial prm.K →+* AdjoinRoot (prm.f j) := AdjoinRoot.mk (prm.f j) with hπ
  have hzero : G.map π = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (algebraMap prm.K (AdjoinRoot (prm.f j))).injective)
    rintro _ ⟨k, rfl⟩
    have hk : π (Polynomial.C k) = algebraMap prm.K (AdjoinRoot (prm.f j)) k := rfl
    change Polynomial.IsRoot _ _
    rw [Polynomial.IsRoot, ← hk, Polynomial.eval_map, Polynomial.eval₂_at_apply, hπ,
      AdjoinRoot.mk_eq_zero.mpr (hdvd k)]
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have : π (G.coeff i) = 0 := by rw [← Polynomial.coeff_map, hzero, Polynomial.coeff_zero]
  exact AdjoinRoot.mk_eq_zero.mp this

theorem memP_ev_C_mul (N j : ℕ) (G : Polynomial (Polynomial prm.K)) :
    MemP prm.f prm.b prm.p j (ev prm N (Polynomial.C (prm.f j) * G)) :=
  ⟨ev prm N G, ev_mem prm N G, by rw [map_mul, ev_C]⟩

/-! ## The `Pⱼ` are prime -/

/-- **`Pⱼ = fⱼA` is prime** (part of Heitmann's Lemma 2.2). -/
theorem P_isPrime (j : ℕ) : (R_194.P prm j).IsPrime := by
  have hpr := f_prime prm.f prm.f_irreducible j
  rw [Ideal.isPrime_iff]
  constructor
  · rw [Ne, Ideal.eq_top_iff_one, mem_P_iff]
    intro h
    have h1 : MemP prm.f prm.b prm.p j (ev prm (j + 1) 1) := by
      rw [map_one]; exact h
    have hd := C_dvd_of_memP prm (Nat.lt_succ_self j) 1 h1
    exact hpr.not_isUnit (Polynomial.isUnit_C.mp (isUnit_of_dvd_one hd))
  · intro a b hab
    rw [mem_P_iff] at hab ⊢
    rw [mem_P_iff]
    obtain ⟨m₁, h₁⟩ := exists_ev prm a.property
    obtain ⟨m₂, h₂⟩ := exists_ev prm b.property
    set N := max (max m₁ m₂) (j + 1)
    obtain ⟨G, hG⟩ := h₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨H, hH⟩ := h₂ N (le_trans (le_max_right _ _) (le_max_left _ _))
    have hN : j < N := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
    have hGH : MemP prm.f prm.b prm.p j (ev prm N (G * H)) := by
      rw [map_mul, hG, hH]; exact hab
    rcases (Polynomial.prime_C_iff.mpr hpr).dvd_or_dvd (C_dvd_of_memP prm hN _ hGH) with
      ⟨G', rfl⟩ | ⟨H', rfl⟩
    · left; rw [← hG]; exact memP_ev_C_mul prm N j G'
    · right; rw [← hH]; exact memP_ev_C_mul prm N j H'

theorem Sm_le_primeCompl (j : ℕ) :
    R_194.Sm prm ≤ @Ideal.primeCompl _ _ (R_194.P prm j) (P_isPrime prm j) :=
  Submonoid.closure_le.mpr fun _ ha h => ha (Set.mem_iUnion.mpr ⟨j, h⟩)

theorem mem_Sm_of {a : R_194.A prm} (ha : ∀ j, ¬ MemP prm.f prm.b prm.p j (a : Amb prm.K)) :
    a ∈ R_194.Sm prm := by
  refine Submonoid.subset_closure ?_
  intro h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
  exact ha j ((mem_P_iff _ _ _ _ _).mp hj)

/-! ## Factorization in `R` -/

/-- `K[x] → R`. -/
noncomputable def θ : Polynomial prm.K →+* Loc prm :=
  (algebraMap (R_194.A prm) (Loc prm)).comp
    (RingHom.codRestrict pol (R_194.Asub prm) (pol_mem_Asub prm.f prm.b prm.p))

/-- **`fᵢ ∈ R`.** -/
noncomputable def fR (i : ℕ) : Loc prm := θ prm (prm.f i)

theorem fR_eq (i : ℕ) :
    fR prm i = algebraMap (R_194.A prm) (Loc prm) (fElt prm.f prm.b prm.p i) := rfl

/-- Distinct `fᵢ` are comaximal in `R`. -/
theorem fR_coprime {i j : ℕ} (h : i ≠ j) : IsCoprime (fR prm i) (fR prm j) :=
  (((prm.f_irreducible i).coprime_iff_not_dvd).mpr
    (not_dvd_f prm.f prm.f_irreducible prm.f_monic prm.f_injective h)).map (θ prm)

theorem exists_factor_ev (N : ℕ) : ∀ (d : ℕ) (G : Polynomial (Polynomial prm.K)),
    G.leadingCoeff.natDegree = d → ev prm N G ≠ 0 →
    (∀ j, MemP prm.f prm.b prm.p j (ev prm N G) → j < N) →
    ∃ (L : List ℕ) (u : (Loc prm)ˣ),
      algebraMap (R_194.A prm) (Loc prm) ⟨ev prm N G, ev_mem prm N G⟩ =
        u * (L.map (fR prm)).prod := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro G hd hne hlt
  by_cases hin : ∃ j, MemP prm.f prm.b prm.p j (ev prm N G)
  · obtain ⟨j, hj⟩ := hin
    obtain ⟨G', rfl⟩ := C_dvd_of_memP prm (hlt j hj) G hj
    have hev : ev prm N (Polynomial.C (prm.f j) * G') = pol (prm.f j) * ev prm N G' := by
      rw [map_mul, ev_C]
    have hne' : ev prm N G' ≠ 0 := fun h => hne (by rw [hev, h, mul_zero])
    have hG'0 : G' ≠ 0 := by rintro rfl; exact hne' (map_zero _)
    have hfj0 := (prm.f_irreducible j).ne_zero
    have hdeg : G'.leadingCoeff.natDegree < d := by
      rw [← hd, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.natDegree_mul hfj0 (Polynomial.leadingCoeff_ne_zero.mpr hG'0)]
      have := Irreducible.natDegree_pos (prm.f_irreducible j)
      omega
    obtain ⟨L, u, hL⟩ := ih _ hdeg G' rfl hne' (fun k hk => hlt k (by
      obtain ⟨c, hc, e⟩ := hk
      exact ⟨pol (prm.f j) * c, Subalgebra.mul_mem _ (pol_mem_Asub _ _ _ _) hc, by
        rw [hev, e]; ring⟩))
    refine ⟨j :: L, u, ?_⟩
    have : (⟨ev prm N (Polynomial.C (prm.f j) * G'), ev_mem prm N _⟩ : R_194.A prm) =
        fElt prm.f prm.b prm.p j * ⟨ev prm N G', ev_mem prm N G'⟩ :=
      Subtype.ext (show ev prm N _ = pol (prm.f j) * ev prm N G' from hev)
    rw [this, map_mul, hL, List.map_cons, List.prod_cons, ← fR_eq]
    ring
  · push Not at hin
    have hS := mem_Sm_of prm (a := ⟨ev prm N G, ev_mem prm N G⟩) hin
    refine ⟨[], (IsLocalization.map_units (Loc prm) (⟨_, hS⟩ : R_194.Sm prm)).unit, ?_⟩
    simp

/-- Every nonzero element of `A` is, in `R`, a unit times a product of `fᵢ`'s. -/
theorem exists_factor (a : R_194.A prm) (ha : a ≠ 0) :
    ∃ (L : List ℕ) (u : (Loc prm)ˣ),
      algebraMap (R_194.A prm) (Loc prm) a = u * (L.map (fR prm)).prod := by
  obtain ⟨m, hm⟩ := exists_ev prm a.property
  have ha0 : (a : Amb prm.K) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨B, hB⟩ := (finite_memP prm a.property ha0).bddAbove
  obtain ⟨G, hG⟩ := hm (max m (B + 1)) (le_max_left _ _)
  obtain ⟨L, u, hL⟩ := exists_factor_ev prm (max m (B + 1)) _ G rfl (by rw [hG]; exact ha0)
    (fun j hj => by
      rw [hG] at hj
      have h1 : j ≤ B := hB hj
      have h2 : B + 1 ≤ max m (B + 1) := le_max_right _ _
      omega)
  refine ⟨L, u, ?_⟩
  have : (⟨ev prm _ G, ev_mem prm _ G⟩ : R_194.A prm) = a := Subtype.ext hG
  rwa [this] at hL

/-- **Every nonzero element of `R` is a unit times a product of `fᵢ`'s.** -/
theorem exists_factor_loc (z : Loc prm) (hz : z ≠ 0) :
    ∃ (L : List ℕ) (u : (Loc prm)ˣ), z = u * (L.map (fR prm)).prod := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (R_194.Sm prm) z
  have ha : a ≠ 0 := by rintro rfl; exact hz (IsLocalization.mk'_zero _)
  obtain ⟨L, u, hL⟩ := exists_factor prm a ha
  set v := (IsLocalization.map_units (Loc prm) s).unit
  refine ⟨L, u * v⁻¹, ?_⟩
  have hv : ((v⁻¹ : (Loc prm)ˣ) : Loc prm) * algebraMap _ _ (s : R_194.A prm) = 1 :=
    IsUnit.val_inv_mul _
  rw [IsLocalization.mk'_eq_iff_eq_mul, hL, Units.val_mul, mul_right_comm ((u : Loc prm) * _),
    mul_assoc (u : Loc prm), hv, mul_one]

theorem exists_mem_of_prod_mem {P : Ideal (Loc prm)} (hP : P.IsPrime) :
    ∀ (L : List ℕ), (L.map (fR prm)).prod ∈ P → ∃ i ∈ L, fR prm i ∈ P
  | [], h => (hP.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h))).elim
  | i :: L, h => by
      rw [List.map_cons, List.prod_cons] at h
      rcases hP.mem_or_mem h with h | h
      · exact ⟨i, List.mem_cons_self, h⟩
      · obtain ⟨j, hj, hjP⟩ := exists_mem_of_prod_mem hP L h
        exact ⟨j, List.mem_cons_of_mem _ hj, hjP⟩

theorem prod_mem_of_mem {P : Ideal (Loc prm)} {L : List ℕ} {u : (Loc prm)ˣ}
    (h : (u : Loc prm) * (L.map (fR prm)).prod ∈ P) : (L.map (fR prm)).prod ∈ P := by
  have := P.mul_mem_left ((u⁻¹ : (Loc prm)ˣ) : Loc prm) h
  rwa [← mul_assoc, Units.inv_mul, one_mul] at this

/-- **Heitmann's Lemma 2.2**: `R` is a principal ideal domain (every nonzero prime is some
`fᵢR`). -/
theorem isPrincipalIdealRing : IsPrincipalIdealRing (Loc prm) := by
  refine IsPrincipalIdealRing.of_prime fun P hP => ?_
  by_cases hbot : P = ⊥
  · subst hbot; exact bot_isPrincipal
  obtain ⟨r, hrP, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨L, u, rfl⟩ := exists_factor_loc prm r hr0
  obtain ⟨i, -, hiP⟩ := exists_mem_of_prod_mem prm hP L (prod_mem_of_mem prm hrP)
  refine ⟨⟨fR prm i, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hiP)⟩⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; exact zero_mem _
  obtain ⟨L', u', rfl⟩ := exists_factor_loc prm z hz0
  rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
  by_cases hi : i ∈ L'
  · exact Dvd.dvd.mul_left (List.dvd_prod (List.mem_map_of_mem hi)) _
  · exfalso
    obtain ⟨j, hj, hjP⟩ := exists_mem_of_prod_mem prm hP L' (prod_mem_of_mem prm hz)
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    obtain ⟨a, b, hab⟩ := fR_coprime prm hij
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hab ▸ add_mem (P.mul_mem_left a hiP) (P.mul_mem_left b hjP)))

/-- **`fⱼR` is a prime ideal of `R`** (the image of the prime `Pⱼ`, which misses `S`). -/
theorem span_fR_isPrime (j : ℕ) : (Ideal.span {fR prm j}).IsPrime := by
  have h := IsLocalization.isPrime_of_isPrime_disjoint (R_194.Sm prm) (Loc prm) (R_194.P prm j)
    (P_isPrime prm j) (Set.disjoint_left.mpr fun _ ha hP => (Sm_le_primeCompl prm j ha) hP)
  simp only [R_194.P, R_194.Core.P, Ideal.map_span, Set.image_singleton] at h
  rwa [← fR_eq] at h

/-- A nonzero element of `R` is divisible by only finitely many `fⱼ`; in particular not by all. -/
theorem exists_not_fR_dvd (z : Loc prm) (hz : z ≠ 0) : ∃ j, ¬ fR prm j ∣ z := by
  obtain ⟨L, u, rfl⟩ := exists_factor_loc prm z hz
  refine ⟨L.sum + 1, fun hd => ?_⟩
  have hQ := span_fR_isPrime prm (L.sum + 1)
  have hmem : (u : Loc prm) * (L.map (fR prm)).prod ∈ Ideal.span {fR prm (L.sum + 1)} :=
    Ideal.mem_span_singleton.mpr hd
  obtain ⟨i, hi, hiQ⟩ := exists_mem_of_prod_mem prm hQ L (prod_mem_of_mem prm hmem)
  have hij : i ≠ L.sum + 1 := by
    have := List.le_sum_of_mem hi
    omega
  obtain ⟨a, b, hab⟩ := fR_coprime prm hij
  exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ add_mem (Ideal.mul_mem_left _ a hiQ)
    (Ideal.mul_mem_left _ b (Ideal.subset_span rfl))))

end R_194

end DartLean
