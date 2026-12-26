module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.RingProperties.P_141.Def
public import Mathlib.Algebra.DualNumber
public import Mathlib.Tactic.ENatToNat
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

/-! # A zero-dimensional ring with J-1 stalks that is not J-1

`R_100204 = A := {f ∈ ∏_ℕ 𝔽₂[ε] : f is eventually a constant scalar c ∈ 𝔽₂}`,
i.e. `𝔽₂·1 ⊕ ⨁_ℕ 𝔽₂[ε]`
(the ring `k ⋉ ⨁_ℕ k[t]/(t²)` of `P_141/MetaRefutations.lean`, with `k = 𝔽₂`).

* **Every prime is maximal** (`isMaximal_of_isPrime`): `f²` is idempotent for every `f ∈ A`
  (`(a + bε)² = a² = a` in characteristic `2`), so in the domain `A ⧸ 𝔭` every nonzero `f̄` has
  `f̄² = 1`.  Hence every stalk `A_𝔭` is a zero-dimensional local ring, whose `Spec` is one point,
  so every stalk is trivially J-1.
* **`A` is not J-1** (`not_isOpen_regularLocus`).  Let `𝔫` be a maximal ideal containing the
  eventually-zero sequences.  Every `x ∈ 𝔫` is eventually `0` and so is killed by an indicator
  `s ∉ 𝔫` of a tail, hence `A_𝔫` is a field — a regular point.  Every basic open `D(g) ∋ 𝔫` has
  `g` eventually `1`, so it contains a coordinate prime `𝔮ₙ = {f : (fₙ).fst = 0}`; but `A_{𝔮ₙ}`
  contains the nonzero square-zero element `εₙ`, so it is not a domain, hence not regular.

This refutes `MP_11` ("is local") for `P_141` (J-1). -/

universe u

namespace DartLean

namespace DualSeq

/-- `𝔽₂[ε]`. -/
abbrev D : Type := TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- The index type `ℕ`, lifted to `Type u`. -/
abbrev ι : Type u := ULift.{u} ℕ

open TrivSqZeroExt

/-- The sequences in `∏_ℕ 𝔽₂[ε]` that are eventually equal to a constant scalar. -/
def A : Subring (ι.{u} → D) where
  carrier := {f | ∃ N : ℕ, ∃ c : ZMod 2, ∀ n : ι.{u}, N ≤ n.down → f n = inl c}
  mul_mem' := by
    rintro f g ⟨N, c, hf⟩ ⟨M, d, hg⟩
    exact ⟨max N M, c * d, fun n hn => by
      simp only [Pi.mul_apply, hf n (le_of_max_le_left hn), hg n (le_of_max_le_right hn),
        inl_mul]⟩
  one_mem' := ⟨0, 1, fun n _ => by simp⟩
  add_mem' := by
    rintro f g ⟨N, c, hf⟩ ⟨M, d, hg⟩
    exact ⟨max N M, c + d, fun n hn => by
      simp only [Pi.add_apply, hf n (le_of_max_le_left hn), hg n (le_of_max_le_right hn),
        inl_add]⟩
  zero_mem' := ⟨0, 0, fun n _ => by simp⟩
  neg_mem' := by
    rintro f ⟨N, c, hf⟩
    exact ⟨N, -c, fun n hn => by simp only [Pi.neg_apply, hf n hn, inl_neg]⟩

end DualSeq

/-- **R_100204**: the sequences in `∏_ℕ 𝔽₂[ε]` that are eventually a constant scalar. -/
abbrev R_100204 : Type u := DualSeq.A.{u}

namespace DualSeq

open TrivSqZeroExt

theorem D_sq_idem (x : D) : (x * x) * (x * x) = x * x := by
  ext
  · simp only [fst_mul]
    generalize x.fst = a
    revert a; decide
  · simp only [snd_mul, fst_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    generalize x.fst = a
    generalize x.snd = b
    revert a b; decide

theorem R_sq_idem (x : R_100204.{u}) : (x * x) * (x * x) = x * x :=
  Subtype.ext (funext fun n => D_sq_idem (x.val n))

/-- **Every prime of `A` is maximal.** -/
theorem isMaximal_of_isPrime (p : Ideal R_100204.{u}) [p.IsPrime] : p.IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField p ⟨?_, fun a b => mul_comm a b, ?_⟩
  · exact (Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)).exists_pair_ne
  · intro y hy
    refine ⟨y, ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := congrArg (Ideal.Quotient.mk p) (R_sq_idem x)
    simp only [map_mul] at h
    set z := Ideal.Quotient.mk p x
    have hz : z * z ≠ 0 := mul_ne_zero hy hy
    have : z * z * (z * z - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz)

instance : Ring.KrullDimLE 0 R_100204.{u} := .mk₀ fun p _ => isMaximal_of_isPrime p

/-- Every stalk of `A` has a one-point spectrum, so it is J-1. -/
theorem P_141_stalk (p : Ideal R_100204.{u}) [p.IsPrime] : P_141.left (Localization.AtPrime p) := by
  have hmin : p ∈ minimalPrimes R_100204.{u} := by
    rw [Ring.KrullDimLE.minimalPrimes_eq_setOfPred_isPrime]; exact ‹_›
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) :=
    Ring.KrullDimLE.of_isLocalization p hmin _
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus (Localization.AtPrime p))
  have : DiscreteTopology (PrimeSpectrum (Localization.AtPrime p)) := inferInstance
  exact isOpen_discrete _

/-- The coordinate-`n` scalar part `A → 𝔽₂`. -/
def ev (n : ℕ) : R_100204.{u} →+* ZMod 2 :=
  ((fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom.comp (Pi.evalRingHom (fun _ : ι.{u} => D)
    (ULift.up n))).comp A.subtype

theorem ev_apply (n : ℕ) (f : R_100204.{u}) : ev n f = (f.val (ULift.up n)).fst := rfl

/-- The coordinate prime `𝔮ₙ`. -/
def q (n : ℕ) : Ideal R_100204.{u} := RingHom.ker (ev n)

instance (n : ℕ) : (q.{u} n).IsPrime := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact RingHom.ker_isPrime _

/-- `εₙ`, the square-zero element supported at coordinate `n`. -/
def eps (n : ℕ) : R_100204.{u} :=
  ⟨(Pi.single (ULift.up n) (inr 1 : D) : ι.{u} → D), ⟨n + 1, 0, fun m hm => by
    have : m ≠ ULift.up n := fun h => by subst h; simp at hm
    simp [this]⟩⟩

/-- A square-zero element that survives in `S_𝔭` rules out `𝔭` as a regular point. -/
theorem notMem_regularLocus_of_mul_self_eq_zero {S : Type u} [CommRing S] (p : PrimeSpectrum S)
    (x : S) (hx2 : x * x = 0) (hx : ∀ s : S, s ∉ p.asIdeal → s * x ≠ 0) :
    p ∉ regularLocus S := by
  intro hreg
  have hreg' : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hreg
  have : IsDomain (Localization.AtPrime p.asIdeal) := isDomain_of_isRegularLocalRing _
  have hsq : algebraMap S (Localization.AtPrime p.asIdeal) x *
      algebraMap S (Localization.AtPrime p.asIdeal) x = 0 := by
    rw [← map_mul, hx2, map_zero]
  have h0 : algebraMap S (Localization.AtPrime p.asIdeal) x = 0 := mul_self_eq_zero.mp hsq
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) x).mp h0
  exact hx s s.property hs

/-- **The coordinate primes are not regular points**: `εₙ` survives in `A_{𝔮ₙ}`. -/
theorem q_notMem_regularLocus (n : ℕ) :
    (⟨q.{u} n, inferInstance⟩ : PrimeSpectrum R_100204.{u}) ∉ regularLocus R_100204.{u} := by
  refine notMem_regularLocus_of_mul_self_eq_zero _ (eps n) ?_ ?_
  · apply Subtype.ext; funext m
    change (Pi.single (ULift.up n) (inr (1 : ZMod 2) : D) : ι.{u} → D) m *
      (Pi.single (ULift.up n) (inr (1 : ZMod 2) : D) : ι.{u} → D) m = 0
    by_cases hm : m = ULift.up n
    · subst hm; simp
    · simp [hm]
  · intro s hs1 hs
    have := congrArg (fun f : R_100204.{u} => (f.val (ULift.up n)).snd) hs
    simp only [eps, Subring.coe_mul, Pi.mul_apply, Pi.single_eq_same, snd_mul, fst_inr, snd_inr,
      smul_eq_mul, mul_one, ZeroMemClass.coe_zero, Pi.zero_apply, snd_zero,
      MulOpposite.op_zero, zero_smul, add_zero] at this
    exact hs1 (by change ev n s = 0; rw [ev_apply]; exact this)

/-- The eventually-zero sequences. -/
def F : Ideal R_100204.{u} where
  carrier := {f | ∃ N : ℕ, ∀ n : ι.{u}, N ≤ n.down → f.val n = 0}
  add_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    exact ⟨max N M, fun n hn => by
      simp [hf n (le_of_max_le_left hn), hg n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨N, hf⟩
    exact ⟨N, fun n hn => by simp [hf n hn]⟩

theorem one_notMem_F : (1 : R_100204.{u}) ∉ F := by
  rintro ⟨N, hN⟩
  have := congrArg fst (hN (ULift.up N) le_rfl)
  simp at this

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- An element outside a maximal ideal containing `F` is eventually `1`; an element inside it
lies in `F`. -/
theorem mem_F_of_mem (m : Ideal R_100204.{u}) (hm : m.IsMaximal) (hFm : F ≤ m) {x : R_100204.{u}}
    (hx : x ∈ m) : x ∈ F := by
  obtain ⟨N, c, hN⟩ := x.property
  rcases zmod2_cases c with rfl | rfl
  · exact ⟨N, fun n hn => by simpa using hN n hn⟩
  · exfalso
    have h1 : (1 - x) ∈ F := ⟨N, fun n hn => by
      change (1 : ι.{u} → D) n - x.val n = 0
      rw [hN n hn]; simp⟩
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa using m.add_mem (hFm h1) hx))

/-- The tail indicator `1_{[N, ∞)}`. -/
def tail (N : ℕ) : R_100204.{u} :=
  ⟨fun n => if N ≤ n.down then 1 else 0, ⟨N, 1, fun n hn => by simp [hn]⟩⟩

theorem one_sub_tail_mem_F (N : ℕ) : 1 - tail.{u} N ∈ F :=
  ⟨N, fun n hn => by
    change (1 : ι.{u} → D) n - (if N ≤ n.down then 1 else 0) = 0
    simp [hn]⟩

/-- **The regular point at infinity**: `A_𝔫` is a field. -/
theorem mem_regularLocus (m : Ideal R_100204.{u}) [hm : m.IsMaximal] (hFm : F ≤ m) :
    (⟨m, hm.isPrime⟩ : PrimeSpectrum R_100204.{u}) ∈ regularLocus R_100204.{u} := by
  change IsRegularLocalRing (Localization.AtPrime m)
  have hbot : IsLocalRing.maximalIdeal (Localization.AtPrime m) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨N, hN⟩ := mem_F_of_mem m hm hFm hx
    rw [Ideal.mem_comap, Ideal.mem_bot]
    refine (IsLocalization.map_eq_zero_iff m.primeCompl _ x).mpr ⟨⟨tail N, fun ht => ?_⟩, ?_⟩
    · exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        simpa using m.add_mem (hFm (one_sub_tail_mem_F N)) ht))
    · apply Subtype.ext; funext n
      change (if N ≤ n.down then (1 : D) else 0) * x.val n = 0
      by_cases hn : N ≤ n.down
      · simp [hn, hN n hn]
      · simp [hn]
  have hK : IsField (Localization.AtPrime m) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot
  let _ : Field (Localization.AtPrime m) := hK.toField
  infer_instance

/-- **`A` is not J-1.** -/
theorem not_isOpen_regularLocus : ¬ IsOpen (regularLocus R_100204.{u}) := by
  intro hopen
  obtain ⟨m, hm, hFm⟩ := Ideal.exists_le_maximal F (fun h => one_notMem_F (h ▸ Submodule.mem_top))
  have hmem := mem_regularLocus m hFm
  obtain ⟨V, ⟨g, rfl⟩, hmV, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem hopen
  have hg : (g : R_100204.{u}) ∉ m := hmV
  obtain ⟨N, c, hN⟩ := (g : R_100204.{u}).property
  rcases zmod2_cases c with rfl | rfl
  · exact hg (hFm ⟨N, fun n hn => by simpa using hN n hn⟩)
  · refine q_notMem_regularLocus N (hVU ?_)
    change (g : R_100204.{u}) ∉ q N
    change ev N (g : R_100204.{u}) ≠ 0
    rw [ev_apply, hN (ULift.up N) le_rfl]
    simp

end DualSeq

end DartLean
