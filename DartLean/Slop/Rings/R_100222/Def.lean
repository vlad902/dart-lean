module

public import DartLean.Slop.Rings.R_100215.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # A commutative ring with finitely many annihilators whose `R[X]` and `PowerSeries R` lack ACC⊥

**Witness.**  A cube-zero commutative `𝔽₂`-algebra `R = 𝔽₂ ⊕ V ⊕ W` (the `Trunc2` model of
`DartLean/Slop/Rings/R_100215/Def.lean`) with

* `V = A × B`, where `A = B = 𝔽₂⟦X⟧` serve only as coefficient spaces: the coefficients
  `2m, 2m+1` of `a ∈ A` are the coordinates of `a` along `s_m, t_m`, and the coefficients
  `3n, 3n+1, 3n+2` of `b ∈ B` those along `v_{n,0}, v_{n,1}, v_{n,2}`;
* `W = 𝔽₂⟦X⟧ × 𝔽₂⟦X⟧ × (ℕ → ℕ → Fin 3 → 𝔽₂)` and
  `μ (a, b) (a', b') = (a a', b b', γ a b' + γ a' b)`, where the `(m, n)` block of `γ a b` is
  `g (m = n) (s/t-block m of a) (v-block n of b)` with
  `g e σ λ = (σ₀λ₁ + σ₁λ₀, σ₀λ₂ + σ₁λ₁, if e then σ₀(λ₁ + λ₂) else 0)`.

In `R[X]`, `φ_m = s_m + t_m X` and `ψ_n = v_{n,0} + v_{n,1} X + v_{n,2} X²` satisfy
`ψ_n φ_m = 0 ⇔ m ≠ n`, so `Ann {φ_m : m ≥ k}` is strictly increasing and `Ann {ψ_n : n < k}` is
strictly decreasing: neither ACC nor DCC on annihilators holds in `R[X]`, nor in `PowerSeries R`.

But `R` has only **finitely many** annihilators.  The `A ⋅ A` and `B ⋅ B` components of `μ` are
products in the domain `𝔽₂⟦X⟧`, which rules out "mixed" zero-divisor pairs; and the `A ⋅ B`
component vanishes blockwise exactly on the matched pairs `(σ, λ)` of `g`, a relation that does
not depend on whether the block is diagonal (`g_eq_zero_iff_false`, a finite check).  Hence the
annihilator of any subset is determined by two booleans and two subsets of the finite block
types `Fin 2 → 𝔽₂`, `Fin 3 → 𝔽₂` (`perp_eq`).

This is a degree-two truncation in the spirit of J. W. Kerr, *The polynomial ring over a Goldie
ring need not be a Goldie ring*, J. Algebra **134** (1990) 344–352 (whose `pᵢ(t) q_k(t)` vanishes
at `t = 0` and `t = 1`, which is what makes the specialisation `t ↦ 1` harmless over `𝔽₂`) and of
M. Roitman, *On Mori domains and commutative rings with CC¹ II*, J. Pure Appl. Algebra **61**
(1989) 53–77, §3 (a cube-zero ring with CC¹ whose power series ring lacks CC¹).  Here the product
`ψ_n(t) φ_n(t)` is `α (t + t²)`, again vanishing at both points of `𝔽₂`; over a larger field the
specialisation `t ↦ c ∉ {0, 1}` would give an infinite triangular system inside `R` itself. -/

namespace DartLean

namespace R_100222

noncomputable section

open PowerSeries

/-- The ground field `𝔽₂`. -/
abbrev F := ZMod 2

/-- The `s/t`-coordinate space. -/
abbrev A := PowerSeries F

/-- The `v`-coordinate space. -/
abbrev B := PowerSeries F

/-- The degree-one part `V = A × B`. -/
abbrev V := A × B

/-- The mixed part of the degree-two component. -/
abbrev WAB := ℕ → ℕ → Fin 3 → F

/-- The degree-two part `W`. -/
abbrev W := PowerSeries F × PowerSeries F × WAB

/-- The `m`-th `(s, t)`-block of `a ∈ A`. -/
def blkA (a : A) (m : ℕ) : Fin 2 → F := ![coeff (2 * m) a, coeff (2 * m + 1) a]

/-- The `n`-th `(v₀, v₁, v₂)`-block of `b ∈ B`. -/
def blkB (b : B) (n : ℕ) : Fin 3 → F :=
  ![coeff (3 * n) b, coeff (3 * n + 1) b, coeff (3 * n + 2) b]

/-- The block pairing. -/
def g (e : Bool) (σ : Fin 2 → F) (l : Fin 3 → F) : Fin 3 → F :=
  ![σ 0 * l 1 + σ 1 * l 0, σ 0 * l 2 + σ 1 * l 1, if e then σ 0 * (l 1 + l 2) else 0]

/-- The mixed pairing `A × B → WAB`. -/
def γ (a : A) (b : B) : WAB := fun m n => g (decide (m = n)) (blkA a m) (blkB b n)

@[simp] lemma blkA_zero (m : ℕ) : blkA 0 m = 0 := by
  funext i; fin_cases i <;> simp [blkA]

@[simp] lemma blkB_zero (n : ℕ) : blkB 0 n = 0 := by
  funext i; fin_cases i <;> simp [blkB]

lemma blkA_add (a a' : A) (m : ℕ) : blkA (a + a') m = blkA a m + blkA a' m := by
  funext i; fin_cases i <;> simp [blkA]

lemma blkB_add (b b' : B) (n : ℕ) : blkB (b + b') n = blkB b n + blkB b' n := by
  funext i; fin_cases i <;> simp [blkB]

lemma blkA_smul (c : F) (a : A) (m : ℕ) : blkA (c • a) m = c • blkA a m := by
  funext i; fin_cases i <;> simp [blkA]

lemma blkB_smul (c : F) (b : B) (n : ℕ) : blkB (c • b) n = c • blkB b n := by
  funext i; fin_cases i <;> simp [blkB]

@[simp] lemma g_zero_left (e : Bool) (l : Fin 3 → F) : g e 0 l = 0 := by
  funext i; fin_cases i <;> simp [g]

@[simp] lemma g_zero_right (e : Bool) (σ : Fin 2 → F) : g e σ 0 = 0 := by
  funext i; fin_cases i <;> simp [g]

lemma g_add_left (e : Bool) (σ σ' : Fin 2 → F) (l : Fin 3 → F) :
    g e (σ + σ') l = g e σ l + g e σ' l := by
  funext i; fin_cases i <;> cases e <;> simp [g] <;> ring

lemma g_add_right (e : Bool) (σ : Fin 2 → F) (l l' : Fin 3 → F) :
    g e σ (l + l') = g e σ l + g e σ l' := by
  funext i; fin_cases i <;> cases e <;> simp [g] <;> ring

lemma g_smul_left (e : Bool) (c : F) (σ : Fin 2 → F) (l : Fin 3 → F) :
    g e (c • σ) l = c • g e σ l := by
  funext i; fin_cases i <;> cases e <;> simp [g] <;> ring

lemma g_smul_right (e : Bool) (c : F) (σ : Fin 2 → F) (l : Fin 3 → F) :
    g e σ (c • l) = c • g e σ l := by
  funext i; fin_cases i <;> cases e <;> simp [g] <;> ring

/-- **The key finite check**: whether a block pair is killed by `g` does not depend on whether
the block is diagonal. -/
theorem g_eq_zero_iff_false : ∀ (e : Bool) (σ : Fin 2 → F) (l : Fin 3 → F),
    g e σ l = 0 ↔ g false σ l = 0 := by
  decide +kernel

@[simp] lemma γ_zero_left (b : B) : γ 0 b = 0 := by
  funext m n; simp [γ]

@[simp] lemma γ_zero_right (a : A) : γ a 0 = 0 := by
  funext m n; simp [γ]

lemma γ_add_left (a a' : A) (b : B) : γ (a + a') b = γ a b + γ a' b := by
  funext m n; simp [γ, blkA_add, g_add_left]

lemma γ_add_right (a : A) (b b' : B) : γ a (b + b') = γ a b + γ a b' := by
  funext m n; simp [γ, blkB_add, g_add_right]

lemma γ_smul_left (c : F) (a : A) (b : B) : γ (c • a) b = c • γ a b := by
  funext m n; simp [γ, blkA_smul, g_smul_left]

lemma γ_smul_right (c : F) (a : A) (b : B) : γ a (c • b) = c • γ a b := by
  funext m n; simp [γ, blkB_smul, g_smul_right]

/-- Two blocks are *matched* when `g` kills them. -/
def Matched (σ : Fin 2 → F) (l : Fin 3 → F) : Prop := g false σ l = 0

lemma γ_eq_zero_iff (a : A) (b : B) :
    γ a b = 0 ↔ ∀ m n, Matched (blkA a m) (blkB b n) := by
  constructor
  · intro h m n
    have := congrFun (congrFun h m) n
    exact (g_eq_zero_iff_false _ _ _).mp this
  · intro h
    funext m n
    exact (g_eq_zero_iff_false _ _ _).mpr (h m n)

lemma eq_zero_of_blkA (a : A) (h : ∀ m, blkA a m = 0) : a = 0 := by
  ext k
  have hk := congrFun (h (k / 2)) ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
  · have : k = 2 * (k / 2) := by omega
    simp only [blkA, h2] at hk
    rw [this]; simpa using hk
  · have : k = 2 * (k / 2) + 1 := by omega
    simp only [blkA, h2] at hk
    rw [this]; simpa using hk

lemma eq_zero_of_blkB (b : B) (h : ∀ n, blkB b n = 0) : b = 0 := by
  ext k
  have hk := congrFun (h (k / 3)) ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · have : k = 3 * (k / 3) := by omega
    simp only [blkB, h3] at hk
    rw [this]; simpa using hk
  · have : k = 3 * (k / 3) + 1 := by omega
    simp only [blkB, h3] at hk
    rw [this]; simpa using hk
  · have : k = 3 * (k / 3) + 2 := by omega
    simp only [blkB, h3] at hk
    rw [this]; simpa using hk

/-- The multiplication `V × V → W`. -/
def μFun (x y : V) : W := (x.1 * y.1, x.2 * y.2, γ x.1 y.2 + γ y.1 x.2)

/-- `μFun` as a bilinear map. -/
def μ : V →ₗ[F] V →ₗ[F] W :=
  LinearMap.mk₂ F μFun
    (fun x x' y => by
      simp only [μFun, Prod.fst_add, Prod.snd_add, add_mul, γ_add_left, γ_add_right,
        Prod.mk_add_mk]
      congr 2; abel)
    (fun c x y => by
      simp only [μFun, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, γ_smul_left,
        γ_smul_right, Prod.smul_mk, smul_add])
    (fun x y y' => by
      simp only [μFun, Prod.fst_add, Prod.snd_add, mul_add, γ_add_left, γ_add_right,
        Prod.mk_add_mk]
      congr 2; abel)
    (fun c x y => by
      simp only [μFun, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, γ_smul_left,
        γ_smul_right, Prod.smul_mk, smul_add])

@[simp] lemma μ_apply (x y : V) : μ x y = μFun x y := rfl

lemma μ_comm (x y : V) : μ x y = μ y x := by
  simp only [μ_apply, μFun, mul_comm x.1, mul_comm x.2, add_comm (γ x.1 y.2)]

/-- The witness ring. -/
abbrev R := Trunc2 μ

instance : CommRing R :=
  { (inferInstance : Ring R) with
    mul_comm := fun x y => Trunc2.ext (by simp [mul_comm]) (by simp [add_comm])
      (by simp only [Trunc2.mul_w]; rw [μ_comm]; abel) }

/-! ### Annihilators of `R` -/

lemma μ_eq_zero_iff (x y : V) :
    μ x y = 0 ↔ x.1 * y.1 = 0 ∧ x.2 * y.2 = 0 ∧ γ x.1 y.2 + γ y.1 x.2 = 0 := by
  simp only [μ_apply, μFun, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- The (right) orthogonal of a set of degree-one vectors. -/
def perp (S : Set V) : Set V := {x | ∀ y ∈ S, μ x y = 0}

/-- The finitely-indexed family of all orthogonals. -/
def PF (hA hB : Prop) (SA : Set (Fin 2 → F)) (SB : Set (Fin 3 → F)) : Set V :=
  {x | (hA → x.1 = 0) ∧ (hB → x.2 = 0) ∧ (∀ n, ∀ σ ∈ SA, Matched σ (blkB x.2 n)) ∧
    (∀ m, ∀ l ∈ SB, Matched (blkA x.1 m) l)}

/-- Every orthogonal belongs to the finite family `PF`. -/
theorem perp_eq (S : Set V) : perp S = PF (∃ y ∈ S, y.1 ≠ 0) (∃ y ∈ S, y.2 ≠ 0)
    {σ | ∃ y ∈ S, ∃ m, blkA y.1 m = σ} {l | ∃ y ∈ S, ∃ n, blkB y.2 n = l} := by
  ext x
  simp only [perp, PF, Set.mem_ofPred_eq, μ_eq_zero_iff]
  constructor
  · intro h
    have h1 : (∃ y ∈ S, y.1 ≠ 0) → x.1 = 0 := fun ⟨y, hy, hy1⟩ =>
      (mul_eq_zero.mp (h y hy).1).resolve_right hy1
    have h2 : (∃ y ∈ S, y.2 ≠ 0) → x.2 = 0 := fun ⟨y, hy, hy2⟩ =>
      (mul_eq_zero.mp (h y hy).2.1).resolve_right hy2
    have hγ : ∀ y ∈ S, γ x.1 y.2 = 0 ∧ γ y.1 x.2 = 0 := by
      intro y hy
      have hs := (h y hy).2.2
      by_cases hy1 : y.1 = 0
      · rw [hy1, γ_zero_left, add_zero] at hs
        exact ⟨hs, by rw [hy1, γ_zero_left]⟩
      · have hx1 := h1 ⟨y, hy, hy1⟩
        rw [hx1, γ_zero_left, zero_add] at hs
        exact ⟨by rw [hx1, γ_zero_left], hs⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro n σ ⟨y, hy, m, rfl⟩
      exact (γ_eq_zero_iff _ _).mp (hγ y hy).2 m n
    · rintro m l ⟨y, hy, n, rfl⟩
      exact (γ_eq_zero_iff _ _).mp (hγ y hy).1 m n
  · rintro ⟨h1, h2, h3, h4⟩ y hy
    refine ⟨?_, ?_, ?_⟩
    · by_cases hy1 : y.1 = 0
      · simp [hy1]
      · simp [h1 ⟨y, hy, hy1⟩]
    · by_cases hy2 : y.2 = 0
      · simp [hy2]
      · simp [h2 ⟨y, hy, hy2⟩]
    · rw [(γ_eq_zero_iff _ _).mpr (fun m n => h4 m _ ⟨y, hy, n, rfl⟩),
        (γ_eq_zero_iff _ _).mpr (fun m n => h3 n _ ⟨y, hy, m, rfl⟩), add_zero]

/-- The left annihilator of a subset of `R`. -/
def annR (X : Set R) : Set R := {r | ∀ x ∈ X, r * x = 0}

/-- Index type of the annihilator family. -/
abbrev Idx := Prop × Prop × Set (Fin 2 → F) × Set (Fin 3 → F)

/-- The finite family containing every annihilator of `R`. -/
def annFam : Option (Option Idx) → Set R
  | none => {0}
  | some none => Set.univ
  | some (some i) => {r | r.s = 0 ∧ r.v ∈ PF i.1 i.2.1 i.2.2.1 i.2.2.2}

private lemma smul_cancel' {M : Type*} [AddCommGroup M] [Module F M] {c : F} {m : M}
    (hc : c ≠ 0) (h : c • m = 0) : m = 0 :=
  (smul_eq_zero.mp h).resolve_left hc

theorem annR_mem (X : Set R) : annR X ∈ Set.range annFam := by
  by_cases hu : ∃ x ∈ X, x.s ≠ 0
  · obtain ⟨x, hx, hxs⟩ := hu
    refine ⟨none, ?_⟩
    ext r
    simp only [annFam, annR, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl x _
      exact zero_mul x
    · intro h
      have e := h x hx
      have es := congrArg Trunc2.s e
      have ev := congrArg Trunc2.v e
      have ew := congrArg Trunc2.w e
      simp only [Trunc2.mul_s, Trunc2.mul_v, Trunc2.mul_w, Trunc2.zero_s, Trunc2.zero_v,
        Trunc2.zero_w] at es ev ew
      have hrs : r.s = 0 := (mul_eq_zero.mp es).resolve_right hxs
      rw [hrs, zero_smul, zero_add] at ev
      have hrv : r.v = 0 := smul_cancel' hxs ev
      rw [hrs, hrv, zero_smul, zero_add, map_zero, LinearMap.zero_apply, add_zero] at ew
      have hrw : r.w = 0 := smul_cancel' hxs ew
      exact Trunc2.ext (x := r) (y := 0) hrs hrv hrw
  push Not at hu
  by_cases hz : ∀ x ∈ X, x = 0
  · refine ⟨some none, ?_⟩
    ext r
    simp only [annFam, annR, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    intro x hx
    rw [hz x hx, mul_zero]
  push Not at hz
  obtain ⟨x0, hx0, hx0ne⟩ := hz
  set S : Set V := Trunc2.v '' X
  refine ⟨some (some ⟨∃ y ∈ S, y.1 ≠ 0, ∃ y ∈ S, y.2 ≠ 0,
    {σ | ∃ y ∈ S, ∃ m, blkA y.1 m = σ}, {l | ∃ y ∈ S, ∃ n, blkB y.2 n = l}⟩), ?_⟩
  ext r
  simp only [annFam, annR, Set.mem_ofPred_eq]
  rw [← perp_eq S]
  constructor
  · rintro ⟨hrs, hrv⟩ x hx
    have hxs := hu x hx
    have hμ : μ r.v x.v = 0 := hrv x.v ⟨x, hx, rfl⟩
    refine Trunc2.ext ?_ ?_ ?_
    · simp [hrs]
    · simp [hrs, hxs]
    · simp only [Trunc2.mul_w, Trunc2.zero_w, hrs, hxs, zero_smul, hμ, add_zero]
  · intro h
    have hrs : r.s = 0 := by
      by_contra hrs
      have e := h x0 hx0
      have ev := congrArg Trunc2.v e
      have ew := congrArg Trunc2.w e
      simp only [Trunc2.mul_v, Trunc2.mul_w, Trunc2.zero_v, Trunc2.zero_w, hu x0 hx0,
        zero_smul, add_zero] at ev ew
      have hv : x0.v = 0 := smul_cancel' hrs ev
      rw [hv, map_zero, add_zero] at ew
      have hw : x0.w = 0 := smul_cancel' hrs ew
      exact hx0ne (Trunc2.ext (x := x0) (y := 0) (hu x0 hx0) hv hw)
    refine ⟨hrs, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have ew := congrArg Trunc2.w (h x hx)
    simpa only [Trunc2.mul_w, Trunc2.zero_w, hrs, hu x hx, zero_smul, zero_add] using ew

/-- `R` has only finitely many annihilators. -/
theorem annR_finite : (Set.range annFam).Finite := Set.finite_range annFam

end

/-! ### Chain conditions from finitely many annihilators -/

theorem P_89_of_finite_ann {S : Type*} [Ring S] (s : Set (Set S)) (hs : s.Finite)
    (h : ∀ X : Set S, {a : S | ∀ x ∈ X, a * x = 0} ∈ s) : P_89.left S := by
  intro f hf hmono
  have hmem : ∀ n, f n ∈ s := fun n => by
    obtain ⟨X, hX⟩ := hf n
    rw [hX]; exact h X
  obtain ⟨m, n, hmn, hfe⟩ := hs.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨m, ?_⟩
  have := monotone_nat_of_le_succ hmono (Nat.succ_le_of_lt hmn)
  rwa [← hfe] at this

theorem P_90_of_finite_ann {S : Type*} [Ring S] (s : Set (Set S)) (hs : s.Finite)
    (h : ∀ X : Set S, {a : S | ∀ x ∈ X, a * x = 0} ∈ s) : P_90.left S := by
  intro f hf hmono
  have hmem : ∀ n, f n ∈ s := fun n => by
    obtain ⟨X, hX⟩ := hf n
    rw [hX]; exact h X
  obtain ⟨m, n, hmn, hfe⟩ := hs.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨m, ?_⟩
  have := antitone_nat_of_succ_le hmono (Nat.succ_le_of_lt hmn)
  rwa [hfe]

theorem P_89_R : P_89.left R := P_89_of_finite_ann _ annR_finite annR_mem

theorem P_90_R : P_90.left R := P_90_of_finite_ann _ annR_finite annR_mem

/-! ### Orthogonal sequences kill both chain conditions -/

/-- If `ψ n * φ m = 0` exactly when `m ≠ n`, then `Ann {φ m : m ≥ k}` strictly increases. -/
theorem not_P_89_of_orth {S : Type*} [CommRing S] (φ ψ : ℕ → S)
    (h0 : ∀ m n, m ≠ n → ψ n * φ m = 0) (h1 : ∀ n, ψ n * φ n ≠ 0) : ¬ P_89.left S := by
  intro hP
  obtain ⟨k, hk⟩ := hP (fun k => {a | ∀ x ∈ φ '' {m | k ≤ m}, a * x = 0})
    (fun k => ⟨_, rfl⟩)
    (fun k a ha x ⟨m, hm, hx⟩ => ha x ⟨m, le_trans (Nat.le_succ k) hm, hx⟩)
  have hmem : ψ k ∈ {a | ∀ x ∈ φ '' {m | k + 1 ≤ m}, a * x = 0} := by
    rintro _ ⟨m, hm, rfl⟩
    exact h0 m k (by simp only [Set.mem_ofPred_eq] at hm; omega)
  exact h1 k (hk hmem (φ k) ⟨k, le_refl k, rfl⟩)

/-- If `ψ n * φ m = 0` exactly when `m ≠ n`, then `Ann {ψ n : n < k}` strictly decreases. -/
theorem not_P_90_of_orth {S : Type*} [CommRing S] (φ ψ : ℕ → S)
    (h0 : ∀ m n, m ≠ n → ψ n * φ m = 0) (h1 : ∀ n, ψ n * φ n ≠ 0) : ¬ P_90.left S := by
  intro hP
  obtain ⟨k, hk⟩ := hP (fun k => {a | ∀ x ∈ ψ '' {n | n < k}, a * x = 0})
    (fun k => ⟨_, rfl⟩)
    (fun k a ha x ⟨n, hn, hx⟩ => ha x ⟨n, Nat.lt_succ_of_lt hn, hx⟩)
  have hmem : φ k ∈ {a | ∀ x ∈ ψ '' {n | n < k}, a * x = 0} := by
    rintro _ ⟨n, hn, rfl⟩
    rw [mul_comm]
    exact h0 k n (by simp only [Set.mem_ofPred_eq] at hn; omega)
  apply h1 k
  rw [mul_comm]
  exact hk hmem (ψ k) ⟨k, Nat.lt_succ_self k, rfl⟩

/-! ### The orthogonal sequences in `R[X]` -/

noncomputable section

open Polynomial

/-- The degree-one element with `A`-coordinate `a`. -/
def ofA (a : A) : R := ⟨0, (a, 0), 0⟩

/-- The degree-one element with `B`-coordinate `b`. -/
def ofB (b : B) : R := ⟨0, (0, b), 0⟩

/-- The degree-two element with mixed coordinate `z`. -/
def ofW (z : WAB) : R := ⟨0, 0, (0, 0, z)⟩

lemma ofB_mul_ofA (b : B) (a : A) : ofB b * ofA a = ofW (γ a b) := by
  refine Trunc2.ext ?_ ?_ ?_
  · simp [ofA, ofB, ofW]
  · simp [ofA, ofB, ofW]
  · simp [ofA, ofB, ofW, μFun]

lemma ofW_add (z z' : WAB) : ofW z + ofW z' = ofW (z + z') := by
  refine Trunc2.ext ?_ ?_ ?_ <;> simp [ofW]

@[simp] lemma ofW_zero : ofW 0 = 0 := by
  refine Trunc2.ext ?_ ?_ ?_ <;> simp [ofW]

lemma ofW_ne_zero {z : WAB} (hz : z ≠ 0) : ofW z ≠ 0 := by
  intro h
  apply hz
  have := congrArg (fun r : R => r.w.2.2) h
  simpa [ofW] using this

lemma blkA_monoS (m m' : ℕ) :
    blkA (PowerSeries.monomial (2 * m) 1) m' = if m' = m then ![1, 0] else 0 := by
  funext j
  fin_cases j <;> simp only [blkA, PowerSeries.coeff_monomial] <;> split_ifs <;> simp <;> omega

lemma blkA_monoT (m m' : ℕ) :
    blkA (PowerSeries.monomial (2 * m + 1) 1) m' = if m' = m then ![0, 1] else 0 := by
  funext j
  fin_cases j <;> simp only [blkA, PowerSeries.coeff_monomial] <;> split_ifs <;> simp <;> omega

lemma blkB_mono0 (n n' : ℕ) :
    blkB (PowerSeries.monomial (3 * n) 1) n' = if n' = n then ![1, 0, 0] else 0 := by
  funext j
  fin_cases j <;> simp only [blkB, PowerSeries.coeff_monomial] <;> split_ifs <;> simp <;> omega

lemma blkB_mono1 (n n' : ℕ) :
    blkB (PowerSeries.monomial (3 * n + 1) 1) n' = if n' = n then ![0, 1, 0] else 0 := by
  funext j
  fin_cases j <;> simp only [blkB, PowerSeries.coeff_monomial] <;> split_ifs <;> simp <;> omega

lemma blkB_mono2 (n n' : ℕ) :
    blkB (PowerSeries.monomial (3 * n + 2) 1) n' = if n' = n then ![0, 0, 1] else 0 := by
  funext j
  fin_cases j <;> simp only [blkB, PowerSeries.coeff_monomial] <;> split_ifs <;> simp <;> omega

/-- `s_m`. -/
def sE (m : ℕ) : R := ofA (PowerSeries.monomial (2 * m) 1)
/-- `t_m`. -/
def tE (m : ℕ) : R := ofA (PowerSeries.monomial (2 * m + 1) 1)
/-- `v_{n,0}`. -/
def v0 (n : ℕ) : R := ofB (PowerSeries.monomial (3 * n) 1)
/-- `v_{n,1}`. -/
def v1 (n : ℕ) : R := ofB (PowerSeries.monomial (3 * n + 1) 1)
/-- `v_{n,2}`. -/
def v2 (n : ℕ) : R := ofB (PowerSeries.monomial (3 * n + 2) 1)

/-- The mixed coordinate of the surviving product. -/
def D (m n : ℕ) : WAB := fun m' n' => if m' = m ∧ n' = n ∧ m = n then ![0, 0, 1] else 0

lemma v0_mul_sE (m n : ℕ) : v0 n * sE m = 0 := by
  rw [v0, sE, ofB_mul_ofA, ← ofW_zero]
  congr 1
  funext m' n'
  simp only [γ, blkA_monoS, blkB_mono0]
  split_ifs <;> simp [g]

lemma v2_mul_tE (m n : ℕ) : v2 n * tE m = 0 := by
  rw [v2, tE, ofB_mul_ofA, ← ofW_zero]
  congr 1
  funext m' n'
  simp only [γ, blkA_monoT, blkB_mono2]
  split_ifs <;> simp [g]

lemma c1_eq (m n : ℕ) : v0 n * tE m + v1 n * sE m = ofW (D m n) := by
  rw [v0, v1, tE, sE, ofB_mul_ofA, ofB_mul_ofA, ofW_add]
  congr 1
  funext m' n' j
  simp only [Pi.add_apply, γ, blkA_monoS, blkA_monoT, blkB_mono0, blkB_mono1, D]
  by_cases hm : m' = m
  · by_cases hn : n' = n
    · subst hm hn
      by_cases he : m' = n' <;> fin_cases j <;> simp [g, he, show (1 : ZMod 2) + 1 = 0 from rfl]
    · simp [hn]
  · simp [hm]

lemma c2_eq (m n : ℕ) : v1 n * tE m + v2 n * sE m = ofW (D m n) := by
  rw [v1, v2, tE, sE, ofB_mul_ofA, ofB_mul_ofA, ofW_add]
  congr 1
  funext m' n' j
  simp only [Pi.add_apply, γ, blkA_monoS, blkA_monoT, blkB_mono1, blkB_mono2, D]
  by_cases hm : m' = m
  · by_cases hn : n' = n
    · subst hm hn
      by_cases he : m' = n' <;> fin_cases j <;> simp [g, he, show (1 : ZMod 2) + 1 = 0 from rfl]
    · simp [hn]
  · simp [hm]

lemma D_eq_zero {m n : ℕ} (h : m ≠ n) : D m n = 0 := by
  funext m' n'; simp [D, h]

lemma D_ne_zero (n : ℕ) : D n n ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h n) n) 2
  simp [D] at this

/-- `φ_m = s_m + t_m X`. -/
def φ (m : ℕ) : R[X] := C (sE m) + C (tE m) * X

/-- `ψ_n = v_{n,0} + v_{n,1} X + v_{n,2} X²`. -/
def ψ (n : ℕ) : R[X] := C (v0 n) + C (v1 n) * X + C (v2 n) * X ^ 2

lemma ψ_mul_φ (m n : ℕ) : ψ n * φ m = C (ofW (D m n)) * (X + X ^ 2) := by
  have e : ψ n * φ m = C (v0 n * sE m) + C (v0 n * tE m + v1 n * sE m) * X +
      C (v1 n * tE m + v2 n * sE m) * X ^ 2 + C (v2 n * tE m) * X ^ 3 := by
    simp only [ψ, φ, map_add, map_mul]; ring
  rw [e, v0_mul_sE, v2_mul_tE, c1_eq, c2_eq, map_zero]
  ring

lemma ψ_mul_φ_eq_zero {m n : ℕ} (h : m ≠ n) : ψ n * φ m = 0 := by
  rw [ψ_mul_φ, D_eq_zero h, ofW_zero, map_zero, zero_mul]

lemma ψ_mul_φ_self_ne_zero (n : ℕ) : ψ n * φ n ≠ 0 := by
  intro h
  have := congrArg (fun p : R[X] => p.coeff 1) h
  simp only [ψ_mul_φ, coeff_C_mul, coeff_add, coeff_X_one, coeff_X_pow, coeff_zero] at this
  simp only [OfNat.one_ne_ofNat, ite_false, add_zero, mul_one] at this
  exact ofW_ne_zero (D_ne_zero n) this

/-- `R[X]` fails ACC on annihilators. -/
theorem not_P_89_polynomial : ¬ P_89.left R[X] :=
  not_P_89_of_orth φ ψ (fun _ _ h => ψ_mul_φ_eq_zero h) ψ_mul_φ_self_ne_zero

/-- `R[X]` fails DCC on annihilators. -/
theorem not_P_90_polynomial : ¬ P_90.left R[X] :=
  not_P_90_of_orth φ ψ (fun _ _ h => ψ_mul_φ_eq_zero h) ψ_mul_φ_self_ne_zero

lemma coe_ψ_mul_φ (m n : ℕ) : ((ψ n : PowerSeries R) * (φ m : PowerSeries R)) = ((ψ n * φ m : R[X]) : PowerSeries R) :=
  (Polynomial.coe_mul _ _).symm

/-- `PowerSeries R` fails ACC on annihilators. -/
theorem not_P_89_powerSeries : ¬ P_89.left (PowerSeries R) :=
  not_P_89_of_orth (fun m => (φ m : PowerSeries R)) (fun n => (ψ n : PowerSeries R))
    (fun _ _ h => by rw [coe_ψ_mul_φ, ψ_mul_φ_eq_zero h, Polynomial.coe_zero])
    (fun n => by rw [coe_ψ_mul_φ, Ne, Polynomial.coe_eq_zero_iff]; exact ψ_mul_φ_self_ne_zero n)

/-- `PowerSeries R` fails DCC on annihilators. -/
theorem not_P_90_powerSeries : ¬ P_90.left (PowerSeries R) :=
  not_P_90_of_orth (fun m => (φ m : PowerSeries R)) (fun n => (ψ n : PowerSeries R))
    (fun _ _ h => by rw [coe_ψ_mul_φ, ψ_mul_φ_eq_zero h, Polynomial.coe_zero])
    (fun n => by rw [coe_ψ_mul_φ, Ne, Polynomial.coe_eq_zero_iff]; exact ψ_mul_φ_self_ne_zero n)

end

end R_100222

end DartLean
