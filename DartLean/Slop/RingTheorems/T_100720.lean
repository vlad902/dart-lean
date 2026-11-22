module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import Mathlib.RingTheory.Length

@[expose] public section

universe u

namespace DartLean

/-! # `T_100720` — semilocal ∧ left Bezout ⟹ left finite uniform dimension

**Proof.**  This project's own argument.  Let
`ℓ` be the length of `R ⧸ J` (finite: `R ⧸ J` is Artinian, hence Noetherian).  Given an
independent family of nonzero left ideals, pick `0 ≠ bₖ` in the `k`-th one for `k ≤ ℓ`.  Bezout
makes `Σ Rbₖ = Ra` principal; write `a = Σ sₖbₖ` and `bₖ = rₖa`.  The left ideals
`Cᵢ = {x : xa ∈ Ja + Σ_{k<i} Rbₖ}` contain `J` and increase strictly: `rᵢ ∈ C_{i+1} ∖ Cᵢ`, since
`bᵢ = ja + z` (`z ∈ Σ_{k<i} Rbₖ`, `j ∈ J`) gives `(1 - jsᵢ)bᵢ = z + Σ_{k≠i} jsₖbₖ`, which by
independence vanishes, and `1 - jsᵢ` is a unit.  Their images in `R ⧸ J` form a chain of length
`ℓ + 1`, too long.  (So in fact `udim ≤ length(R ⧸ J)`.)

Only the principality of finitely generated left ideals and the finite length of `R ⧸ J` are
used. -/

namespace SemilocalBezoutFUD

variable {R : Type u} [Ring R]

/-- **Semilocal + left Bezout ⟹ left finite uniform dimension.** -/
theorem not_exists_iSupIndep (hJ : IsArtinianRing (R ⧸ Ring.jacobson R)) (hB : IsBezout R) :
    ¬ ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f := by
  classical
  rintro ⟨f, hne, hind⟩
  set J := Ring.jacobson R with hJdef
  -- `R ⧸ J` has finite length as a left `R`-module.
  have : IsNoetherianRing (R ⧸ J) := inferInstance
  have hA : IsArtinian R (R ⧸ J) :=
    (Lenagan.quotientSubmoduleOrderIso J).toOrderEmbedding.wellFoundedLT
  have hN : IsNoetherian R (R ⧸ J) := isNoetherian_iff.mpr
    (Lenagan.quotientSubmoduleOrderIso J).toOrderEmbedding.wellFoundedGT
  obtain ⟨ℓ, hℓ⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top (R := R) (M := R ⧸ J))
  set n := ℓ + 1 with hn
  -- Nonzero elements of the family.
  have hex : ∀ k, ∃ b ∈ f k, b ≠ 0 := fun k ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hne k)
  choose b hbf hb0 using hex
  set N : ℕ → Submodule R R := fun k ↦ Submodule.span R {b k} with hNdef
  have hindN : iSupIndep N :=
    hind.mono fun k ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr (hbf k)
  -- Bezout: the span of `b 0, …, b (n-1)` is `Ra`.
  set I : Submodule R R := Submodule.span R (Set.range fun i : Fin n ↦ b i) with hI
  obtain ⟨a, ha⟩ := (hB.isPrincipal_of_FG I ⟨(Finset.univ.image fun i : Fin n ↦ b i),
    by simp [hI]⟩).principal
  have hbI : ∀ i : Fin n, b i ∈ I := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin n → R, ∑ i, s i • b i = a := by
    have : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
    exact Submodule.mem_span_range_iff_exists_fun R |>.mp this
  have hr : ∀ i : Fin n, ∃ r : R, r • a = b i := fun i ↦ by
    have := hbI i
    rw [ha] at this
    exact Submodule.mem_span_singleton.mp this
  choose r hr using hr
  set φ : R →ₗ[R] R := LinearMap.toSpanSingleton R R a with hφ
  have hφapp : ∀ x, φ x = x * a := fun x ↦ rfl
  set C : ℕ → Submodule R R :=
    fun i ↦ Submodule.comap φ (Submodule.map φ J ⊔ ⨆ (k : ℕ) (_ : k < i), N k) with hC
  have hJC : ∀ i, J ≤ C i := fun i x hx ↦
    Submodule.mem_sup_left (Submodule.mem_map_of_mem hx)
  have hCmono : ∀ i, C i ≤ C (i + 1) := fun i ↦
    Submodule.comap_mono (sup_le_sup_left (biSup_mono fun k hk ↦ Nat.lt_succ_of_lt hk) _)
  -- The key step: `rᵢ ∈ C (i+1) ∖ C i`.
  have hstrict : ∀ i : Fin n, C (i : ℕ) < C ((i : ℕ) + 1) := by
    intro i
    refine lt_of_le_of_ne (hCmono i) fun heq ↦ ?_
    have hmem : r i ∈ C ((i : ℕ) + 1) := by
      change φ (r i) ∈ Submodule.map φ J ⊔ ⨆ (k : ℕ) (_ : k < (i : ℕ) + 1), N k
      rw [hφapp, ← smul_eq_mul, hr i]
      exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (i : ℕ) (Submodule.mem_iSup_of_mem (Nat.lt_succ_self _)
          (Submodule.mem_span_singleton_self _)))
    rw [← heq] at hmem
    change φ (r i) ∈ Submodule.map φ J ⊔ ⨆ (k : ℕ) (_ : k < (i : ℕ)), N k at hmem
    rw [hφapp, ← smul_eq_mul, hr i] at hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨j, hj, rfl⟩ := Submodule.mem_map.mp hy
    rw [hφapp] at hyz
    -- `(1 - j sᵢ) bᵢ` lies in `N i` and in the span of the other `N k`.
    have hexp : j * a = ∑ k, (j * s k) * b k := by
      rw [← hs, Finset.mul_sum]
      simp [smul_eq_mul, mul_assoc]
    have hsplit : (1 - j * s i) * b i = z + ∑ k ∈ Finset.univ.erase i, (j * s k) * b k := by
      have := Finset.add_sum_erase Finset.univ (fun k ↦ (j * s k) * b k) (Finset.mem_univ i)
      rw [sub_mul, one_mul]
      calc b i - j * s i * b i = (j * a + z) - j * s i * b i := by rw [hyz]
        _ = z + ∑ k ∈ Finset.univ.erase i, (j * s k) * b k := by
          rw [hexp, ← this]; abel
    have hleft : (1 - j * s i) * b i ∈ N i :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hright : (1 - j * s i) * b i ∈ ⨆ (k : ℕ) (_ : k ≠ (i : ℕ)), N k := by
      rw [hsplit]
      refine add_mem ?_ (Submodule.sum_mem _ fun k hk ↦ ?_)
      · refine (iSup_mono fun k ↦ ?_ : (⨆ (k : ℕ) (_ : k < (i : ℕ)), N k) ≤ _) hz
        exact iSup_mono' fun hk ↦ ⟨hk.ne, le_rfl⟩
      · have hki : (k : ℕ) ≠ i := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        exact Submodule.mem_iSup_of_mem (k : ℕ) (Submodule.mem_iSup_of_mem hki
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    have hzero : (1 - j * s i) * b i = 0 :=
      (Submodule.disjoint_def.mp (hindN (i : ℕ))) _ hleft hright
    have hunit : IsUnit (1 - j * s i) := by
      have hjs : j * s i ∈ J := Ideal.mul_mem_right _ _ hj
      have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (x := j * s i)).mp hjs (-1)
      simpa [sub_eq_add_neg] using h
    exact hb0 i ((hunit.mul_right_eq_zero).mp hzero)
  -- Push the chain into `R ⧸ J`.
  set D : ℕ → Submodule R (R ⧸ J) := fun i ↦ Submodule.map J.mkQ (C i) with hD
  have hDstrict : ∀ i : Fin n, D (i : ℕ) < D ((i : ℕ) + 1) := by
    intro i
    refine lt_of_le_of_ne (Submodule.map_mono (hCmono i)) fun heq ↦ (hstrict i).ne ?_
    have := congrArg (Submodule.comap J.mkQ) heq
    simp only [hD, Submodule.comap_map_mkQ, sup_eq_right.mpr (hJC _)] at this
    exact this
  have hheight : ∀ i ≤ n, (i : ℕ∞) ≤ Order.height (D i) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      have hlt := Submodule.height_strictMono (hDstrict ⟨i, hi⟩)
      have := ih (Nat.le_of_succ_le hi)
      push_cast
      exact (Order.add_one_le_of_lt (this.trans_lt hlt))
  have h1 := hheight n le_rfl
  have h2 : Order.height (D n) ≤ Order.height (⊤ : Submodule R (R ⧸ J)) :=
    Order.height_mono le_top
  rw [← Module.length_eq_height, ← hℓ] at h2
  have := h1.trans h2
  rw [hn] at this
  norm_cast at this
  omega

end SemilocalBezoutFUD

variable {R : Type u} [Ring R]

/-- **T_100720** (matching `T_100720/LOG.yaml`, side codes `0:24 ∧ 2:67 ⟹ 2:85`):
*semilocal ∧ left Bezout ⟹ left finite uniform dimension.* -/
@[dart_ring_theorem]
theorem T_100720 : P_24 R ∧ P_67.left R → P_85.left R := fun ⟨h24, h67⟩ ↦
  SemilocalBezoutFUD.not_exists_iSupIndep h24 h67

/-- The mirror of **T_100720**: `0:24 ∧ 3:67 ⟹ 3:85`. -/
theorem T_100720_right : P_24 R ∧ P_67.right R → P_85.right R := fun ⟨h24, h67⟩ ↦
  SemilocalBezoutFUD.not_exists_iSupIndep (P_24.symmetric h24) h67

end DartLean
