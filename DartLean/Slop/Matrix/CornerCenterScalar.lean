module

public import DartLean.Slop.Matrix.Compressible
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Scalar corner centres from a decomposition of `Tg`

Let `T` be an algebra over a field `k` and `g ∈ T` an idempotent.  Suppose the left ideal `Tg`
is isomorphic to a finite direct sum `⊕ⱼ T hⱼ` of "basic" projectives, recorded elementwise by
`uⱼ ∈ gThⱼ`, `vⱼ ∈ hⱼTg` with `vᵢuⱼ = δᵢⱼ hⱼ` and `Σ uⱼvⱼ = g`.  If every basic corner
`hⱼThⱼ` has centre `k·hⱼ` and any two basic idempotents are linked by a nonzero element
(`hᵢ a hⱼ = a ≠ 0` or `hⱼ a hᵢ = a ≠ 0`), then `Z(gTg) = k·g`
(`exists_smul_of_mem_cornerCenter`).  This is the generalized-matrix-ring computation of the
centre of `End(⊕ T hⱼ)`.

`IsDecomp.refine` replaces each summand `T pⱼ` by a further decomposition `⊕ᵣ T h_{jr}`, and
`P_144_of_scalar` turns "every corner centre is `k·g`" into compressibility (`PROP_000144`).
-/

namespace DartLean

namespace CornerScalar

variable {k T : Type*} [Field k] [Ring T] [Algebra k T]

/-- Elementwise form of `Tg ≅ ⊕ⱼ T hⱼ`. -/
structure IsDecomp {J : Type*} [Fintype J] [DecidableEq J] (g : T) (u v h : J → T) : Prop where
  gu : ∀ j, g * u j = u j
  uh : ∀ j, u j * h j = u j
  hv : ∀ j, h j * v j = v j
  vg : ∀ j, v j * g = v j
  vu : ∀ i j, v i * u j = if i = j then h j else 0
  sum : ∑ j, u j * v j = g

section Center

variable {J : Type*} [Fintype J] [DecidableEq J] {g : T} {u v h : J → T}

theorem comm_of_corner {c : T} (hc : c ∈ cornerCenter g) {x : T} (hgx : g * x = x)
    (hxg : x * g = x) : c * x = x * c :=
  hc.2 x ⟨x, show g * x * g = x by rw [hgx, hxg]⟩

theorem g_mul_c (hg : IsIdempotentElem g) {c : T} (hc : c ∈ cornerCenter g) : g * c = c := by
  obtain ⟨⟨r, rfl⟩, -⟩ := hc
  rw [← mul_assoc, ← mul_assoc, hg.eq]

theorem c_mul_g (hg : IsIdempotentElem g) {c : T} (hc : c ∈ cornerCenter g) : c * g = c := by
  obtain ⟨⟨r, rfl⟩, -⟩ := hc
  rw [mul_assoc, hg.eq]

theorem IsDecomp.vu_self (hd : IsDecomp g u v h) (j : J) : v j * u j = h j := by
  have := hd.vu j j; simpa using this

theorem IsDecomp.vu_ne (hd : IsDecomp g u v h) {i j : J} (hij : i ≠ j) : v i * u j = 0 := by
  have := hd.vu i j; simpa [hij] using this

theorem IsDecomp.h_idem (hd : IsDecomp g u v h) (j : J) : h j * h j = h j := by
  calc h j * h j = v j * (u j * h j) := by rw [← hd.vu_self j]; simp only [mul_assoc]
    _ = h j := by rw [hd.uh, hd.vu_self]

theorem IsDecomp.vu_self' (hd : IsDecomp g u v h) (j : J) (r : T) :
    v j * (u j * r) = h j * r := by rw [← mul_assoc, hd.vu_self]

theorem IsDecomp.offdiag (hd : IsDecomp g u v h) {c : T} (hc : c ∈ cornerCenter g) {i j : J}
    (hij : i ≠ j) : v i * c * u j = 0 := by
  have e1 : u j = u j * v j * u j := by rw [mul_assoc, hd.vu_self, hd.uh]
  have hx := comm_of_corner hc (x := u j * v j) (by rw [← mul_assoc, hd.gu])
    (by rw [mul_assoc, hd.vg])
  calc v i * c * u j = v i * (c * (u j * v j)) * u j := by
        conv_lhs => rw [e1]
        simp only [mul_assoc]
    _ = v i * (u j * v j * c) * u j := by rw [hx]
    _ = 0 := by simp only [← mul_assoc, hd.vu_ne hij, zero_mul]

theorem IsDecomp.diag_mem (hd : IsDecomp g u v h) {c : T} (hc : c ∈ cornerCenter g) (j : J) :
    v j * c * u j ∈ cornerCenter (h j) := by
  have hv' : ∀ r, h j * (v j * r) = v j * r := fun r => by rw [← mul_assoc, hd.hv]
  refine ⟨⟨v j * c * u j, ?_⟩, ?_⟩
  · change h j * (v j * c * u j) * h j = v j * c * u j
    simp only [mul_assoc, hd.uh, hv']
  rintro _ ⟨t, rfl⟩
  set y := h j * t * h j
  have hhh := hd.h_idem j
  have hyh : y * h j = y := by simp only [y, mul_assoc, hhh]
  have hhy : ∀ r, h j * (y * r) = y * r := fun r => by simp only [y, ← mul_assoc, hhh]
  have hx := comm_of_corner hc (x := u j * y * v j) (by rw [← mul_assoc, ← mul_assoc, hd.gu])
    (by rw [mul_assoc, hd.vg])
  calc v j * c * u j * y = v j * (c * (u j * y * v j)) * u j := by
        simp only [mul_assoc, hd.vu_self, hyh]
    _ = v j * (u j * y * v j * c) * u j := by rw [hx]
    _ = y * (v j * c * u j) := by simp only [mul_assoc, hd.vu_self', hhy]

variable (k) in
theorem IsDecomp.exists_lam (hd : IsDecomp g u v h)
    (hcen : ∀ j, h j ≠ 0 → ∀ c ∈ cornerCenter (h j), ∃ r : k, c = r • h j) {c : T}
    (hc : c ∈ cornerCenter g) : ∃ lam : J → k, ∀ j, v j * c * u j = lam j • h j := by
  have : ∀ j, ∃ r : k, v j * c * u j = r • h j := by
    intro j
    by_cases hj : h j = 0
    · refine ⟨0, ?_⟩
      rw [zero_smul, ← hd.uh, hj, mul_zero, mul_zero]
    · exact hcen j hj _ (hd.diag_mem hc j)
  choose lam hlam using this
  exact ⟨lam, hlam⟩

theorem IsDecomp.c_mul_u (hd : IsDecomp g u v h) (hg : IsIdempotentElem g) {c : T}
    (hc : c ∈ cornerCenter g) {lam : J → k} (hlam : ∀ j, v j * c * u j = lam j • h j) (j : J) :
    c * u j = lam j • u j := by
  have : c * u j = ∑ i, u i * (v i * c * u j) := by
    conv_lhs => rw [← g_mul_c hg hc, ← hd.sum, Finset.sum_mul, Finset.sum_mul]
    simp only [mul_assoc]
  rw [this, Finset.sum_eq_single j (fun i _ hij => by rw [hd.offdiag hc hij, mul_zero])
    (by simp), hlam, mul_smul_comm, hd.uh]

theorem IsDecomp.v_mul_c (hd : IsDecomp g u v h) (hg : IsIdempotentElem g) {c : T}
    (hc : c ∈ cornerCenter g) {lam : J → k} (hlam : ∀ j, v j * c * u j = lam j • h j) (j : J) :
    v j * c = lam j • v j := by
  have : v j * c = ∑ i, (v j * c * u i) * v i := by
    conv_lhs => rw [← c_mul_g hg hc, ← hd.sum, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]
  rw [this, Finset.sum_eq_single j (fun i _ hij => by rw [hd.offdiag hc (Ne.symm hij), zero_mul])
    (by simp), hlam, smul_mul_assoc, hd.hv]

/-- **`Z(gTg) = k·g`** from a decomposition `Tg ≅ ⊕ T hⱼ` into basic projectives with scalar
corner centres, any two nonzero ones linked by a nonzero element (zero summands are allowed). -/
theorem exists_smul_of_mem_cornerCenter (hd : IsDecomp g u v h) (hg : IsIdempotentElem g)
    (hcen : ∀ j, h j ≠ 0 → ∀ c ∈ cornerCenter (h j), ∃ r : k, c = r • h j)
    (hconn : ∀ i j, h i ≠ 0 → h j ≠ 0 →
      ∃ a : T, a ≠ 0 ∧ (h i * a * h j = a ∨ h j * a * h i = a)) {c : T}
    (hc : c ∈ cornerCenter g) : ∃ r : k, c = r • g := by
  obtain ⟨lam, hlam⟩ := hd.exists_lam k hcen hc
  have hcu := hd.c_mul_u hg hc hlam
  have hvc := hd.v_mul_c hg hc hlam
  -- `λᵢ = λⱼ` via a link `a ∈ hᵢ T hⱼ`
  have key : ∀ i j (a : T), a ≠ 0 → h i * a * h j = a → lam i = lam j := by
    intro i j a ha hah
    set x := u i * a * v j
    have hx := comm_of_corner hc (x := x) (by simp only [x, ← mul_assoc, hd.gu])
      (by simp only [x, mul_assoc, hd.vg])
    have h1 : c * x = lam i • x := by simp only [x, ← mul_assoc, hcu, smul_mul_assoc]
    have h2 : x * c = lam j • x := by simp only [x, mul_assoc, hvc, mul_smul_comm]
    have h3 : v i * x * u j = a := by
      simp only [x, ← mul_assoc, hd.vu_self]
      rw [mul_assoc, hd.vu_self, hah]
    have h4 : (lam i - lam j) • x = 0 := by rw [sub_smul, ← h1, ← h2, hx, sub_self]
    have h5 : (lam i - lam j) • a = 0 := by
      rw [← h3, ← smul_mul_assoc, ← mul_smul_comm, h4, mul_zero, zero_mul]
    by_contra hne
    have := congrArg ((lam i - lam j)⁻¹ • ·) h5
    simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul, smul_zero] at this
    exact ha this
  have hall : ∀ i j, h i ≠ 0 → h j ≠ 0 → lam i = lam j := by
    intro i j hi hj
    obtain ⟨a, ha, hah | hah⟩ := hconn i j hi hj
    · exact key i j a ha hah
    · exact (key j i a ha hah).symm
  have hcsum : c = ∑ j, lam j • (u j * v j) := by
    rw [← c_mul_g hg hc, ← hd.sum, Finset.mul_sum]
    simp only [← mul_assoc, hcu, smul_mul_assoc]
  have hu0 : ∀ j, h j = 0 → u j = 0 := fun j hj => by rw [← hd.uh, hj, mul_zero]
  by_cases hJ : ∃ j₀, h j₀ ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hJ
    refine ⟨lam j₀, ?_⟩
    rw [hcsum, ← hd.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : h j = 0
    · rw [hu0 j hj, zero_mul, smul_zero, smul_zero]
    · rw [hall j j₀ hj hj₀]
  · push Not at hJ
    refine ⟨0, ?_⟩
    rw [hcsum, zero_smul]
    exact Finset.sum_eq_zero fun j _ => by rw [hu0 j (hJ j), zero_mul, smul_zero]

end Center

/-! ### Refining a decomposition -/

section Refine

variable {J : Type*} [Fintype J] [DecidableEq J] {R : J → Type*} [∀ j, Fintype (R j)]
  [∀ j, DecidableEq (R j)]

/-- `T pⱼ ≅ ⊕ᵣ T h_{jr}`, elementwise. -/
structure IsSplit (p : T) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ζ η h : ρ → T) : Prop where
  pz : ∀ r, p * ζ r = ζ r
  zh : ∀ r, ζ r * h r = ζ r
  hη : ∀ r, h r * η r = η r
  ηp : ∀ r, η r * p = η r
  ηz : ∀ r r', η r * ζ r' = if r = r' then h r' else 0
  sum : ∑ r, ζ r * η r = p

theorem IsDecomp.refine {g : T} {u v p : J → T} (hd : IsDecomp g u v p)
    {ζ η h : ∀ j, R j → T} (hs : ∀ j, IsSplit (p j) (ζ j) (η j) (h j)) :
    IsDecomp g (fun q : Σ j, R j => u q.1 * ζ q.1 q.2) (fun q => η q.1 q.2 * v q.1)
      (fun q => h q.1 q.2) where
  gu q := by rw [← mul_assoc, hd.gu]
  uh q := by rw [mul_assoc, (hs q.1).zh]
  hv q := by rw [← mul_assoc, (hs q.1).hη]
  vg q := by rw [mul_assoc, hd.vg]
  vu := by
    rintro ⟨i, r⟩ ⟨j, r'⟩
    dsimp only
    rw [mul_assoc, ← mul_assoc (v i), hd.vu]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [← mul_assoc, (hs i).ηp, (hs i).ηz]
      by_cases hr : r = r'
      · subst hr; simp
      · simp [hr]
    · simp [hij]
  sum := by
    rw [← hd.sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc (ζ j _), ← Finset.sum_mul, (hs j).sum]
    rw [← mul_assoc (u j), hd.uh]

/-- `T·xfy ≅ T f` (for `yx = 1`), padded with a zero summand. -/
theorem isSplit_one {x y f : T} (hyx : y * x = 1) (hf : f * f = f) :
    IsSplit (x * f * y) (ρ := Fin 2) ![x * f, 0] ![f * y, 0] ![f, 0] := by
  have hyx' : ∀ r, y * (x * r) = r := fun r => by rw [← mul_assoc, hyx, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; fin_cases r
    · change x * f * y * (x * f) = x * f
      simp only [mul_assoc]; rw [hyx', hf]
    · exact mul_zero _
  · intro r; fin_cases r
    · change x * f * f = x * f
      rw [mul_assoc, hf]
    · exact mul_zero _
  · intro r; fin_cases r
    · change f * (f * y) = f * y
      rw [← mul_assoc, hf]
    · exact mul_zero _
  · intro r; fin_cases r
    · change f * y * (x * f * y) = f * y
      simp only [mul_assoc]; rw [hyx', ← mul_assoc, hf]
    · exact zero_mul _
  · intro r r'; fin_cases r <;> fin_cases r'
    · change f * y * (x * f) = f
      simp only [mul_assoc]; rw [hyx', hf]
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · rw [Fin.sum_univ_two]
    change x * f * (f * y) + 0 * 0 = x * f * y
    rw [mul_zero, add_zero]; simp only [mul_assoc]; rw [← mul_assoc f f, hf]

/-- `T·xy ≅ T f ⊕ T(1-f)` (for `yx = 1`). -/
theorem isSplit_two {x y f : T} (hyx : y * x = 1) (hf : f * f = f) :
    IsSplit (x * y) (ρ := Fin 2) ![x * f, x * (1 - f)] ![f * y, (1 - f) * y] ![f, 1 - f] := by
  have hyx' : ∀ r, y * (x * r) = r := fun r => by rw [← mul_assoc, hyx, one_mul]
  have h1 : (1 - f) * (1 - f) = 1 - f := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hf, sub_self, sub_zero]
  have h2 : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf, sub_self]
  have h3 : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hf, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; fin_cases r
    · change x * y * (x * f) = x * f
      simp only [mul_assoc]; rw [hyx']
    · change x * y * (x * (1 - f)) = x * (1 - f)
      simp only [mul_assoc]; rw [hyx']
  · intro r; fin_cases r
    · change x * f * f = x * f
      rw [mul_assoc, hf]
    · change x * (1 - f) * (1 - f) = x * (1 - f)
      rw [mul_assoc, h1]
  · intro r; fin_cases r
    · change f * (f * y) = f * y
      rw [← mul_assoc, hf]
    · change (1 - f) * ((1 - f) * y) = (1 - f) * y
      rw [← mul_assoc, h1]
  · intro r; fin_cases r
    · change f * y * (x * y) = f * y
      simp only [mul_assoc]; rw [hyx']
    · change (1 - f) * y * (x * y) = (1 - f) * y
      simp only [mul_assoc]; rw [hyx']
  · intro r r'; fin_cases r <;> fin_cases r'
    · change f * y * (x * f) = f
      simp only [mul_assoc]; rw [hyx', hf]
    · change f * y * (x * (1 - f)) = 0
      simp only [mul_assoc]; rw [hyx', h2]
    · change (1 - f) * y * (x * f) = 0
      simp only [mul_assoc]; rw [hyx', h3]
    · change (1 - f) * y * (x * (1 - f)) = 1 - f
      simp only [mul_assoc]; rw [hyx', h1]
  · rw [Fin.sum_univ_two]
    change x * f * (f * y) + x * (1 - f) * ((1 - f) * y) = x * y
    simp only [mul_assoc]
    rw [← mul_assoc f f, hf, ← mul_assoc (1 - f) (1 - f), h1, ← mul_add, ← add_mul,
      add_sub_cancel, one_mul]

end Refine

/-! ### Compressibility -/

/-- If every corner centre `Z(gTg)` is `k·g`, then `T` is compressible. -/
theorem P_144_of_scalar
    (H : ∀ g : T, IsIdempotentElem g → ∀ c ∈ cornerCenter g, ∃ r : k, c = r • g) :
    P_144 T := by
  intro g hg
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hg)
  intro c hc
  obtain ⟨r, rfl⟩ := H g hg c hc
  refine ⟨algebraMap k T r, Set.algebraMap_mem_center r, ?_⟩
  change g * algebraMap k T r * g = r • g
  rw [← Algebra.commutes, mul_assoc, hg.eq, Algebra.smul_def]

end CornerScalar

end DartLean
