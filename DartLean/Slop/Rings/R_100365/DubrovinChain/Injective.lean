module

public import DartLean.Slop.Rings.R_100365.DubrovinChain.Basic
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

/-! # The injective hull `W` of a Dubrovin-type chain ring

For `D : R_100365.Data F` and `A = S ⋉ (F/J)_τ` (`Data.A`), let `W = S × F/J` with
`a • (u, n) = (τ(a₀) u, a₀ n + u a₁)` (`a = (a₀, a₁)`). In Dubrovin's picture `W = V′/aJ` with
`V′ = a S a⁻¹` (the coordinate `u` is `τ` of the `V′`-coordinate), and `A` sits in `W` as
`a ↦ a • (1, 0)`.

* `Data.baer`: `W` satisfies Baer's criterion, so it is injective. The proof reduces to two
  statements about the valuation ring `S` (`exists_smul_eq_of_submodule`,
  `exists_smul_eq_of_ideal`) which are exactly where the spherical completeness of `F` is used:
  the local solutions form a family of pairwise intersecting balls.
* `Data.chainW`: the cyclic submodules of `W` are totally ordered, so every finitely generated
  submodule of `W` is cyclic; if it contains `(1, 0)` its generator has zero annihilator
  (`exists_eq_span_singleton_of_fg`).
-/

namespace DartLean

namespace R_100365

universe u

open TrivSqZeroExt

namespace Data

variable {F : Type u} [Field F] (D : Data F)

/-- The module `W = S × F/J`. -/
@[ext] structure W (D : Data F) where
  /-- The `S`-coordinate. -/
  u : D.S
  /-- The `F/J`-coordinate. -/
  n : D.M

namespace W

variable {D}

instance : Zero D.W := ⟨⟨0, 0⟩⟩
instance : Add D.W := ⟨fun w w' => ⟨w.u + w'.u, w.n + w'.n⟩⟩
instance : Neg D.W := ⟨fun a => ⟨-a.u, -a.n⟩⟩
instance : Sub D.W := ⟨fun a b => ⟨a.u - b.u, a.n - b.n⟩⟩
instance : SMul ℕ D.W := ⟨fun k a => ⟨k • a.u, k • a.n⟩⟩
instance : SMul ℤ D.W := ⟨fun k a => ⟨k • a.u, k • a.n⟩⟩

/-- The underlying pair. -/
def toProd (w : D.W) : D.S × D.M := (w.u, w.n)

theorem toProd_injective : Function.Injective (toProd : D.W → D.S × D.M) :=
  fun _ _ h => W.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : AddCommGroup D.W :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_u : (0 : D.W).u = 0 := rfl
@[simp] theorem zero_n : (0 : D.W).n = 0 := rfl
@[simp] theorem add_u (a b : D.W) : (a + b).u = a.u + b.u := rfl
@[simp] theorem add_n (a b : D.W) : (a + b).n = a.n + b.n := rfl
@[simp] theorem neg_u (a : D.W) : (-a).u = -a.u := rfl
@[simp] theorem neg_n (a : D.W) : (-a).n = -a.n := rfl
@[simp] theorem sub_u (a b : D.W) : (a - b).u = a.u - b.u := rfl
@[simp] theorem sub_n (a b : D.W) : (a - b).n = a.n - b.n := rfl

instance : SMul D.A D.W := ⟨fun a w => ⟨D.τS a.fst * w.u, a.fst • w.n + w.u • a.snd⟩⟩

@[simp] theorem smul_u (a : D.A) (w : D.W) : (a • w).u = D.τS a.fst * w.u := rfl
@[simp] theorem smul_n (a : D.A) (w : D.W) : (a • w).n = a.fst • w.n + w.u • a.snd := rfl

instance : Module D.A D.W where
  one_smul w := by ext <;> simp
  mul_smul a b w := by
    ext
    · simp [mul_assoc]
    · simp only [smul_n, fst_mul', snd_mul', smul_u, smul_add]
      rw [mul_smul, mul_smul, smul_comm w.u a.fst, smul_comm w.u]
      abel
  smul_zero a := by ext <;> simp
  smul_add a w w' := by
    ext
    · simp [mul_add]
    · simp only [smul_n, add_n, add_u, smul_add, add_smul]; abel
  add_smul a b w := by
    ext
    · simp [add_mul]
    · simp only [smul_n, add_n, fst_add, snd_add, add_smul, smul_add]; abel
  zero_smul w := by ext <;> simp

end W

/-- The element `(1, 0) ∈ W`, the image of `1 ∈ A`. -/
def w₀ : D.W := ⟨1, 0⟩

/-! ### Comparability in `W` -/

theorem exists_smul_eq_of_mul_eq {w w' : D.W} (hu' : (w'.u : F) ≠ 0) (p : D.S)
    (hp : D.τS p * w'.u = w.u) : ∃ a : D.A, a • w' = w := by
  obtain ⟨k, hk⟩ := D.mkM_surjective (w.n - p • w'.n)
  refine ⟨(p, D.mkM (k * (w'.u : F)⁻¹)), ?_⟩
  ext
  · exact congrArg Subtype.val hp
  · change p • w'.n + w'.u • D.mkM (k * (w'.u : F)⁻¹) = w.n
    rw [smul_mkM, mul_comm k, ← mul_assoc, mul_inv_cancel₀ hu', one_mul, hk]
    abel

/-- **The cyclic submodules of `W` form a chain.** -/
theorem chainW (w w' : D.W) : (∃ a : D.A, a • w' = w) ∨ ∃ a : D.A, a • w = w' := by
  by_cases hu' : (w'.u : F) = 0
  · by_cases hu : (w.u : F) = 0
    · have h1 : w.u = 0 := Subtype.ext hu
      have h2 : w'.u = 0 := Subtype.ext hu'
      rcases D.chainM w.n w'.n with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨inl t, by ext <;> simp [h1, h2, ht]⟩
      · exact Or.inr ⟨inl t, by ext <;> simp [h1, h2, ht]⟩
    · exact Or.inr (D.exists_smul_eq_of_mul_eq hu 0
        (by simp only [map_zero, zero_mul]; exact (Subtype.ext hu').symm))
  · by_cases hu : (w.u : F) = 0
    · exact Or.inl (D.exists_smul_eq_of_mul_eq hu' 0
        (by simp only [map_zero, zero_mul]; exact (Subtype.ext hu).symm))
    · have hq : D.τ.symm (w.u * (w'.u : F)⁻¹) ≠ 0 := by
        simpa using mul_ne_zero hu (inv_ne_zero hu')
      rcases D.val _ hq with h | h
      · refine Or.inl (D.exists_smul_eq_of_mul_eq hu' ⟨_, h⟩ (Subtype.ext ?_))
        simp [inv_mul_cancel_right₀ hu']
      · refine Or.inr (D.exists_smul_eq_of_mul_eq hu ⟨_, D.mem_S_of_mem_J h⟩ (Subtype.ext ?_))
        simp only [coe_τS, Subring.coe_mul, map_inv₀, RingEquiv.apply_symm_apply, mul_inv_rev,
          inv_inv]
        rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]

/-- A finitely generated submodule of `W` is cyclic. -/
theorem exists_eq_span_singleton_of_fg' {U : Submodule D.A D.W} (hU : U.FG) :
    ∃ w : D.W, U = Submodule.span D.A {w} := by
  classical
  obtain ⟨s, rfl⟩ := hU
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨w, hw⟩ := ih
    rw [Finset.coe_insert, Submodule.span_insert, hw]
    rcases D.chainW a w with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨w, sup_eq_right.mpr ?_⟩
      rw [Submodule.span_singleton_le_iff_mem, ← hb]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    · refine ⟨a, sup_eq_left.mpr ?_⟩
      rw [Submodule.span_singleton_le_iff_mem, ← hb]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)

/-- **A finitely generated submodule of `W` containing `(1, 0)` is free of rank one.** -/
theorem exists_eq_span_singleton_of_fg {U : Submodule D.A D.W} (hU : U.FG) (h₀ : D.w₀ ∈ U) :
    ∃ w : D.W, U = Submodule.span D.A {w} ∧ ∀ a : D.A, a • w = 0 → a = 0 := by
  obtain ⟨w, rfl⟩ := D.exists_eq_span_singleton_of_fg' hU
  refine ⟨w, rfl, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h₀
  have hbu : D.τS b.fst * w.u = 1 := congrArg W.u hb
  have hwu : (w.u : F) ≠ 0 := by
    intro h
    have := congrArg (fun s : D.S => (s : F)) hbu
    simp [h] at this
  have h1 : D.τS a.fst * w.u = 0 := congrArg W.u ha
  have hfst : a.fst = 0 := by
    have h1' : (D.τ a.fst) * (w.u : F) = 0 := by
      simpa using congrArg (fun s : D.S => (s : F)) h1
    have : D.τ a.fst = 0 := (mul_eq_zero.mp h1').resolve_right hwu
    exact Subtype.ext (by simpa using this)
  have h2 : a.fst • w.n + w.u • a.snd = 0 := congrArg W.n ha
  rw [hfst, zero_smul, zero_add] at h2
  have hsnd : a.snd = 0 := by
    have h3 := congrArg (fun m => D.τS b.fst • m) h2
    simp only [smul_zero, smul_smul, hbu, one_smul] at h3
    exact h3
  ext
  · rw [hfst]; rfl
  · rw [hsnd]; rfl

/-! ### Baer's criterion for `W` -/

theorem mkM_mul_rep (f : F) (hf : f ∈ D.S) (m : D.M) :
    D.mkM (D.rep m * f) = (⟨f, hf⟩ : D.S) • m := by
  conv_rhs => rw [← D.mkM_rep m]
  rw [smul_mkM, mul_comm]

/-- **Maps from submodules of `F/J` to `F/J` are multiplications by elements of `S`.** Uses the
spherical completeness of `F` inside `S` (`Data.sphS`). The hypotheses only ask `φ` to commute
with the `S`-action on `L`. -/
theorem exists_smul_eq_of_submodule (L : Set D.M) (hL : ∀ t : D.S, ∀ m ∈ L, t • m ∈ L)
    (φ : D.M → D.M) (hφ : ∀ t : D.S, ∀ m ∈ L, φ (t • m) = t • φ m) :
    ∃ c : D.S, ∀ m ∈ L, φ m = c • m := by
  -- local solutions
  have hloc : ∀ m ∈ L, ∃ f ∈ D.S, D.rep m * f - D.rep (φ m) ∈ D.J := by
    intro m hm
    by_cases hm0 : m = 0
    · refine ⟨0, D.S.zero_mem, ?_⟩
      have : φ m = 0 := by
        have := hφ 0 m hm
        rwa [zero_smul, ← hm0, zero_smul] at this
      rw [mul_zero, zero_sub, ← D.mkM_eq_zero, mkM_neg, mkM_rep, this, neg_zero]
    · set z := D.rep m with hz
      have hzJ : z ∉ D.J := D.rep_notMem_J hm0
      have hz0 := D.ne_zero_of_notMem_J hzJ
      set y := D.rep (φ m)
      refine ⟨y * z⁻¹, D.mem_S_of_forall_mul_mem_J fun j hj => ?_, ?_⟩
      · -- `j • (z⁻¹ • m) = 0`, so `j z⁻¹ y ∈ J`
        have hu : z⁻¹ ∈ D.S := D.inv_mem_S_of_notMem_J hzJ
        have h1 : (⟨j, D.mem_S_of_mem_J hj⟩ : D.S) • ((⟨z⁻¹, hu⟩ : D.S) • m) = 0 := by
          rw [← D.mkM_rep m, smul_mkM, smul_mkM, D.mkM_eq_zero]
          change j * (z⁻¹ * D.rep m) ∈ D.J
          rw [← hz, inv_mul_cancel₀ hz0, mul_one]; exact hj
        have h2 := hφ ⟨j, D.mem_S_of_mem_J hj⟩ ((⟨z⁻¹, hu⟩ : D.S) • m) (hL _ m hm)
        rw [h1, hφ _ m hm] at h2
        have h0 : φ 0 = 0 := by
          have := hφ 0 m hm
          rwa [zero_smul, zero_smul] at this
        rw [h0, ← D.mkM_rep (φ m), smul_mkM, smul_mkM, eq_comm, D.mkM_eq_zero] at h2
        simpa [mul_comm, mul_left_comm, mul_assoc] using h2
      · rw [mul_comm y, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, sub_self]
        exact D.zero_mem_J
  obtain ⟨f, hfS, hf⟩ := D.sphS (ι := {m : D.M // m ∈ L}) (fun m => D.rep m.val)
    (fun m => D.rep (φ m.val)) (by
      -- pairwise: compare the two elements
      have key : ∀ m ∈ L, ∀ m' ∈ L, ∀ t : D.S, m = t • m' →
          ∃ f ∈ D.S, D.rep m * f - D.rep (φ m) ∈ D.J ∧ D.rep m' * f - D.rep (φ m') ∈ D.J := by
        intro m hm m' hm' t ht
        obtain ⟨f, hfS, hf⟩ := hloc m' hm'
        refine ⟨f, hfS, ?_, hf⟩
        have hf' : (⟨f, hfS⟩ : D.S) • m' = φ m' := by
          rw [← D.mkM_mul_rep f hfS m']
          conv_rhs => rw [← D.mkM_rep (φ m')]
          exact D.mkM_eq_mkM.mpr hf
        have h1 : (⟨f, hfS⟩ : D.S) • m = φ m := by
          rw [ht, smul_smul, mul_comm, ← smul_smul, hf', hφ t m' hm']
        rw [← D.mkM_eq_zero, mkM_sub, D.mkM_mul_rep f hfS m, mkM_rep, h1, sub_self]
      intro i j
      rcases D.chainM i.val j.val with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact key i.val i.property j.val j.property t ht
      · obtain ⟨f, hfS, h1, h2⟩ := key j.val j.property i.val i.property t ht
        exact ⟨f, hfS, h2, h1⟩)
  refine ⟨⟨f, hfS⟩, fun m hm => ?_⟩
  have e : D.mkM (D.rep (φ m)) = D.mkM (D.rep m * f) := by
    refine D.mkM_eq_mkM.mpr ?_
    have h' := D.J.neg_mem (hf ⟨m, hm⟩)
    rwa [neg_sub] at h'
  rw [mkM_rep] at e
  rw [e, D.mkM_mul_rep f hfS m]

/-- **`F/J` is injective over `S`** (Baer's criterion, in the form needed here). Uses the
spherical completeness of `F` (`Data.sph`). -/
theorem exists_smul_eq_of_ideal (I : Set D.S) (ψ : D.S → D.M)
    (hψ : ∀ t : D.S, ∀ s ∈ I, ψ (t * s) = t • ψ s) :
    ∃ n : D.M, ∀ s ∈ I, ψ s = s • n := by
  have hloc : ∀ s ∈ I, ∀ s' ∈ I, ∀ t : D.S, s' = t * s →
      ∃ f, (s : F) * f - D.rep (ψ s) ∈ D.J ∧ (s' : F) * f - D.rep (ψ s') ∈ D.J := by
    intro s hs s' hs' t ht
    by_cases hs0 : (s : F) = 0
    · have hs00 : s = 0 := Subtype.ext hs0
      have hψ0 : ψ 0 = 0 := by
        have := hψ 0 s hs
        rwa [zero_mul, zero_smul] at this
      have hs'0 : s' = 0 := by rw [ht, hs00, mul_zero]
      refine ⟨0, ?_, ?_⟩
      · rw [hs00, hψ0]; simpa using D.J.neg_mem (D.mkM_eq_zero.mp (D.mkM_rep 0))
      · rw [hs'0, hψ0]; simpa using D.J.neg_mem (D.mkM_eq_zero.mp (D.mkM_rep 0))
    · refine ⟨D.rep (ψ s) / s, ?_, ?_⟩
      · rw [mul_div_cancel₀ _ hs0, sub_self]; exact D.zero_mem_J
      · rw [← D.mkM_eq_zero, mkM_sub, mkM_rep, ht, Subring.coe_mul, mul_assoc,
          mul_div_cancel₀ _ hs0, ← smul_mkM, mkM_rep, hψ t s hs, sub_self]
  obtain ⟨f, hf⟩ := D.sph (ι := {s : D.S // s ∈ I}) (fun s => (s.val : F))
    (fun s => D.rep (ψ s.val)) (by
      intro i j
      rcases D.chainS i.val j.val with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact hloc i.val i.property j.val j.property t ht
      · obtain ⟨f, h1, h2⟩ := hloc j.val j.property i.val i.property t ht
        exact ⟨f, h2, h1⟩)
  refine ⟨D.mkM f, fun s hs => ?_⟩
  have := hf ⟨s, hs⟩
  rw [smul_mkM, ← D.mkM_rep (ψ s), D.mkM_eq_mkM]
  have h' := D.J.neg_mem this
  rwa [neg_sub] at h'

/-- An element of `W` killed by every `inr m` has `u = 0`. -/
theorem u_eq_zero_of_forall_inr_smul {w : D.W} (h : ∀ m : D.M, (inr m : D.A) • w = 0) :
    w.u = 0 :=
  D.eq_zero_of_forall_smul_eq_zero w.u fun m => by
    have := congrArg W.n (h m)
    simpa using this

/-- **Baer's criterion for `W`.** -/
theorem baer : Module.Baer D.A D.W := by
  classical
  intro I g
  -- Step 1: `g` on `I ∩ inr M`.
  have hinr : ∀ m : D.M, ∀ (h : (inr m : D.A) ∈ I), (g ⟨_, h⟩).u = 0 := by
    intro m h
    refine D.u_eq_zero_of_forall_inr_smul fun m' => ?_
    have := g.map_smul (inr m') ⟨_, h⟩
    rw [← this]
    have h0 : (inr m' : D.A) • (⟨inr m, h⟩ : I) = 0 := Subtype.ext (by
      change (inr m' : D.A) * inr m = 0
      rw [inr_mul_inr])
    rw [h0, map_zero]
  let L : Set D.M := {m | (inr m : D.A) ∈ I}
  let φ : D.M → D.M := fun m => if h : (inr m : D.A) ∈ I then (g ⟨_, h⟩).n else 0
  have hL : ∀ t : D.S, ∀ m ∈ L, t • m ∈ L := by
    intro t m hm
    have : (inl t : D.A) * inr m = inr (t • m) := by rw [inl_mul_inr]
    change (inr (t • m) : D.A) ∈ I
    rw [← this]; exact I.smul_mem _ hm
  have hφ : ∀ t : D.S, ∀ m ∈ L, φ (t • m) = t • φ m := by
    intro t m hm
    have hm' : (inr (t • m) : D.A) ∈ I := hL t m hm
    simp only [φ, show (inr m : D.A) ∈ I from hm, hm', ↓reduceDIte]
    have h1 : (⟨inr (t • m), hm'⟩ : I) = (inl t : D.A) • ⟨inr m, hm⟩ :=
      Subtype.ext (by change _ = (inl t : D.A) * inr m; rw [inl_mul_inr])
    rw [h1, g.map_smul]
    simp
  obtain ⟨c, hc⟩ := D.exists_smul_eq_of_submodule L hL φ hφ
  let w' : D.W := ⟨c, 0⟩
  -- Step 2: `g' = g - (· • w')` vanishes on `I ∩ inr M` and has zero `u`-part.
  have hg0 : ∀ i (hi : i ∈ I), i.fst = 0 → g ⟨i, hi⟩ = i • w' := by
    intro i hi hi0
    have hi' : i = inr i.snd := TrivSqZeroExt.ext hi0 rfl
    have hmem : (inr i.snd : D.A) ∈ I := hi' ▸ hi
    have hφi : φ i.snd = (g ⟨inr i.snd, hmem⟩).n := by simp only [φ, hmem, ↓reduceDIte]
    have hgi : g ⟨i, hi⟩ = g ⟨inr i.snd, hmem⟩ := by congr 1; exact Subtype.ext hi'
    rw [hgi]
    ext
    · rw [hinr _ hmem]; simp [w', hi0]
    · rw [← hφi, hc _ hmem]; simp [w', hi0]
  have hgu : ∀ i (hi : i ∈ I), (g ⟨i, hi⟩ - i • w').u = 0 := by
    intro i hi
    refine D.u_eq_zero_of_forall_inr_smul fun m' => ?_
    have hmem : (inr m' : D.A) * i ∈ I := I.smul_mem _ hi
    have h1 : (inr m' : D.A) • (⟨i, hi⟩ : I) = ⟨_, hmem⟩ := rfl
    rw [smul_sub, ← g.map_smul, h1, smul_smul, hg0 _ hmem (by simp), sub_self]
  have hgfst : ∀ i (hi : i ∈ I) i' (hi' : i' ∈ I), i.fst = i'.fst →
      g ⟨i, hi⟩ - i • w' = g ⟨i', hi'⟩ - i' • w' := by
    intro i hi i' hi' h
    have hmem : i - i' ∈ I := I.sub_mem hi hi'
    have := hg0 (i - i') hmem (by simp [h])
    have h1 : (⟨i - i', hmem⟩ : I) = ⟨i, hi⟩ - ⟨i', hi'⟩ := rfl
    rw [h1, map_sub, sub_smul] at this
    rw [sub_eq_sub_iff_sub_eq_sub, this]
  -- Step 3: the `S`-part.
  let I₀ : Set D.S := {s | ∃ i ∈ I, i.fst = s}
  let ψ : D.S → D.M := fun s =>
    if h : ∃ i ∈ I, i.fst = s then (g ⟨h.choose, h.choose_spec.1⟩ - h.choose • w').n else 0
  have hψ_eq : ∀ i (hi : i ∈ I), ψ i.fst = (g ⟨i, hi⟩ - i • w').n := by
    intro i hi
    have h : ∃ j ∈ I, j.fst = i.fst := ⟨i, hi, rfl⟩
    simp only [ψ, h, ↓reduceDIte]
    rw [hgfst _ h.choose_spec.1 i hi h.choose_spec.2]
  have hψ : ∀ t : D.S, ∀ s ∈ I₀, ψ (t * s) = t • ψ s := by
    rintro t s ⟨i, hi, rfl⟩
    have hmem : (inl t : D.A) * i ∈ I := I.smul_mem _ hi
    have h1 : ((inl t : D.A) * i).fst = t * i.fst := by simp
    rw [← h1, hψ_eq _ hmem, hψ_eq _ hi]
    have h2 : (⟨_, hmem⟩ : I) = (inl t : D.A) • ⟨i, hi⟩ := rfl
    rw [h2, g.map_smul, mul_smul, ← smul_sub]
    simp
  obtain ⟨n, hn⟩ := D.exists_smul_eq_of_ideal I₀ ψ hψ
  refine ⟨LinearMap.toSpanSingleton D.A D.W (w' + ⟨0, n⟩), fun i hi => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_add, eq_comm, ← sub_eq_iff_eq_add']
  ext
  · rw [hgu i hi]; simp
  · rw [← hψ_eq i hi, hn _ ⟨i, hi, rfl⟩]; simp

theorem injective : Module.Injective D.A D.W := D.baer.injective

end Data

end R_100365

end DartLean
