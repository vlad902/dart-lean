module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.FPF.FPFKaschHelpers
public import DartLean.Slop.Injectivity.PInjectiveC2
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # `T_101297` — left FI-injective ∧ right FPF ∧ Abelian ∧ lift/rad ⟹ left continuous

**Citation.**  No published source is known.

**Proof.**  Write `J = J(R)`.  Left FI-injective rings are left P-injective (`T_160`), so an
element with essential left annihilator lies in `J`, and they are left C2
(`isC2Ring_of_P_95_left`).  It remains to show left CS, and by `isCSRing_of_split` it suffices to
split `1 = a + b` with `U a = 0` and `V b = 0` for any disjoint left ideals `U`, `V`.  All
idempotents are central.
1. **Supports** (`exists_isSupport`).  For `x : R` take `N` maximal disjoint from `R x`; FI
   extends the projection `R x ⊕ N → R x` to right multiplication by `p`.  Then `R x ⊕ N` kills
   `p² - p`, so `p² - p ∈ J`; lift `p` to an idempotent `e`.  One checks `x e = x`, `N e = 0`, and
   that every nonzero `y` with `y e = y` has a nonzero left multiple in `R x`.  Hence a central
   idempotent `g` with `x g = 0` has `e g = 0`, and the supports of elements of disjoint left
   ideals are orthogonal.
2. **Splitting** (`exists_split`).  Let `B = {y : e_u y = 0 ∀ u ∈ U}` and `A` the set of `z`
   killed by every idempotent orthogonal to all `e_u` (`u ∈ U`).  Both are two-sided, and
   `A ∩ B = 0`: for `z ∈ A ∩ B` its support `e_z` is orthogonal to every `e_u`, so
   `z = e_z z = 0`.  The right module `R/A ⊕ R/B` is finitely generated and faithful, so right
   FPF writes `1 = a + b` with `a A = 0`, `b B = 0`.  As `e_u ∈ A` and `e_v ∈ B` for `v ∈ V`,
   centrality gives `u a = u e_u a = u a e_u = 0` and likewise `v b = 0`.
-/

variable {R : Type u} [Ring R]

namespace AbelianFIFPF

/-- `y = y j` with `j ∈ J(R)` forces `y = 0`. -/
theorem eq_zero_of_eq_mul_mem_jacobson {y j : R} (hj : j ∈ Ring.jacobson R) (h : y = y * j) :
    y = 0 := by
  obtain ⟨w, hw⟩ := (FPFKasch.isUnit_of_one_sub_mem (a := 1 - j) (by rw [sub_sub_cancel]; exact hj)).exists_right_inv
  calc y = y * ((1 - j) * w) := by rw [hw, mul_one]
    _ = (y - y * j) * w := by noncomm_ring
    _ = 0 := by rw [← h, sub_self, zero_mul]

/-- `e` is a **support** of `x`: an idempotent with `x e = x` such that every nonzero `y` with
`y e = y` has a nonzero left multiple in `R x`. -/
def IsSupport (x e : R) : Prop :=
  IsIdempotentElem e ∧ x * e = x ∧
    ∀ y : R, y * e = y → y ≠ 0 → ∃ r a : R, r * y ≠ 0 ∧ r * y = a * x

/-- **Step 1**: in an Abelian, lift/rad, left FI-injective ring every element has a support. -/
theorem exists_isSupport (hFI : P_108.left R) (hab : P_40 R) (hlift : P_26 R) (x : R) :
    ∃ e : R, IsSupport x e := by
  have hab' : ∀ e : R, IsIdempotentElem e → ∀ y : R, e * y = y * e := hab
  have hpi : P_95.left R := T_160 hFI
  obtain ⟨N, hN⟩ := exists_maximal_disjoint (Ideal.span ({x} : Set R))
  obtain ⟨p, hpN, hpx⟩ := FIInjective.exists_mul_of_disjoint hFI hN.1.symm
    (Submodule.fg_span_singleton x)
  have hxp : x * p = x := hpx x (Ideal.subset_span rfl)
  have hess : IsEssential (Ideal.span ({x} : Set R) ⊔ N) := isEssential_sup_of_maximal_disjoint hN
  -- `p² - p ∈ J`
  have hpJ : p * p - p ∈ Ring.jacobson R := by
    refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi (hess.mono fun z hz => ?_)
    rw [mem_leftAnnihilator_singleton]
    obtain ⟨y, hy, n, hn, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : a * x * p = a * x := by rw [mul_assoc, hxp]
    have h2 : n * p = 0 := hpN n hn
    calc (a * x + n) * (p * p - p) = (a * x * p) * p - a * x * p + (n * p) * p - n * p := by
          noncomm_ring
      _ = 0 := by rw [h1, h1, h2]; noncomm_ring
  have hidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) p) := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hpJ
  obtain ⟨e, he, hep⟩ := hlift _ hidem
  have hepJ : e - p ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq]; exact hep
  -- `N e = 0`
  have hNe : ∀ n ∈ N, n * e = 0 := by
    intro n hn
    refine eq_zero_of_eq_mul_mem_jacobson hepJ ?_
    calc n * e = n * e * e - n * p * e := by rw [hpN n hn, zero_mul, sub_zero, mul_assoc, he.eq]
      _ = n * e * (e - p) := by rw [mul_sub, mul_assoc n p, ← hab' e he p]; noncomm_ring
  -- `x e = x`
  have hxe : x * e = x := by
    have he' : IsIdempotentElem (1 - e) := he.one_sub
    have hJ : (1 - e) * p ∈ Ring.jacobson R := by
      have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      have : (1 - e) * p = (1 - e) * (p - e) := by rw [mul_sub, h0, sub_zero]
      rw [this]
      exact Ideal.mul_mem_left _ _ (by rw [← neg_sub]; exact neg_mem hepJ)
    have h0 : x * (1 - e) = 0 := by
      refine eq_zero_of_eq_mul_mem_jacobson hJ ?_
      calc x * (1 - e) = x * p * (1 - e) := by rw [hxp]
        _ = x * (1 - e) * ((1 - e) * p) := by
          rw [← mul_assoc, mul_assoc x (1 - e), he'.eq, mul_assoc x, ← hab' _ he' p, mul_assoc]
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨e, he, hxe, fun y hye hy0 => ?_⟩
  have hspan : Ideal.span ({y} : Set R) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hy0
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hspan)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  obtain ⟨w, hw, n, hn, hwn⟩ := Submodule.mem_sup.mp hz1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  refine ⟨r, a, hz0, ?_⟩
  calc r * y = r * y * e := by rw [mul_assoc, hye]
    _ = (a * x + n) * e := by rw [hwn]
    _ = a * x := by rw [add_mul, hNe n hn, add_zero, mul_assoc, hxe]

section Support

variable {x e : R}

/-- A support is least: an idempotent `g` (central, as `R` is Abelian) with `x g = 0` is
orthogonal to it. -/
theorem IsSupport.mul_eq_zero (hab : P_40 R) (hs : IsSupport x e) {g : R}
    (hg : IsIdempotentElem g) (hxg : x * g = 0) : e * g = 0 := by
  have hab' : ∀ e : R, IsIdempotentElem e → ∀ y : R, e * y = y * e := hab
  by_contra h0
  have hyy : e * g * e = e * g := by rw [mul_assoc, ← hab' e hs.1 g, ← mul_assoc, hs.1.eq]
  obtain ⟨r, a, hr0, hra⟩ := hs.2.2 _ hyy h0
  apply hr0
  calc r * (e * g) = r * (e * g) * g := by rw [mul_assoc, mul_assoc, hg.eq]
    _ = 0 := by rw [hra, mul_assoc, hxg, mul_zero]

/-- Supports of elements of disjoint left ideals are orthogonal. -/
theorem IsSupport.mul_eq_zero_of_disjoint (hab : P_40 R) {U V : Ideal R} (hUV : Disjoint U V)
    {u v e f : R} (hu : u ∈ U) (hv : v ∈ V) (hse : IsSupport u e) (hsf : IsSupport v f) :
    e * f = 0 := by
  have hab' : ∀ e : R, IsIdempotentElem e → ∀ y : R, e * y = y * e := hab
  by_contra h0
  have h1 : e * f * e = e * f := by rw [mul_assoc, ← hab' e hse.1 f, ← mul_assoc, hse.1.eq]
  obtain ⟨r, a, hr0, hra⟩ := hse.2.2 _ h1 h0
  have h2 : r * (e * f) * f = r * (e * f) := by rw [mul_assoc, mul_assoc, hsf.1.eq]
  obtain ⟨r', a', hr'0, hra'⟩ := hsf.2.2 _ h2 hr0
  apply hr'0
  have hmemU : r' * (r * (e * f)) ∈ U := by rw [hra]; exact U.mul_mem_left _ (U.mul_mem_left _ hu)
  have hmemV : r' * (r * (e * f)) ∈ V := by rw [hra']; exact V.mul_mem_left _ hv
  exact (Submodule.disjoint_def.mp hUV) _ hmemU hmemV

end Support

/-- **Left FPF splitting**: for two ideals `L₁`, `L₂` (closed under right multiplication too)
meeting in `0`, the f.g. faithful module `R ⧸ L₁ × R ⧸ L₂` is a generator, which writes
`1 = a + b` with `L₁ a = 0` and `L₂ b = 0`. -/
theorem exists_split_of_P_79_left {S : Type u} [Ring S] (hfpf : P_79.{u}.left S)
    (L₁ L₂ : Ideal S) (h₁ : ∀ c ∈ L₁, ∀ r : S, c * r ∈ L₁) (h₂ : ∀ c ∈ L₂, ∀ r : S, c * r ∈ L₂)
    (hdisj : ∀ c, c ∈ L₁ → c ∈ L₂ → c = 0) :
    ∃ a b : S, (1 : S) = a + b ∧ (∀ c ∈ L₁, c * a = 0) ∧ ∀ c ∈ L₂, c * b = 0 := by
  let rA : (L : Ideal S) → (∀ c ∈ L, ∀ r : S, c * r ∈ L) → Ideal S := fun L hL =>
    { carrier := {a | ∀ c ∈ L, c * a = 0}
      add_mem' := fun ha hb c hc => by rw [mul_add, ha c hc, hb c hc, add_zero]
      zero_mem' := fun c _ => mul_zero c
      smul_mem' := fun r a ha c hc => by
        rw [smul_eq_mul, ← mul_assoc]; exact ha _ (hL c hc r) }
  have : FaithfulSMul S ((S ⧸ L₁) × (S ⧸ L₂)) := ⟨fun {r₁ r₂} h => by
    have h1 := h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Prod.mk.injEq, Submodule.Quotient.eq] at h1
    exact sub_eq_zero.mp (hdisj _ h1.1 h1.2)⟩
  have h1 := FPFKasch.one_mem_of_trace hfpf (rA L₁ h₁ ⊔ rA L₂ h₂)
    (FPFKasch.apply_mem_of_prod (fun a ha => Ideal.mem_sup_left ha)
      (fun a ha => Ideal.mem_sup_right ha))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  exact ⟨a, b, hab.symm, ha, hb⟩

/-- **Step 2**: in an Abelian, lift/rad, left FI-injective, right FPF ring, disjoint left ideals
`U`, `V` split: `1 = a + b` with `U a = 0`, `V b = 0`. -/
theorem exists_split (hFI : P_108.left R) (hfpf : P_79.{u}.right R) (hab : P_40 R)
    (hlift : P_26 R) {U V : Ideal R} (hUV : Disjoint U V) :
    ∃ a b : R, (∀ x ∈ U, x * a = 0) ∧ (∀ x ∈ V, x * b = 0) ∧ (1 : R) = a + b := by
  have hab' : ∀ e : R, IsIdempotentElem e → ∀ y : R, e * y = y * e := hab
  choose σ hσ using exists_isSupport hFI hab hlift
  -- `A` and `B`, as sets of `R`.
  let Aset : Set R := {z | ∀ g : R, IsIdempotentElem g → (∀ u ∈ U, g * σ u = 0) → g * z = 0}
  let Bset : Set R := {y | ∀ u ∈ U, σ u * y = 0}
  -- the corresponding left ideals of `Rᵐᵒᵖ`
  let A : Ideal Rᵐᵒᵖ :=
    { carrier := {z | z.unop ∈ Aset}
      add_mem' := fun {z w} hz hw g hg hgU => by
        simp only [MulOpposite.unop_add, mul_add, hz g hg hgU, hw g hg hgU, add_zero]
      zero_mem' := fun g _ _ => by simp
      smul_mem' := fun r z hz g hg hgU => by
        simp only [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hz g hg hgU, zero_mul] }
  let B : Ideal Rᵐᵒᵖ :=
    { carrier := {y | y.unop ∈ Bset}
      add_mem' := fun {z w} hz hw u hu => by
        simp only [MulOpposite.unop_add, mul_add, hz u hu, hw u hu, add_zero]
      zero_mem' := fun u _ => by simp
      smul_mem' := fun r z hz u hu => by
        simp only [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hz u hu, zero_mul] }
  have hA : ∀ c ∈ A, ∀ r : Rᵐᵒᵖ, c * r ∈ A := fun c hc r g hg hgU => by
    change g * (r.unop * c.unop) = 0
    rw [← mul_assoc, hab' g hg, mul_assoc, hc g hg hgU, mul_zero]
  have hB : ∀ c ∈ B, ∀ r : Rᵐᵒᵖ, c * r ∈ B := fun c hc r u hu => by
    change σ u * (r.unop * c.unop) = 0
    rw [← mul_assoc, hab' _ (hσ u).1, mul_assoc, hc u hu, mul_zero]
  have hdisj : ∀ c, c ∈ A → c ∈ B → c = 0 := by
    intro c hcA hcB
    set z := c.unop with hz
    have hzA : z ∈ Aset := hcA
    have hzB : z ∈ Bset := hcB
    have horth : ∀ u ∈ U, σ z * σ u = 0 := fun u hu =>
      (hσ z).mul_eq_zero hab (hσ u).1 (by rw [← hab' _ (hσ u).1]; exact hzB u hu)
    have h0 : σ z * z = 0 := hzA _ (hσ z).1 horth
    have : z = 0 := by rw [← (hσ z).2.1, ← hab' _ (hσ z).1, h0]
    exact MulOpposite.unop_injective (by simpa [hz] using this)
  obtain ⟨a, b, h1, ha, hb⟩ := exists_split_of_P_79_left hfpf A B hA hB hdisj
  refine ⟨a.unop, b.unop, fun x hx => ?_, fun x hx => ?_, by
    rw [← MulOpposite.unop_add, ← h1, MulOpposite.unop_one]⟩
  · -- `σ x ∈ A`, so `a σ x = 0`
    have hσA : MulOpposite.op (σ x) ∈ A := fun g _ hgU => hgU x hx
    have h0 : a.unop * σ x = 0 := by
      have := ha _ hσA
      simpa using congrArg MulOpposite.unop this
    calc x * a.unop = x * σ x * a.unop := by rw [(hσ x).2.1]
      _ = 0 := by rw [mul_assoc, hab' _ (hσ x).1, h0, mul_zero]
  · -- `σ x ∈ B`, so `b σ x = 0`
    have hσB : MulOpposite.op (σ x) ∈ B := fun u hu =>
      (hσ u).mul_eq_zero_of_disjoint hab hUV hu hx (hσ x)
    have h0 : b.unop * σ x = 0 := by
      have := hb _ hσB
      simpa using congrArg MulOpposite.unop this
    calc x * b.unop = x * σ x * b.unop := by rw [(hσ x).2.1]
      _ = 0 := by rw [mul_assoc, hab' _ (hσ x).1, h0, mul_zero]

/-- Left CS. -/
theorem isCSRing (hFI : P_108.left R) (hfpf : P_79.{u}.right R) (hab : P_40 R)
    (hlift : P_26 R) : IsCSRing R :=
  isCSRing_of_split fun _ _ hD _ => exists_split hFI hfpf hab hlift hD.1

end AbelianFIFPF

/-- **T_101297** (side codes `2:108 ∧ 3:79 ∧ 0:40 ∧ 0:26 ⟹ 2:92`): *left FI-injective ∧ right
FPF ∧ Abelian ∧ lift/rad ⟹ left continuous.* -/
@[dart_ring_theorem]
theorem T_101297 : P_108.left R ∧ P_79.{u}.right R ∧ P_40 R ∧ P_26 R → P_92.left R :=
  fun ⟨hFI, hfpf, hab, hlift⟩ =>
    ⟨AbelianFIFPF.isCSRing hFI hfpf hab hlift, isC2Ring_of_P_95_left (T_160 hFI)⟩

/-- **T_101297, mirror** (side codes `3:108 ∧ 2:79 ∧ 0:40 ∧ 0:26 ⟹ 3:92`). -/
theorem T_101297_right : P_108.right R ∧ P_79.{u}.left R ∧ P_40 R ∧ P_26 R → P_92.right R :=
  fun ⟨hFI, hfpf, hab, hlift⟩ =>
    T_101297 (R := Rᵐᵒᵖ) ⟨hFI, P_79.well_defined (RingEquiv.opOp R) hfpf,
      P_40.symmetric hab, P_26.symmetric hlift⟩

end DartLean
