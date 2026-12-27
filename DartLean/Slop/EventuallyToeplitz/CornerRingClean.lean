module

public import DartLean.Slop.EventuallyToeplitz.EndClean
public import DartLean.Slop.Rings.R_83.Def

@[expose] public section

namespace DartLean

namespace Ster2014

universe u

/-! # Stage 2: `RING_000083`'s corner ring `C = f₁ T f₁` is clean

Stage **S2**.  Šter 2014, **Propositions 3.1 and 3.2** (p. 20), merged into a single
application of Lemma 2.1 (`SterT54.isCleanElem_of_corner`, Han–Nicholson) inside `C`:

Let `x ∈ C`, so `x = incl g' + i` with `g' ∈ S' = End_{F'}(V)` and `i` of finite `F`-rank
(`R_83.mem_T`).  Pick `N ≥ 1` with `range i ⊆ span_{F'} {δ₀, …, δ_{N−1}}` and let `P_N ∈ S'` be the
coordinate projection onto `{δ₀, …, δ_{N−1}}`.  With `e = eS` (coordinate `0`) and `eₙ = eLast`:

* `P_N` commutes with `f₁ = eₙ + 1 − e`, and `G := eₙ + P_N − e = f₁ P_N` is an idempotent of `C`
  of finite `F`-rank; every `y ∈ G C G` is in `G S G ⊆ I ⊆ T`, so `cornerClean_moduleEnd`
  (over `F`) gives `CornerClean G y` in `S`, and all witnesses have finite rank and are fixed by
  `f₁`, so they live in `C`;
* `f₁ − G = 1 − P_N =: Q_N` is `F'`-linear, `Q_N i = 0`, so `Q_N x Q_N = incl (Q_N g' Q_N)`, which is
  clean in the corner `Q_N S' Q_N` by `cornerClean_moduleEnd` (over `F'`), and `incl` carries the
  witnesses into `C`.

No rank computation for `eₙ` is needed.  Estimate 300–450 lines (most of it transporting corner
witnesses between `S'`, `S`, `T` and the subtype `C`).
-/

namespace CornerRingClean

open R_83

/-- Peirce bookkeeping in an arbitrary ring: `l = eₙ`, `e = e₁ + ⋯ + eₙ`, `p = P_N`. -/
theorem peirce_aux {R : Type*} [Ring R] {l e p : R} (hl : l * l = l) (he : e * e = e)
    (hp : p * p = p) (hle : l * e = l) (hel : e * l = l) (hpe : p * e = e) (hep : e * p = e)
    (hpl : p * l = l) (hlp : l * p = l) :
    (l + 1 - e) * (l + p - e) = l + p - e ∧ (l + p - e) * (l + 1 - e) = l + p - e ∧
      (l + p - e) * (l + p - e) = l + p - e ∧ (l + 1 - e) - (l + p - e) = 1 - p ∧
      (l + 1 - e) * p = l + p - e ∧ (l + 1 - e) * (1 - p) = 1 - p ∧
      (1 - p) * (l + 1 - e) = 1 - p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, hl, he, hp, hle, hel,
      hpe, hep, hpl, hlp]) <;> abel

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']

/-- The coordinate projection `P_N` of `V = F'^{(ℕ)}` onto `δ₀, …, δ_{N−1}` (`F'`-linear). -/
noncomputable def projN (N : ℕ) : S' F' :=
  ∑ k ∈ Finset.range N, (Finsupp.lsingle k).comp (FunLike.evalLinearMap F' (V F') k)

theorem projN_apply (N : ℕ) (v : V F') (m : ℕ) :
    projN N v m = if m < N then v m else 0 := by
  simp only [projN, LinearMap.sum_apply, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
    Finsupp.lsingle_apply, sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem projN_idem (N : ℕ) : projN (F' := F') N * projN N = projN N := by
  refine LinearMap.ext fun v => Finsupp.ext fun m => ?_
  simp only [mul_apply_eq_comp, projN_apply]
  split_ifs <;> rfl

theorem one_sub_projN_idem (N : ℕ) : IsIdempotentElem (1 - projN (F' := F') N) :=
  LinearMap.ext fun v => Finsupp.ext fun m => by
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      sub_apply, projN_apply]
    split_ifs <;> simp

theorem incl_projN_mul_eS {N : ℕ} (hN : 1 ≤ N) :
    incl (F := F) (projN (F' := F') N) * eS F F' = eS F F' := by
  refine LinearMap.ext fun v => Finsupp.ext fun m => ?_
  rw [mul_apply_eq_comp, incl_apply, projN_apply, eS_apply, Finsupp.single_apply]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem eS_mul_incl_projN {N : ℕ} (hN : 1 ≤ N) :
    eS F F' * incl (F := F) (projN (F' := F') N) = eS F F' := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, eS_apply, eS_apply, incl_apply, projN_apply]
  simp only [show 0 < N by omega, ↓reduceIte]

theorem isFinRank_incl_projN (N : ℕ) [FiniteDimensional F F'] :
    IsFinRank (incl (F := F) (projN (F' := F') N)) := by
  set s : Set ℕ := ↑(Finset.range N)
  have hle : LinearMap.range (incl (F := F) (projN (F' := F') N)) ≤ Finsupp.supported F' F s := by
    rintro _ ⟨v, rfl⟩
    rw [Finsupp.mem_supported']
    intro m hm
    simp only [s, Finset.coe_range, Set.mem_Iio] at hm
    simp [incl_apply, projN_apply, hm]
  have : Module.Finite F (s →₀ F') := Module.Finite.finsupp
  have : FiniteDimensional F (Finsupp.supported F' F s) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp s).symm
  exact Submodule.finiteDimensional_of_le hle

/-- A finite-rank `i` has range inside `span_{F'}{δ₀, …, δ_{N−1}}` for some `N ≥ 1`. -/
theorem exists_projN_mul {i : S F F'} (hi : IsFinRank i) :
    ∃ N, 1 ≤ N ∧ incl (F := F) (projN (F' := F') N) * i = i := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional _).2 hi
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (s.biUnion fun w => w.support)
  refine ⟨n + 1, by omega, ?_⟩
  have hfix : ∀ w ∈ LinearMap.range i, incl (F := F) (projN (F' := F') (n + 1)) w = w := by
    intro w hw
    rw [← hs] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      refine Finsupp.ext fun m => ?_
      rw [incl_apply, projN_apply]
      split_ifs with hm
      · rfl
      · by_contra hne
        have hmem : m ∈ s.biUnion fun w => w.support :=
          Finset.mem_biUnion.2 ⟨w, hw, Finsupp.mem_support_iff.2 (Ne.symm hne)⟩
        have := Finset.mem_range.1 (hn hmem)
        omega
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  exact LinearMap.ext fun v => hfix _ (LinearMap.mem_range_self i v)

theorem incl_one_sub (p : S' F') : incl (F := F) (1 - p) = 1 - incl p :=
  LinearMap.ext fun _ => rfl

variable [FiniteDimensional F F']

/-- `f₁` in `S`. -/
noncomputable abbrev fS : S F F' := (f1 F F').val

theorem fS_eq : fS (F := F) (F' := F') = eLast F F' + 1 - eS F F' := rfl

/-- The underlying element of `S` of an element of `C`. -/
noncomputable def val (x : C F F') : S F F' := x.val.val

theorem val_injective : Function.Injective (val (F := F) (F' := F')) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem val_mul (x y : C F F') : val (x * y) = val x * val y := rfl

theorem val_add (x y : C F F') : val (x + y) = val x + val y := rfl

theorem val_sub (x y : C F F') : val (x - y) = val x - val y := rfl

theorem val_one : val (1 : C F F') = fS := rfl

/-- An element of `T` fixed by `f₁` on both sides, as an element of `C`. -/
noncomputable def mk (z : S F F') (hT : z ∈ T F F') (hl : fS * z = z) (hr : z * fS = z) :
    C F F' :=
  ⟨⟨z, hT⟩, (Subsemigroup.mem_corner_iff f1_idem).mpr ⟨Subtype.ext hl, Subtype.ext hr⟩⟩

theorem val_mk (z : S F F') (hT : z ∈ T F F') (hl : fS * z = z) (hr : z * fS = z) :
    val (mk z hT hl hr) = z := rfl

theorem fS_mul_val (x : C F F') : fS * val x = val x := by
  rw [← val_one, ← val_mul, one_mul]

theorem val_mul_fS (x : C F F') : val x * fS = val x := by
  rw [← val_one, ← val_mul, mul_one]

/-- Transport of a corner clean decomposition from `S` to `C`, when the witnesses lift. -/
theorem cornerClean_of_val {g y : C F F'}
    (hlift : ∀ z : S F F', val g * z = z → z * val g = z → ∃ c : C F F', val c = z)
    (h : SterT54.CornerClean (val g) (val y)) : SterT54.CornerClean g y := by
  obtain ⟨ε, u, t, hε, h1, h2, h3, h4, h5, h6, h7, h8, hy⟩ := h
  obtain ⟨cε, rfl⟩ := hlift ε h1 h2
  obtain ⟨cu, rfl⟩ := hlift u h3 h4
  obtain ⟨ct, rfl⟩ := hlift t h5 h6
  refine ⟨cε, cu, ct, val_injective ?_, val_injective ?_, val_injective ?_, val_injective ?_,
    val_injective ?_, val_injective ?_, val_injective ?_, val_injective ?_, val_injective ?_,
    val_injective ?_⟩ <;>
    simp only [val_mul, val_add] <;> assumption

section Main

variable (N : ℕ)

/-- `P_N` in `S`. -/
noncomputable abbrev PS : S F F' := incl (F := F) (projN (F' := F') N)

/-- `G = eₙ + P_N − e = f₁ P_N`, the finite-rank idempotent of `C` used in Lemma 2.1. -/
noncomputable def GS : S F F' := eLast F F' + PS N - eS F F'

variable {N}

local notation "f₁" => fS (F := F) (F' := F')
local notation "P_N" => PS (F := F) (F' := F') N
local notation "G_N" => GS (F := F) (F' := F') N

theorem peirce_GS (hN : 1 ≤ N) :
    f₁ * G_N = G_N ∧ G_N * f₁ = G_N ∧ G_N * G_N = G_N ∧ f₁ - G_N = 1 - P_N ∧
      f₁ * P_N = G_N ∧ f₁ * (1 - P_N) = 1 - P_N ∧ (1 - P_N) * f₁ = 1 - P_N :=
  peirce_aux (l := eLast F F') (e := eS F F') (p := P_N) eLast_idem eS_idem.eq
    (by rw [← incl_mul, projN_idem]) eLast_mul_eS eS_mul_eLast
    (incl_projN_mul_eS hN) (eS_mul_incl_projN hN)
    (by rw [← eS_mul_eLast, ← mul_assoc, incl_projN_mul_eS hN])
    (by rw [← eLast_mul_eS, mul_assoc, eS_mul_incl_projN hN])

theorem isFinRank_GS (hN : 1 ≤ N) : IsFinRank G_N := by
  rw [← (peirce_GS hN).2.2.2.2.1]
  exact (isFinRank_incl_projN N).mul_left _

/-- `G` as an element of `C`. -/
noncomputable def Gc (hN : 1 ≤ N) : C F F' :=
  mk G_N (mem_T_of_isFinRank (isFinRank_GS hN)) (peirce_GS hN).1 (peirce_GS hN).2.1

theorem val_Gc (hN : 1 ≤ N) : val (Gc (F := F) (F' := F') hN) = G_N := rfl

theorem Gc_idem (hN : 1 ≤ N) : IsIdempotentElem (Gc (F := F) (F' := F') hN) :=
  val_injective (peirce_GS hN).2.2.1

theorem val_one_sub_Gc (hN : 1 ≤ N) :
    val (1 - Gc (F := F) (F' := F') hN) = incl (1 - projN N) := by
  rw [val_sub, val_one, val_Gc, incl_one_sub]
  exact (peirce_GS hN).2.2.2.1

/-- Every element of the corner `G C G` is clean there (`End_F(V)` corners are clean, and all
witnesses have finite rank and are fixed by `f₁`). -/
theorem cornerClean_Gc (hN : 1 ≤ N) (y : C F F') (hy : Gc hN * y * Gc hN = y) :
    SterT54.CornerClean (Gc hN) y := by
  have hY : G_N * val y * G_N = val y := by
    rw [← val_Gc hN, ← val_mul, ← val_mul, hy]
  refine cornerClean_of_val (fun z hl hr => ?_)
    (cornerClean_moduleEnd (K := F) (peirce_GS hN).2.2.1 hY)
  have hl' : G_N * z = z := hl
  have hr' : z * G_N = z := hr
  have hfin : IsFinRank z := by
    have := (isFinRank_GS (F := F) (F' := F') hN).mul_right z
    rwa [hl'] at this
  refine ⟨mk z (mem_T_of_isFinRank hfin) ?_ ?_, rfl⟩
  · calc f₁ * z = f₁ * (G_N * z) := by rw [hl']
      _ = z := by rw [← mul_assoc, (peirce_GS hN).1, hl']
  · calc z * f₁ = z * G_N * f₁ := by rw [hr']
      _ = z := by rw [mul_assoc, (peirce_GS hN).2.1, hr']

/-- An element of the corner `Q' S' Q'` (`Q' = 1 − P_N`), as an element of `C`. -/
noncomputable def mkQ (hN : 1 ≤ N) (z : S' F') (hl : (1 - projN N) * z = z)
    (hr : z * (1 - projN N) = z) : C F F' :=
  mk (incl z) (incl_mem_T z)
    (calc f₁ * incl z = f₁ * incl ((1 - projN N) * z) := by rw [hl]
      _ = f₁ * (1 - P_N) * incl z := by rw [incl_mul, incl_one_sub, mul_assoc]
      _ = incl z := by rw [(peirce_GS hN).2.2.2.2.2.1, ← incl_one_sub, ← incl_mul, hl])
    (calc incl z * f₁ = incl (z * (1 - projN N)) * f₁ := by rw [hr]
      _ = incl z * ((1 - P_N) * f₁) := by rw [incl_mul, incl_one_sub, mul_assoc]
      _ = incl z := by rw [(peirce_GS hN).2.2.2.2.2.2, ← incl_one_sub, ← incl_mul, hr])

theorem val_mkQ (hN : 1 ≤ N) (z : S' F') (hl : (1 - projN N) * z = z)
    (hr : z * (1 - projN N) = z) : val (mkQ (F := F) hN z hl hr) = incl z := rfl

end Main

/-- **`C = f₁ T f₁` is clean** (Šter 2014, Props. 3.1–3.2, via Lemma 2.1). -/
theorem isClean_C_aux (x : C F F') : P53.IsCleanElem x := by
  obtain ⟨g, i, hi, hx⟩ := mem_T.1 x.val.property
  obtain ⟨N, hN, hPi⟩ := exists_projN_mul hi
  have hQ := (one_sub_projN_idem (F' := F') N).eq
  obtain ⟨ε, u, t, hε, h1, h2, h3, h4, h5, h6, h7, h8, hy⟩ :=
    cornerClean_moduleEnd (K := F') (V := V F') (one_sub_projN_idem N)
      (y := (1 - projN N) * g * (1 - projN N))
      (by rw [show (1 - projN N) * ((1 - projN N) * g * (1 - projN N)) * (1 - projN N) =
          ((1 - projN N) * (1 - projN N)) * g * ((1 - projN N) * (1 - projN N)) by
          simp only [mul_assoc], hQ])
  refine SterT54.isCleanElem_of_corner (Gc_idem hN) (cornerClean_Gc hN)
    (π := mkQ hN ε h1 h2) (v := mkQ hN u h3 h4) (w := mkQ hN t h5 h6)
    (val_injective ?_) (val_injective ?_) (val_injective ?_) (val_injective ?_)
    (val_injective ?_) (val_injective ?_) (val_injective ?_) (val_injective ?_)
    (val_injective ?_) (val_injective ?_)
  · rw [val_mul, val_mkQ, ← incl_mul, hε.eq]
  · rw [val_mul, val_one_sub_Gc, val_mkQ, ← incl_mul, h1]
  · rw [val_mul, val_one_sub_Gc, val_mkQ, ← incl_mul, h2]
  · rw [val_mul, val_one_sub_Gc, val_mkQ, ← incl_mul, h3]
  · rw [val_mul, val_one_sub_Gc, val_mkQ, ← incl_mul, h4]
  · rw [val_mul, val_one_sub_Gc, val_mkQ, ← incl_mul, h5]
  · rw [val_mul, val_one_sub_Gc, val_mkQ, ← incl_mul, h6]
  · rw [val_mul, val_mkQ, val_mkQ, ← incl_mul, h7, val_one_sub_Gc]
  · rw [val_mul, val_mkQ, val_mkQ, ← incl_mul, h8, val_one_sub_Gc]
  · rw [val_mul, val_mul, val_one_sub_Gc, val_add, val_mkQ, val_mkQ, ← incl_add, ← hy,
      incl_mul, incl_mul]
    change incl (1 - projN N) * x.val.val * incl (1 - projN N) = _
    rw [hx, mul_add, add_mul, incl_one_sub, sub_mul (1 : S F F') _ i, one_mul, hPi, sub_self,
      zero_mul, add_zero]

end CornerRingClean

/-- **`C = f₁ T f₁` is clean** (Šter 2014, Prop. 3.2). -/
theorem isClean_C (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] :
    IsClean (R_83.C F F') :=
  CornerRingClean.isClean_C_aux

end Ster2014

end DartLean
