module

public import DartLean.Slop.Rings.R_120.Def
public import DartLean.Slop.FreeAlgebra.TransfiniteWeakAlgorithm

@[expose] public section

namespace DartLean

/-- The augmentation `ℚ[M] → ℚ` of Cohn's monoid ring, `∑ cᵢ mᵢ ↦ ∑ cᵢ`. -/
noncomputable def aug_120 : MonoidAlgebra ℚ M_120 →+* ℚ :=
  (MonoidAlgebra.lift ℚ ℚ M_120 (1 : M_120 →* ℚ)).toRingHom

namespace R_120.P93

open MonoidAlgebra

/-- `xₐ ∈ ℚ[M]` as an element of the ring. -/
noncomputable def X (a : ℤ) : R_120 :=
  (MonoidAlgebra.single (M_120.x a) (1 : ℚ) : MonoidAlgebra ℚ M_120)

/-- `yᵏ ∈ ℚ[M]`. -/
noncomputable def Yk (k : ℕ) : R_120 :=
  (MonoidAlgebra.single (⟨[], k⟩ : M_120) (1 : ℚ) : MonoidAlgebra ℚ M_120)

theorem Yk_mul_X (k : ℕ) (a : ℤ) : Yk k * X a = X (a - k) := by
  change (MonoidAlgebra.single (⟨[], k⟩ : M_120) (1:ℚ) *
      MonoidAlgebra.single (M_120.x a) (1:ℚ) : MonoidAlgebra ℚ M_120) = _
  rw [MonoidAlgebra.single_mul_single, mul_one]
  rfl

theorem aug_X (a : ℤ) : aug_120 (X a) = 1 := by
  simp [X, aug_120]

theorem aug_Yk (k : ℕ) : aug_120 (Yk k) = 1 := by
  simp [Yk, aug_120]

theorem X_ne_zero (a : ℤ) : X a ≠ 0 := by
  intro h
  have := congrArg aug_120 h
  rw [aug_X] at this
  simp at this

/-- **The left ideal `L = ⋃ₙ R xₙ`**, Cohn's witness that `R_120` has no left ACC₁. -/
noncomputable def L : Ideal R_120 := Ideal.span (Set.range X)

theorem X_mem (a : ℤ) : X a ∈ L := Ideal.subset_span ⟨a, rfl⟩

/-- `X a` viewed inside `L`. -/
noncomputable def Xm (a : ℤ) : ↥L := ⟨X a, X_mem a⟩

theorem Yk_smul_Xm (k : ℕ) (a : ℤ) : Yk k • Xm a = Xm (a - k) :=
  Subtype.ext (Yk_mul_X k a)

/-! ### No element of `M` carries `xₙ` to `x_{n+1}` -/

theorem M_120_no_mul_x_int (n : ℤ) (d : M_120) : d * M_120.x n ≠ M_120.x (n + 1) := by
  obtain ⟨l, k⟩ := d
  intro h
  rw [show (M_120.x n) = ⟨n :: [], 0⟩ from rfl, M_120.mul_cons] at h
  rw [show (M_120.x (n + 1)) = ⟨(n + 1) :: [], 0⟩ from rfl] at h
  have hl : l ++ (n - (k : ℤ)) :: [] = (n + 1) :: [] := congrArg M_120.xs h
  cases l with
  | nil => simp at hl; omega
  | cons j t => simp at hl

/-- `x_{n+1} ∉ R xₙ`: the whole point of Cohn's chain. -/
theorem X_notMem_span (n : ℤ) : X (n + 1) ∉ Ideal.span ({X n} : Set R_120) := by
  intro hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  set r' : MonoidAlgebra ℚ M_120 := r with hr'
  have hcoeff :
      ((r' * MonoidAlgebra.single (M_120.x n) (1 : ℚ) : MonoidAlgebra ℚ M_120)).coeff
        (M_120.x (n + 1)) = 0 :=
    MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ (M_120_no_mul_x_int n)
  rw [show (r • X n) = (r' * MonoidAlgebra.single (M_120.x n) (1 : ℚ) :
    MonoidAlgebra ℚ M_120) from rfl] at hr
  rw [hr] at hcoeff
  have : (X (n + 1) : MonoidAlgebra ℚ M_120).coeff (M_120.x (n + 1)) = 1 := by
    simp [X, MonoidAlgebra.coeff_single]
  rw [this] at hcoeff
  exact one_ne_zero hcoeff

/-- Every element of `L` already lies in one `R xₙ` — `L` is the union of the chain. -/
theorem exists_mem_span_singleton {w : R_120} (hw : w ∈ L) :
    ∃ n : ℤ, w ∈ Ideal.span ({X n} : Set R_120) := by
  have hmono : ∀ {m n : ℤ}, m ≤ n → X m ∈ Ideal.span ({X n} : Set R_120) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = n - k := ⟨(n - m).toNat, by omega⟩
    exact Submodule.mem_span_singleton.mpr ⟨Yk k, Yk_mul_X k n⟩
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, Submodule.mem_span_singleton_self _⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
      obtain ⟨nx, hnx⟩ := hx
      obtain ⟨ny, hny⟩ := hy
      refine ⟨max nx ny, Submodule.add_mem _ ?_ ?_⟩
      · exact Submodule.span_le.mpr (by
          simpa using hmono (le_max_left nx ny)) hnx
      · exact Submodule.span_le.mpr (by
          simpa using hmono (le_max_right nx ny)) hny
  | smul r x _ hx => obtain ⟨n, hn⟩ := hx; exact ⟨n, Submodule.smul_mem _ _ hn⟩

/-! ### `Hom_R(L, ℚ_aug)` is one-dimensional

The augmentation `aug_120 : ℚ[M] → ℚ` makes `ℚ` an `R`-module, and every additive
`aug`-semilinear functional `f` on `L` is `aug ⬝ f(x₀)`: every monomial of `L` is of the form
`m · xₐ`, `m` acts through `aug m = 1`, and `x_{a-1} = y · xₐ` makes `f` constant on the `xₐ`.
This is the finite-rank input that Cohn gets from Theorem 2.2.3 ("a right ℵ₀-fir has left
pan-ACC") — here it is proved by hand for `L`. -/
theorem key_functional (f : ↥L → ℚ)
    (hzero : f 0 = 0)
    (hadd : ∀ u v, f (u + v) = f u + f v)
    (hsmul : ∀ (r : R_120) v, f (r • v) = aug_120 r * f v) :
    ∀ (w : R_120) (hw : w ∈ L), f ⟨w, hw⟩ = aug_120 w * f (Xm 0) := by
  have hstep : ∀ a : ℤ, f (Xm (a - 1)) = f (Xm a) := by
    intro a
    have h : Xm (a - 1) = Yk 1 • Xm a := by rw [Yk_smul_Xm]; norm_num
    rw [h, hsmul, aug_Yk, one_mul]
  have hXa : ∀ a : ℤ, f (Xm a) = f (Xm 0) := by
    intro a
    induction a using Int.induction_on with
    | zero => rfl
    | succ k ih =>
        have h := hstep ((k : ℤ) + 1)
        rw [show ((k : ℤ) + 1 - 1) = (k : ℤ) by ring] at h
        rw [← h]; exact ih
    | pred k ih =>
        have h := hstep (-(k : ℤ))
        rw [h]; exact ih
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [show (⟨X a, Ideal.subset_span ⟨a, rfl⟩⟩ : ↥L) = Xm a from rfl,
        aug_X, one_mul]
      exact hXa a
  | zero => rw [show (⟨(0 : R_120), Submodule.zero_mem _⟩ :
      ↥L) = 0 from rfl, hzero, map_zero, zero_mul]
  | add x y hx hy ihx ihy =>
      rw [show (⟨x + y, Submodule.add_mem _ hx hy⟩ : ↥L)
        = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, hadd, ihx, ihy, map_add, add_mul]
  | smul r x hx ihx =>
      rw [show (⟨r • x, Submodule.smul_mem _ r hx⟩ : ↥L)
        = r • ⟨x, hx⟩ from rfl, hsmul, ihx, ← mul_assoc]
      congr 1
      rw [← map_mul]
      rfl

end R_120.P93

open R_120.P93 in
/-- **`RING_000120` is not a left free ideal ring** (`PROP_000093`, `left = FALSE`).

Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, end of §2.10, pp. 174–175
(DART `CITE_000386`): `kS` "is a right fir, but it is not a left fir, because the left `ACC₁`
does not hold in `R`: `Rx₀ ⊂ Rx₁ ⊂ Rx₂ ⊂ ⋯`".

The proof here is Cohn's Theorem 2.2.3 argument specialised by hand to this ring.  Let
`L = ⋃ₙ R xₙ`.  If every left ideal of `R` were free, `L` would have a basis `(bᵢ)`.  Composing
the basis coordinates with the augmentation gives `aug`-semilinear functionals `fᵢ` on `L` with
`fᵢ(bⱼ) = δᵢⱼ`; but by `key_functional` every such functional is `aug(·) · γᵢ`, so
`1 = aug(bᵢ)γᵢ` forces `γᵢ ≠ 0` while `0 = aug(bᵢ)γⱼ` for `i ≠ j` forces `γⱼ = 0`, contradicting
`1 = aug(bⱼ)γⱼ`.  Hence the basis is a singleton (or empty) and `L` is principal — but `L` is the
strictly increasing union `R x₀ ⊊ R x₁ ⊊ ⋯`, so `L ⊆ R xₙ` for some `n` while
`x_{n+1} ∈ L \ R xₙ`.

Only the "every left ideal is free" conjunct of `P_93.left` is refuted; `R_120` does have
`InvariantBasisNumber`. -/
@[dart_ring_property]
theorem not_P_93_left_R_120 : ¬ P_93.left R_120 := by
  rintro ⟨hfree, -⟩
  have hL : Module.Free R_120 ↥L := hfree L
  set ι := Module.Free.ChooseBasisIndex R_120 ↥L with hι
  set b : Module.Basis ι R_120 ↥L :=
    Module.Free.chooseBasis R_120 ↥L with hb
  -- The coordinate-composed-with-augmentation functionals.
  have key : ∀ (i : ι) (w : R_120) (hw : w ∈ L),
      aug_120 (b.repr ⟨w, hw⟩ i) = aug_120 w * aug_120 (b.repr (Xm 0) i) := by
    intro i
    refine key_functional (fun v => aug_120 (b.repr v i)) (by simp) (by intro u v; simp) ?_
    intro r v
    simp [Finsupp.smul_apply, smul_eq_mul]
  have hsub : Subsingleton ι := by
    refine ⟨fun i j => ?_⟩
    by_contra hij
    have hbi : ∀ k : ι, aug_120 (b.repr (b k) k) = 1 := by intro k; simp
    have hbij : aug_120 (b.repr (b i) j) = 0 := by
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij), map_zero]
    have hki := key i ((b i : ↥L) : R_120) (b i).property
    have hkj := key j ((b i : ↥L) : R_120) (b i).property
    rw [Subtype.eta, hbi i] at hki
    rw [Subtype.eta, hbij] at hkj
    have hne : aug_120 ((b i : ↥L) : R_120) ≠ 0 := by
      intro h; rw [h, zero_mul] at hki; exact one_ne_zero hki
    have hgj : aug_120 (b.repr (Xm 0) j) = 0 := by
      rcases mul_eq_zero.mp hkj.symm with h | h
      · exact absurd h hne
      · exact h
    have hkjj := key j ((b j : ↥L) : R_120) (b j).property
    rw [Subtype.eta, hbi j, hgj, mul_zero] at hkjj
    exact one_ne_zero hkjj
  -- A subsingleton basis makes `L` principal (or zero), contradicting the strict chain.
  rcases isEmpty_or_nonempty ι with he | hne
  · have hrepr : b.repr (Xm 0) = 0 := Finsupp.ext fun k => isEmptyElim k
    have : Xm 0 = 0 := by simpa using congrArg b.repr.symm hrepr
    exact X_ne_zero 0 (congrArg Subtype.val this)
  · obtain ⟨i⟩ := hne
    have : Unique ι := uniqueOfSubsingleton i
    obtain ⟨n, hn⟩ := exists_mem_span_singleton (b i).property
    have hle : ∀ x ∈ L, x ∈ Ideal.span ({X n} : Set R_120) := by
      intro x hx
      have hsum := b.sum_repr ⟨x, hx⟩
      rw [Finset.univ_unique] at hsum
      simp only [Finset.sum_singleton] at hsum
      have hx' : x = b.repr ⟨x, hx⟩ default • ((b i : ↥L) : R_120) := by
        have := congrArg (fun y : ↥L => (y : R_120)) hsum
        simpa [Subsingleton.elim (default : ι) i] using this.symm
      rw [hx']
      exact Submodule.smul_mem _ _ hn
    exact X_notMem_span n (hle _ (X_mem (n + 1)))

/-! ## Cohn's Theorem 2.10.3 applied to `M_120`

`M_120` is conical, rigid and satisfies right `ACC₁`, which is what Cohn checks on p. 175 from
the normal form `x_{i₁} ⋯ x_{i_r} yᵐ`.  All three come out of one computation of left
divisibility: `a` left-divides `b` exactly when `a.xs` is a prefix of `b.xs`, and, when the two
`x`-words agree, `a.ys ≤ b.ys`.  (Note that this is *not* a finite-height divisibility order —
the left divisors of `⟨l, m⟩` have order type `ω·|l| + (m+1)` — which is exactly why Cohn needs
the **transfinite** weak algorithm here.) -/

/-- Left divisibility in `M_120`, read off the normal form. -/
theorem M_120.left_dvd_iff (a b : M_120) :
    (∃ u : M_120, b = a * u) ↔ (a.xs <+: b.xs ∧ (a.xs = b.xs → a.ys ≤ b.ys)) := by
  constructor
  · rintro ⟨⟨lu, p⟩, rfl⟩
    obtain ⟨l, n⟩ := a
    cases lu with
    | nil =>
        rw [M_120.mul_nil]
        exact ⟨List.prefix_rfl, fun _ => Nat.le_add_right _ _⟩
    | cons j t =>
        rw [M_120.mul_cons]
        refine ⟨⟨(j - (n : ℤ)) :: t, rfl⟩, fun h => ?_⟩
        exact absurd (congrArg List.length h) (by simp)
  · rintro ⟨⟨wl, hw⟩, hys⟩
    obtain ⟨l, n⟩ := a
    obtain ⟨l', m⟩ := b
    simp only at hw hys ⊢
    cases wl with
    | nil =>
        rw [List.append_nil] at hw
        subst hw
        have hnm : n ≤ m := hys rfl
        exact ⟨⟨[], m - n⟩, by rw [M_120.mul_nil]; congr 1; omega⟩
    | cons c t =>
        refine ⟨⟨(c + (n : ℤ)) :: t, m⟩, ?_⟩
        rw [M_120.mul_cons, ← hw]
        simp

theorem M_120_isConicalMonoid : IsConicalMonoid M_120 := by
  rintro ⟨l, n⟩ ⟨l', m⟩ h
  rw [M_120.one_def] at h
  cases l' with
  | nil =>
      rw [M_120.mul_nil] at h
      obtain ⟨rfl, h2⟩ := M_120.mk.injEq .. ▸ h
      exact congrArg₂ M_120.mk rfl (by omega)
  | cons j t =>
      rw [M_120.mul_cons] at h
      have := congrArg List.length (congrArg M_120.xs h)
      simp at this

theorem M_120_isRigidMonoid : IsRigidMonoid M_120 where
  isCancelMul := inferInstance
  chain a b := by
    rintro ⟨s, t, hst⟩
    have ha : a.xs <+: (a * s).xs := ((M_120.left_dvd_iff a (a * s)).mp ⟨s, rfl⟩).1
    have hb : b.xs <+: (a * s).xs := by
      rw [hst]
      exact ((M_120.left_dvd_iff b (b * t)).mp ⟨t, rfl⟩).1
    rcases le_total a.xs.length b.xs.length with hlen | hlen
    · have hpre : a.xs <+: b.xs := List.prefix_of_prefix_length_le ha hb hlen
      rcases eq_or_ne a.xs b.xs with heq | hne
      · rcases le_total a.ys b.ys with hy | hy
        · exact Or.inr ((M_120.left_dvd_iff a b).mpr ⟨hpre, fun _ => hy⟩)
        · exact Or.inl ((M_120.left_dvd_iff b a).mpr ⟨heq ▸ List.prefix_rfl, fun _ => hy⟩)
      · exact Or.inr ((M_120.left_dvd_iff a b).mpr ⟨hpre, fun h => absurd h hne⟩)
    · have hpre : b.xs <+: a.xs := List.prefix_of_prefix_length_le hb ha hlen
      rcases eq_or_ne a.xs b.xs with heq | hne
      · rcases le_total a.ys b.ys with hy | hy
        · exact Or.inr ((M_120.left_dvd_iff a b).mpr ⟨heq ▸ List.prefix_rfl, fun _ => hy⟩)
        · exact Or.inl ((M_120.left_dvd_iff b a).mpr ⟨hpre, fun _ => hy⟩)
      · exact Or.inl ((M_120.left_dvd_iff b a).mpr ⟨hpre, fun h => absurd h.symm hne⟩)

theorem M_120_rightACC1 : MonoidRightACC1 M_120 := by
  have hmeasure : ∀ v u : M_120, ((∃ s : M_120, u = v * s) ∧ ¬ ∃ t : M_120, v = u * t) →
      (toLex (v.xs.length, v.ys) : ℕ ×ₗ ℕ) < toLex (u.xs.length, u.ys) := by
    rintro v u ⟨hdvd, hnot⟩
    obtain ⟨hpre, hys⟩ := (M_120.left_dvd_iff v u).mp hdvd
    rcases lt_or_eq_of_le (List.IsPrefix.length_le hpre) with hlt | hlen
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
    · have hxs : v.xs = u.xs := List.IsPrefix.eq_of_length hpre hlen
      have : v.ys ≤ u.ys := hys hxs
      rcases lt_or_eq_of_le this with hlt | heq
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by rw [hxs], hlt⟩)
      · exact absurd ⟨1, by
          have : v = u := by
            obtain ⟨lv, nv⟩ := v; obtain ⟨lu, nu⟩ := u
            exact congrArg₂ M_120.mk hxs heq
          rw [this, mul_one]⟩ hnot
  exact Subrelation.wf (fun {v u} h => hmeasure v u h)
    (InvImage.wf (fun v : M_120 => (toLex (v.xs.length, v.ys) : ℕ ×ₗ ℕ)) wellFounded_lt)

/-- **`RING_000120` is a right free ideal ring** (`PROP_000093`, `right = TRUE`).

This is Cohn's Theorem 2.10.3 (Cohn 2006 p. 174, DART `CITE_000386`) applied to `M_120`,
whose three hypotheses are verified just above.  The general theorem
(`P_93_right_monoidAlgebra`, `DartLean/Slop/FreeAlgebra/TransfiniteWeakAlgorithm.lean`) is proved, though
its weak-algorithm half is *not* proved by Cohn's own argument, which has a genuine gap; see the
section "Steps 9–10" of that file. -/
@[dart_ring_property]
theorem P_93_right_R_120 : P_93.right R_120 :=
  P_93_right_monoidAlgebra (k := ℚ) M_120_isConicalMonoid M_120_isRigidMonoid M_120_rightACC1

end DartLean
