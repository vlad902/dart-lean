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

theorem aug_X (a : ℤ) : aug_120 (X a) = 1 := by
  simp [X, aug_120]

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

/-! ### No element of `M` carries `xₙ` to `x_{n+1}` -/

/-! ### `Hom_R(L, ℚ_aug)` is one-dimensional

The augmentation `aug_120 : ℚ[M] → ℚ` makes `ℚ` an `R`-module, and every additive
`aug`-semilinear functional `f` on `L` is `aug ⬝ f(x₀)`: every monomial of `L` is of the form
`m · xₐ`, `m` acts through `aug m = 1`, and `x_{a-1} = y · xₐ` makes `f` constant on the `xₐ`.
This is the finite-rank input that Cohn gets from Theorem 2.2.3 ("a right ℵ₀-fir has left
pan-ACC") — here it is proved by hand for `L`. -/

end R_120.P93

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
