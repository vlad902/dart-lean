module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

universe u

@[dart_metaproperty]
theorem MP_4_P_45 : MP_4 P_45 := by
  dsimp [MP_4, P_45, RingProperty.left]
  intro R _ I hI h b
  obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective b
  obtain ⟨n, y, hn, hy⟩ := h a
  refine ⟨n, I.ringCon.mk' y, hn, ?_⟩
  have := congrArg I.ringCon.mk' hy
  simpa using this

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000045`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_45` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_45 : MP_7 P_45 := by
  dsimp [MP_7, P_45, RingProperty.left]
  intro R _ e he h q
  obtain ⟨n, y, hn, hy⟩ := h q.val
  have h1 : q.val ^ (n + 1) * e = q.val ^ (n + 1) := by
    rw [← Corner.coe_pow he q (n + 1) n.succ_pos]; exact Corner.coe_mul_e he _
  have h2 : q.val ^ n * e = q.val ^ n := by
    rw [← Corner.coe_pow he q n hn]; exact Corner.coe_mul_e he _
  refine ⟨n, Corner.embed he y, hn, Corner.val_inj he ?_⟩
  rw [Corner.coe_mul, Corner.coe_embed, Corner.coe_pow he q n hn,
    Corner.coe_pow he q (n + 1) n.succ_pos]
  calc q.val ^ n = q.val ^ n * e := h2.symm
    _ = q.val ^ (n + 1) * y * e := by rw [hy]
    _ = q.val ^ (n + 1) * (e * y * e) := by rw [← mul_assoc, ← mul_assoc, h1]

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000045`).

If `q.1 ^ n = q.1 ^ (n+1) * y` in `R`, then `e * y * e` works in the corner: powers of a corner
element are corner elements, so they absorb `e` on either side, and
`q.1 ^ (n+1) * (e * y * e) = (q.1 ^ (n+1) * y) * e = q.1 ^ n * e = q.1 ^ n`.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_45 : MP_8 P_45 := MP_8_of_MP_7 MP_7_P_45

/-- **The centre of a strongly π-regular ring is strongly π-regular.**  DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000045`).

Classical: U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209–232, Cor. 4.3(ii)
— "a semi-invariant subring of a π-regular ring is π-regular", where First's "π-regular" is the
*strong* notion (his footnote 2) and the centre `Z(R) = Cent_R(R)` is a semi-invariant subring by
his Prop. 3.1(b) (take the ambient ring `S = R` and `X = R`).

The Lean proof does not go through semi-invariance.  Iterating the witness (`pow_eq_pow_add_mul_pow`)
turns `zⁿ = zⁿ⁺¹y` into `zⁿ = z²ⁿyⁿ`, so for a **central** `z` the element `c = zⁿ` is von Neumann
regular with weak inverse `yⁿ` (`c yⁿ c = c c yⁿ = z²ⁿ yⁿ = c`, using centrality of `c` to move
`yⁿ` across).  `Center.exists_central_weakInverse`
(`DartLean/Slop/RingProperties/P_24/Center.lean`) upgrades that to a *central* weak inverse `v`,
and then `zⁿ = z²ⁿ v = zⁿ⁺¹ · (zⁿ⁻¹ v)` with `zⁿ⁻¹ v` central — exactly the strong π-regularity
witness `Z(R)` needs.  Note the hypothesis really is used: `ℤ` is commutative and not strongly
π-regular. -/
@[dart_metaproperty]
theorem MP_10_P_45 : MP_10 P_45 := by
  dsimp [MP_10, P_45, RingProperty.left]
  intro R _ h x
  obtain ⟨n, y, hn, hy⟩ := h (x : R)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ∀ g : R, g * ((x : R) ^ (m + 1)) = ((x : R) ^ (m + 1)) * g := fun g ↦
    Subring.mem_center_iff.mp (pow_mem x.property (m + 1)) g
  -- `zⁿ` is von Neumann regular, with weak inverse `yⁿ`.
  have key : (x : R) ^ (m + 1) = (x : R) ^ (m + 1 + (m + 1)) * y ^ (m + 1) :=
    P45.pow_eq_pow_add_mul_pow (x : R) y (m + 1) hy (m + 1)
  have hreg : (x : R) ^ (m + 1)
      = (x : R) ^ (m + 1) * y ^ (m + 1) * (x : R) ^ (m + 1) := by
    calc (x : R) ^ (m + 1) = (x : R) ^ (m + 1 + (m + 1)) * y ^ (m + 1) := key
      _ = (x : R) ^ (m + 1) * (x : R) ^ (m + 1) * y ^ (m + 1) := by rw [pow_add]
      _ = (x : R) ^ (m + 1) * ((x : R) ^ (m + 1) * y ^ (m + 1)) := by rw [mul_assoc]
      _ = (x : R) ^ (m + 1) * (y ^ (m + 1) * (x : R) ^ (m + 1)) := by
          rw [hc (y ^ (m + 1))]
      _ = (x : R) ^ (m + 1) * y ^ (m + 1) * (x : R) ^ (m + 1) := by rw [mul_assoc]
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hc hreg
  refine ⟨m + 1, x ^ m * v, hn, ?_⟩
  apply Subtype.ext
  push_cast
  calc (x : R) ^ (m + 1)
      = (x : R) ^ (m + 1) * (v : R) * (x : R) ^ (m + 1) := hv
    _ = (x : R) ^ (m + 1) * ((x : R) ^ (m + 1) * (v : R)) := by
        rw [mul_assoc, Subring.mem_center_iff.mp v.property ((x : R) ^ (m + 1))]
    _ = (x : R) ^ (m + 1 + 1) * ((x : R) ^ m * (v : R)) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
          show m + 1 + (m + 1) = m + 1 + 1 + m from by omega]

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000045`).

The "structure map is surjective" bridge, in its most direct instance: strong `π`-regularity *is* the hypothesis
`∀ s, ∃ m w, sᵐ = sᵐ⁺¹ w` of `surjective_algebraMap_localization_of_forall_pow_eq`, so
`algebraMap R (Localization S)` is **surjective** and `MP_9` collapses into `MP_4` — and strong
`π`-regularity is manifestly inherited by surjective images (push the witness through).
Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 3; Dischinger, C. R. Acad. Sci. Paris
**283** (1976) 571–573. -/
@[dart_metaproperty]
theorem MP_9_P_45 : MP_9 P_45 := by
  dsimp [MP_9, P_45, RingProperty.left]
  intro R _ S _ h
  have hsurj : Function.Surjective (algebraMap R (Localization S)) :=
    surjective_algebraMap_localization_of_forall_pow_eq S fun s => by
      obtain ⟨n, y, _, hy⟩ := h s
      exact ⟨n, y, hy⟩
  intro z
  obtain ⟨x, rfl⟩ := hsurj z
  obtain ⟨n, y, hn, hx⟩ := h x
  exact ⟨n, algebraMap R _ y, hn, by rw [← map_pow, hx, map_mul, map_pow]⟩

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART records `METAPROP_000006` false for `PROP_000045` but leaves `METAPROP_000005` unrecorded;
both are settled here. -/

/-- **The strong π-regularity exponent can always be raised**, keeping the same witness `y`:
`xⁿ = xⁿ⁺¹y` gives `xⁿ⁺¹ = x·xⁿ = x·xⁿ⁺¹y = xⁿ⁺²y`.  This upward closure is what makes `MP_5`
easy for `P_45` — unlike `P_46`, where the analogous statement is *false* (see the `MP_5`
discussion in `P_46`'s `Meta.lean`, which is why that cell is left open). -/
theorem P_45_pow_add {R : Type u} [Ring R] {x y : R} {n : ℕ} (h : x ^ n = x ^ (n + 1) * y) :
    ∀ k : ℕ, x ^ (n + k) = x ^ (n + k + 1) * y := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have e1 : x ^ (n + (k + 1)) = x * x ^ (n + k) := by
        rw [show n + (k + 1) = (n + k) + 1 from by omega]; exact pow_succ' x (n + k)
      have e2 : x ^ (n + (k + 1) + 1) = x * x ^ (n + k + 1) := by
        rw [show n + (k + 1) + 1 = (n + k + 1) + 1 from by omega]; exact pow_succ' x (n + k + 1)
      rw [e1, e2, ih, ← mul_assoc]

/-- **Finite products — TRUE.**  Each coordinate supplies an exponent `nᵢ` and a witness `yᵢ`;
because the exponent may be raised freely (`P_45_pow_add`), the single exponent `sup ᵢ nᵢ` works
in all coordinates simultaneously with the *same* witnesses. -/
@[dart_metaproperty]
theorem MP_5_P_45 : MP_5.{u} P_45 := by
  classical
  dsimp [MP_5, P_45, RingProperty.left]
  intro ι _ _ R _ hR x
  cases nonempty_fintype ι
  choose n y hn hxy using fun i => hR i (x i)
  refine ⟨Finset.univ.sup n, fun i => y i, ?_, funext fun i => ?_⟩
  · exact lt_of_lt_of_le (hn (Classical.arbitrary ι))
      (Finset.le_sup (Finset.mem_univ (Classical.arbitrary ι)))
  · have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
    have hstep := P_45_pow_add (hxy i) (Finset.univ.sup n - n i)
    rw [show n i + (Finset.univ.sup n - n i) = Finset.univ.sup n by omega] at hstep
    exact hstep

/-- **`MP_11` (locality) holds for `P_45`** (strongly π-regular), DART-unrecorded.
On a commutative ring, `xⁿ ∈ xⁿ⁺¹R` for some `n` is checked stalkwise: the ideal
`K = {a | ∃ n r, a xⁿ = xⁿ⁺¹ r}` meets the complement of every maximal ideal `𝔪` (clear
denominators in the stalk identity at `𝔪`), so `K = R`, and `1 ∈ K` is the claim. -/
@[dart_metaproperty]
theorem MP_11_P_45 : MP_11.{u} P_45 := by
  intro R _ _ H x
  let K : Ideal R :=
    { carrier := {a | ∃ (n : ℕ) (r : R), a * x ^ n = x ^ (n + 1) * r}
      add_mem' := by
        rintro a b ⟨n, r, hr⟩ ⟨m, s, hs⟩
        refine ⟨n + m, r + s, ?_⟩
        calc (a + b) * x ^ (n + m) = (a * x ^ n) * x ^ m + (b * x ^ m) * x ^ n := by ring
          _ = _ := by rw [hr, hs]; ring
      zero_mem' := ⟨0, 0, by simp⟩
      smul_mem' := by
        rintro c a ⟨n, r, hr⟩
        exact ⟨n, c * r, by
          change c * a * x ^ n = _
          rw [mul_assoc, hr]; ring⟩ }
  have hK : K = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal K hne
    obtain ⟨n, y, -, hy⟩ := H M (algebraMap R (Localization.AtPrime M) x)
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective M.primeCompl y
    have heq : algebraMap R (Localization.AtPrime M) (x ^ n * s) =
        algebraMap R (Localization.AtPrime M) (x ^ (n + 1) * r) := by
      rw [← hrs] at hy
      rw [map_mul, map_mul, map_pow, map_pow, hy, mul_assoc,
        IsLocalization.mk'_spec_mk]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M.primeCompl _).mp heq
    have hmem : (c : R) * s ∈ K := ⟨n, c * r, by
      calc (c : R) * s * x ^ n = c * (x ^ n * s) := by ring
        _ = c * (x ^ (n + 1) * r) := hc
        _ = _ := by ring⟩
    exact (M.primeCompl.mul_mem c.property s.property) (hKM hmem)
  obtain ⟨n, r, hr⟩ : (1 : R) ∈ K := hK ▸ Submodule.mem_top
  refine ⟨n + 1, r, n.succ_pos, ?_⟩
  rw [one_mul] at hr
  rw [pow_succ, hr]; ring

end DartLean
