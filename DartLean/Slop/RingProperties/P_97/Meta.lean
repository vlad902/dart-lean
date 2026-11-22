module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Products.PiChainConditions
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Radicals.Amitsur

@[expose] public section

namespace DartLean

universe u

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000097`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_97` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_97 : MP_7 P_97 := by
  dsimp [MP_7, P_97, RingProperty.left]
  intro R _ e he h f hf
  have hf' : ∀ i, (f i).val ∈ Ring.jacobson R := fun i =>
    mem_jacobson_of_corner_mem_jacobson he (hf i)
  obtain ⟨n, hn⟩ := h (fun i => (f i).val) hf'
  refine ⟨n, Subtype.ext ?_⟩
  rw [Corner.val_ofFn_succ_prod he f n, hn]
  rfl

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000097`).

Left T-nilpotence of `J(R)` passes to `J(eRe)` for an arbitrary idempotent: a sequence in `J(eRe)`
is a sequence in `J(R)` (`mem_corner_jacobson_iff`), some initial product of it vanishes in `R`,
and `Corner.val_ofFn_succ_prod` says the corner's product of a *nonempty* index range has that same
value.  This is literally the second half of `MP_7_P_82` (perfect rings), reused verbatim.
(The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_97 : MP_8 P_97 := MP_8_of_MP_7 MP_7_P_97

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART records `METAPROP_000006` false for `PROP_000097` but leaves `METAPROP_000005` unrecorded;
both are settled here. -/

/-- **Finite products — TRUE.**  A sequence in `J(∏ᵢRᵢ) = ∏ᵢJ(Rᵢ)` is a sequence in `J(Rᵢ)` in
every coordinate; each coordinate kills some initial product, and a vanishing initial product
stays vanishing when extended (`prod_ofFn_eq_zero_of_le`), so `sup ᵢ Nᵢ` works simultaneously.
This is the same argument as `P_82`'s T-nilpotence conjunct. -/
@[dart_metaproperty]
theorem MP_5_P_97 : MP_5.{u} P_97 := by
  classical
  dsimp [MP_5, P_97, RingProperty.left]
  intro ι _ _ R _ hR f hf
  cases nonempty_fintype ι
  have hfi : ∀ (i : ι) (k : ℕ), f k i ∈ Ring.jacobson (R i) := by
    intro i k
    have hk := hf k
    rw [PiIdeal.jacobson_pi] at hk
    exact (Ideal.mem_pi _ _).mp hk i
  have hex : ∀ i, ∃ n, (List.ofFn (fun k : Fin (n + 1) => f k i)).prod = 0 :=
    fun i => hR i (fun k => f k i) (hfi i)
  choose N hN using hex
  refine ⟨Finset.univ.sup N, funext fun i => ?_⟩
  rw [Pi.list_prod_apply, List.map_ofFn]
  have := prod_ofFn_eq_zero_of_le (fun k => f k i) (hN i) (Finset.univ.sup N)
    (Finset.le_sup (Finset.mem_univ i))
  simpa [Function.comp_def] using this

/-! ### Matrix rings and Morita invariance (`MP_2`/`MP_1`) — both **TRUE** -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000097`).

`J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`), so a sequence in `J(Mₙ(R))` is a sequence of
matrices with all entries in `J(R)`, and left T-nilpotence of an ideal passes to its matrix ideal
by König's lemma on the tree of nonzero path products
(`MatrixTNilpotent.tNilpotent_matrix`, `DartLean/Slop/Radicals/MatrixJacobson.lean`).  This is the
matrix half of the classical fact that left T-nilpotence of `J(R)` — the module-theoretic
content of Bass's Theorem P — is a Morita-invariant condition (Anderson–Fuller, *Rings and
Categories of Modules*, 2nd ed., §28). -/
@[dart_metaproperty]
theorem MP_2_P_97 : MP_2 P_97 := by
  dsimp [MP_2, P_97, RingProperty.left]
  intro R _ n hn h A hA
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine MatrixTNilpotent.tNilpotent_matrix h A fun i => ?_
  have := hA i
  rwa [ring_jacobson_matrix] at this

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000097`).

Free from `MP_2_P_97` and `MP_8_P_97` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_97 : MP_1 P_97 := MP_1_of_MP_2_and_MP_8 MP_2_P_97 MP_8_P_97

/-! ### Polynomial rings (`MP_12`) — **TRUE**, Amitsur + König

DART-unrecorded (`METAPROP_000012` has no record for `PROP_000097`);
**the wall recorded here was closed**.

`MP_12 P_97` needs two ingredients, both now formalized in `DartLean/Slop/Radicals/Amitsur.lean`:

* **Amitsur's theorem** (Lam, *A First Course in Noncommutative Rings*, 2nd ed., Theorem 5.10;
  Amitsur, *Radicals of polynomial rings*, Canad. J. Math. **8** (1956) 355–361), `J(R[X]) = N[X]`
  with `N = J(R[X]) ∩ R` nil; in particular **every coefficient of an element of `J(R[X])` lies in
  `J(R)`** (`Amitsur.coeff_mem_jacobson`).  Its hard half is the gradedness of `J(R[X])`
  (G. Bergman); see `P_6/Meta.lean`.
* **An ideal `N` is left T-nilpotent ⟹ so is `N[X]`** — by **König's lemma**
  (`Amitsur.tNilpotent_polynomial`).  Given a sequence `f₀, f₁, …` in `N[X]` with every partial
  product `f₀ ⋯ f_n ≠ 0`, build the tree whose nodes at level `n` are the words `(c₀, …, c_n)`
  with `cᵢ` a coefficient of `fᵢ` and `c₀ ⋯ c_n ≠ 0`.  Each `fᵢ` has finitely many nonzero
  coefficients, so the tree is finitely branching; it is nonempty at every level because a nonzero
  product of polynomials has a nonzero coefficient, which is a sum of such words
  (`Amitsur.exists_coeff_path`); and a nonzero word has nonzero prefixes.  The pigeonhole step is
  `MatrixTNilpotent.exists_forall_of_antitone`, shared with the matrix-ring `MP_2` proof; the
  branch is built by `Nat.rec` on `{x // PExt f k x}`.  An infinite branch is a sequence in `N`
  with no vanishing partial product, contradicting T-nilpotence of `N`. -/

/-- **Polynomial rings.**  `J(R)` left T-nilpotent `⟹` `J(R[X])` left T-nilpotent. -/
@[dart_metaproperty]
theorem MP_12_P_97 : MP_12 P_97 := by
  dsimp [MP_12, P_97, RingProperty.left]
  intro R _ h f hf
  exact Amitsur.tNilpotent_polynomial h f fun i n => Amitsur.coeff_mem_jacobson (hf i) n

/-! ### `MP_11` ("is local") is **TRUE** for `P_97` -/

section

/-- **`MP_11` ("is local") is TRUE for `P_97`.**  DART-unrecorded.  Let `(fᵢ)` be a sequence in
`J(R)` and `gₙ = f₀ ⋯ fₙ`.  At a maximal ideal `𝔪`, the images `fᵢ/1` lie in the maximal ideal
`J(R_𝔪)`, so some `gₙ/1 = 0`, i.e. `ann(gₙ) ⊄ 𝔪`.  The annihilators `ann(gₙ)` increase with `n`,
so their union is an ideal contained in no maximal ideal — it is `R`, and `1 ∈ ann(gₙ)` for some
`n` (a quasi-compactness argument on `Spec R`). -/
@[dart_metaproperty]
theorem MP_11_P_97 : MP_11.{u} P_97 := by
  intro R _ _ H f hf
  set g : ℕ → R := fun n => ∏ i : Fin (n + 1), f i with hg
  have hprod : ∀ n, (List.ofFn fun i : Fin (n + 1) => f i).prod = g n := fun n =>
    List.prod_ofFn
  simp only [hprod]
  let A : ℕ → Ideal R := fun n => Submodule.annihilator (Ideal.span {g n})
  have hA : ∀ n r, r ∈ A n ↔ r * g n = 0 := fun n r => by
    simp [A, smul_eq_mul]
  have hmono : Monotone A := monotone_nat_of_le_succ fun n r hr => by
    rw [hA] at hr ⊢
    have : g (n + 1) = g n * f (n + 1) := by
      simp only [hg]; rw [Fin.prod_univ_castSucc]; rfl
    rw [this, ← mul_assoc, hr, zero_mul]
  have htop : (⨆ n, A n) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨n, hn⟩ := H m (fun i => algebraMap R (Localization.AtPrime m) (f i)) fun i => by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m _).mpr
        (Ring.jacobson_le_of_isMaximal m (hf i))
    rw [List.prod_ofFn, ← map_prod] at hn
    obtain ⟨⟨t, ht⟩, htg⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ _).mp hn
    exact ht (hle (Ideal.mem_iSup_of_mem n ((hA n t).mpr htg)))
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed A hmono.directed_le).mp
    (htop ▸ Submodule.mem_top (x := (1 : R)))
  exact ⟨n, by simpa using (hA n 1).mp hn⟩

end

end DartLean
