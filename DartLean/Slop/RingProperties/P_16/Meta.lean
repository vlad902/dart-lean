module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.RingProperties.P_75.Meta
public import DartLean.Slop.RingProperties.P_14.Meta
public import DartLean.Slop.Products.PiTwoSidedIdeal
public import DartLean.Slop.Radicals.MatrixPrimeIdeal
public import DartLean.Slop.RingTheorems.T_100058
public import DartLean.Slop.RingProperties.P_16.VonNeumannRegular

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_16` (fully semiprime)

DART records `MP_4` (quotient rings) — the only positive metaproperty fact for `PROP_000016`.

`P_16 R` already says "every proper two-sided ideal `I` of `R` has `P_11 (R ⧸ I.asIdeal)`" — so
`MP_4_P_16` (quotienting `R` by a fixed proper ideal `I` preserves `P_16`) is exactly the
correspondence theorem: a proper two-sided ideal `K` of `I.ringCon.Quotient` pulls back to a proper
two-sided ideal `I' ⊇ I` of `R` (`TwoSidedIdeal.comap_mk'_ne_top`, `DartLean/Slop/
QuotientCorrespondence.lean`), the outer hypothesis gives `P_11` of `R ⧸ I'.asIdeal`, and the
double-quotient `≅` single-quotient isomorphism (`TwoSidedIdeal.quotientQuotientEquiv`, same file)
transports this to `P_11` of the quotient we actually need. -/

/-- **Quotients of fully-semiprime rings are fully semiprime.** Pure isomorphism-theorem
bookkeeping via `DartLean/Slop/Framework/QuotientCorrespondence.lean`; no ring theory specific to
semiprimeness is needed beyond `P_11`'s own `well_defined`. -/
@[dart_metaproperty]
theorem MP_4_P_16 : MP_4 P_16 := by
  dsimp [MP_4, P_16]
  intro R _ I _ h K hK
  have hI' : TwoSidedIdeal.comap I.ringCon.mk' K ≠ ⊤ := TwoSidedIdeal.comap_mk'_ne_top hK
  exact P_11.well_defined (TwoSidedIdeal.quotientQuotientEquiv I K) (h _ hI')

/-! ### The centre (`MP_10`) -/

section Center

variable {R : Type u} [Ring R]

/-- `z²` is central when `z` is. -/
private theorem central_sq_comm (z : Subring.center R) (x : R) :
    x * ((z : R) * (z : R)) = (z : R) * (z : R) * x := by
  have hc : ∀ g : R, g * (z : R) = (z : R) * g := fun g => Subring.mem_center_iff.mp z.property g
  rw [← mul_assoc, hc, mul_assoc, hc, ← mul_assoc]

/-- For a central `z`, the set `z²R` is a two-sided ideal of `R`. -/
private def centralSqIdeal (z : Subring.center R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y : R | ∃ r : R, y = (z : R) * (z : R) * r} ⟨0, by simp⟩
    (by rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [mul_add]⟩)
    (by rintro x ⟨a, rfl⟩; exact ⟨-a, by rw [mul_neg]⟩)
    (by
      rintro x y ⟨b, rfl⟩
      refine ⟨x * b, ?_⟩
      calc x * ((z : R) * (z : R) * b)
          = (x * ((z : R) * (z : R))) * b := (mul_assoc x ((z : R) * (z : R)) b).symm
        _ = ((z : R) * (z : R) * x) * b := by rw [central_sq_comm]
        _ = (z : R) * (z : R) * (x * b) := mul_assoc _ _ _)
    (by rintro x y ⟨a, rfl⟩; exact ⟨a * y, mul_assoc _ _ _⟩)

private theorem mem_centralSqIdeal {z : Subring.center R} {y : R} :
    y ∈ centralSqIdeal z ↔ ∃ r : R, y = (z : R) * (z : R) * r :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- **Every central element of a fully semiprime ring is von Neumann regular.**  Apply the
hypothesis to the two-sided ideal `I = z²R`: if `I` is proper then `P_11 (R ⧸ I)` applies to `z`
(because `z r z = z² r ∈ I` for every `r`, by centrality), giving `z ∈ I`; and if `I = ⊤` then
`z ∈ I` anyway.  Either way `z = z² w = z * w * z`. -/
theorem isVonNeumannRegular_central_of_p16 (h : P_16 R) (c : R)
    (hc : ∀ g : R, g * c = c * g) : ∃ t : R, c = c * t * c := by
  have hcen : c ∈ Subring.center R := Subring.mem_center_iff.mpr hc
  set z : Subring.center R := ⟨c, hcen⟩ with hz
  have hmem : c ∈ centralSqIdeal z := by
    by_cases htop : centralSqIdeal z = ⊤
    · rw [htop]; exact TwoSidedIdeal.mem_top _
    · refine (semiprime_quotient_iff _).mp (h _ htop) c fun r => ?_
      refine mem_centralSqIdeal.mpr ⟨r, ?_⟩
      change c * r * c = c * c * r
      rw [mul_assoc, hc r, ← mul_assoc]
  obtain ⟨w, hw⟩ := mem_centralSqIdeal.mp hmem
  refine ⟨w, ?_⟩
  calc c = c * c * w := hw
    _ = c * (w * c) := by rw [mul_assoc, ← hc w]
    _ = c * w * c := (mul_assoc _ _ _).symm

end Center

/-- **The centre of a fully semiprime ring is fully semiprime.**  DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000016`).

Two steps, both elementary.

* **`P_16 R` makes every central element of `R` von Neumann regular**
  (`isVonNeumannRegular_central_of_p16`): "fully semiprime" is equivalent to "every proper
  two-sided ideal is idempotent", and for a *central* `z` the set `z²R` is already a two-sided
  ideal, to which the hypothesis applies directly.  Hence `Z(R)` is von Neumann regular, by the
  repo's `isVonNeumannRegular_center_of_forall_central` (`Slop/Regular/VonNeumannRegular.lean`),
  which turns a weak inverse in `R` of a central element into a **central** weak inverse.
* **A von Neumann regular ring is fully semiprime**: given a proper two-sided ideal `I` and an `a`
  with `a r a ∈ I` for all `r`, take `r` to be a weak inverse of `a`; then `a = a r a ∈ I`.  (For
  commutative rings the two conditions are in fact equivalent — "every ideal radical" ⟺ regular.)

Classical background: J. Lambek, *Lectures on Rings and Modules*, §4.3; the "fully semiprime ⟺ all
ideals idempotent" equivalence is standard. -/
@[dart_metaproperty]
theorem MP_10_P_16 : MP_10 P_16 := by
  dsimp [MP_10, RingProperty.left]
  intro R _ h
  have hZ : IsVonNeumannRegular (Subring.center R) :=
    isVonNeumannRegular_center_of_forall_central (isVonNeumannRegular_central_of_p16 h)
  intro I _
  rw [semiprime_quotient_iff]
  intro a ha
  obtain ⟨x, hx⟩ := hZ a
  simpa [← hx] using ha x

/-! ### Arbitrary idempotent corners (`MP_7`)

DART-unrecorded (`METAPROP_000007` has no record for `PROP_000016`).  **`MP_7 P_16` is true, and no fullness is needed.**

The engine is the two-sided ideal pushforward `Corner.push`/`Corner.mem_push_of_corner_mul`/
`Corner.mem_of_val_mem_push`/`Corner.push_ne_top` (`DartLean/Slop/Matrix/CornerMorita.lean`'s
`TwoSidedIdeals` section — fullness-free, shared with `P_34`/`P_178`). This is the exact corner
analogue of the `MP_4` argument at the top of this file, and it works verbatim for `P_17` (fully
prime), see `MP_7_P_17`. The degenerate case `e = 0` is harmless: the corner is then the zero
ring, whose only two-sided ideal is `⊤`, so the predicate is vacuous.

Classical background: J. Lambek, *Lectures on Rings and Modules*, §4.3; full semiprimeness is
"every two-sided ideal is semiprime", and the ideal lattices of `R` and `eRe` are related by the
adjoint pair `J ↦ push J`, `I ↦ e I e`, which is all this argument uses. -/

/-- **`MP_7` for `P_16` (fully semiprime), for an *arbitrary* idempotent.** DART records nothing
for `METAPROP_000007`/`PROP_000016`; this is the
stronger, fullness-free statement, so `MP_8_P_16` follows for free.

Given a proper two-sided ideal `J` of `eRe` and `a ∈ eRe` with `a (eRe) a ⊆ J`, push `J` forward
to the proper two-sided ideal `push J` of `R` (`Corner.push`); then `a R a ⊆ push J` by
`Corner.mem_push_of_corner_mul`, so `P_16 R` gives `a ∈ push J`, and
`Corner.mem_of_val_mem_push` brings that back down to `a ∈ J`. -/
@[dart_metaproperty]
theorem MP_7_P_16 : MP_7 P_16 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e idem hR J hJ
  rw [semiprime_quotient_iff]
  intro a ha
  refine Corner.mem_of_val_mem_push idem ?_
  refine (semiprime_quotient_iff _).mp (hR _ (Corner.push_ne_top idem hJ)) a.val ?_
  exact fun r => Corner.mem_push_of_corner_mul idem ha r

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_16` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_16 : MP_8 P_16 := MP_8_of_MP_7 MP_7_P_16

/-! ### Localizations (`MP_9`) -/

/-- **The commutative shadow of "fully semiprime" is "von Neumann regular".**  One direction:
every element of a commutative ring is central, so `isVonNeumannRegular_central_of_p16` applies to
all of them. -/
theorem isVonNeumannRegular_of_p16 {R : Type u} [CommRing R] (h : P_16 R) :
    IsVonNeumannRegular R :=
  fun c => isVonNeumannRegular_central_of_p16 h c (fun g => mul_comm g c)

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000016`).

The "commutative shadow" test composed with the "structure map is surjective" bridge:

* On a *commutative* ring `P_16` says exactly that every element is von Neumann regular
  (`isVonNeumannRegular_of_p16` / `DartLean.P_16_of_vonNeumannRegular`) — the classical "every ideal is
  radical ⟺ zero-dimensional reduced ⟺ regular" equivalence, here in a one-line elementwise form
  because `z²R` is already an ideal when `z` is central.
* A localization of a commutative von Neumann regular ring is a **surjective image** of it
  (`surjective_algebraMap_localization_of_isVonNeumannRegular`, `P_14/Meta.lean`: if `s = s x s`
  then `x s = 1` once `s` is inverted), and regularity passes to surjective images.

So `MP_9 P_16` collapses into `MP_4 P_16`, exactly as it does for `P_12`/`P_13`/`P_14`.
Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 1; Lambek, *Lectures on Rings and Modules*,
§4.3. -/
@[dart_metaproperty]
theorem MP_9_P_16 : MP_9 P_16 := by
  dsimp [MP_9, RingProperty.left]
  intro R _ S _ h
  have hreg := isVonNeumannRegular_of_p16 h
  refine DartLean.P_16_of_vonNeumannRegular fun z => ?_
  obtain ⟨r, rfl⟩ := surjective_algebraMap_localization_of_isVonNeumannRegular hreg S z
  obtain ⟨y, hy⟩ := hreg r
  exact ⟨algebraMap R (Localization S) y, by rw [← map_mul, ← map_mul, ← hy]⟩

universe u

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE** (`not_MP_6_P_16`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000016`). -/

/-- **A finite product of fully semiprime rings is fully semiprime.**

Read `P_16` through `semiprime_quotient_iff`: it says *every* two-sided ideal `I` is semiprime in
the elementwise sense `(∀ r, a·r·a ∈ I) → a ∈ I` (the properness hypothesis `I ≠ ⊤` is vacuous —
for `I = ⊤` the conclusion is free — and is indeed not used below).

The proof runs coordinatewise in one direction and reassembles in the other:

* feeding the hypothesis `r := Pi.single i rᵢ` isolates `aᵢ · rᵢ · aᵢ` in coordinate `i`, so
  `aᵢ · Rᵢ · aᵢ ⊆ proj I i`, the `i`-th coordinate image of `I`
  (`PiTwoSidedIdeal.proj`, a two-sided ideal of `Rᵢ` for **any** index type).  Semiprimeness of
  `proj I i` — supplied by `P_16 (R i)` when it is proper, and trivial when it is `⊤` — gives
  `aᵢ ∈ proj I i`, again for any index type;
* the reassembly `(∀ i, aᵢ ∈ proj I i) → a ∈ I` is `PiTwoSidedIdeal.mem_of_forall_mem_proj`, and
  **this is where `Finite ι` enters**: `a = ∑ᵢ (Pi.single i 1) · y⁽ⁱ⁾` is a finite sum. -/
@[dart_metaproperty]
theorem MP_5_P_16 : MP_5.{u} P_16 := by
  classical
  dsimp [MP_5, P_16, RingProperty.left]
  intro ι _ _ R _ h I _
  refine (semiprime_quotient_iff I).mpr ?_
  intro a ha
  refine PiTwoSidedIdeal.mem_of_forall_mem_proj fun i => ?_
  by_cases hproj : PiTwoSidedIdeal.proj I i = ⊤
  · rw [hproj]
    exact TwoSidedIdeal.mem_top _
  · refine (semiprime_quotient_iff _).mp (h i _ hproj) (a i) fun r => ?_
    have hmem := PiTwoSidedIdeal.mem_proj_of_mem (ha (Pi.single i r)) i
    have hcoord : (a * Pi.single i r * a) i = a i * r * a i := by simp
    rwa [hcoord] at hmem

/-! ### Arbitrary products (`MP_6`) — **REFUTED** (`not_MP_6_P_16`, `P_16/MetaRefutations.lean`)

The `MP_5` proof above breaks in exactly one place: `PiTwoSidedIdeal.mem_of_forall_mem_proj` needs
`Finite ι`.  For an infinite index type a two-sided ideal of `∏ᵢRᵢ` is not determined by its
coordinate images.

**The reduction.**  `P_16` is equivalent to *fully idempotent* (`I² = I` for every two-sided
ideal), and elementwise to `∀ a, a ∈ ⟨a R a⟩`, i.e. `a = ∑_{k < n} u_k · a · r_k · a · v_k` for
some finite `n` (`p16_iff_forall_sandwichLen`; the `n`-term form is `SandwichLen a n`).
`MP_6_P_16_iff_uniformSandwichBound` below shows

  `MP_6 P_16  ↔  ∃ N, every fully semiprime ring satisfies `SandwichLen a N` for every `a``

(`←`: coordinatewise choice + reassembly; `→`: diagonalize a family `Rₙ ∋ aₙ` with
`¬ SandwichLen aₙ n` into `∏ₙRₙ`).  So one fully idempotent ring with unbounded sandwich length
refutes the cell.

**The witness.**  `B((t)) = HahnSeries ℤ B` for `B` a simple locally matricial `ℚ`-algebra with a
"reservoir/tower" Bratteli diagram (`DartLean/Slop/Rings/R_100255/BratteliTowers.lean`).  It is simple
(`isSimpleRing_hahnSeries`), hence fully semiprime (`P_16_of_isSimpleRing`), and the level series
`a = ∑ᵢ q_{j₀+i} tⁱ` of orthogonal idempotents `q_j ∈ B` has `¬ SandwichLen a N`
(`R_100255.exists_not_sandwichLen`).  The lower bound is a valuation analogue of a
Banach-algebra estimate (`DartLean/Slop/Rings/R_100255/SandwichNormLowerBound.lean`): from an `N`-term
decomposition, the low-order parts of the sandwiches are negligible, so `q_J` becomes a sum of
`2N` terms `α · (q_{j₀} + ⋯ + q_{J-1}) · β` (`not_sandwich_levelSeries`,
`DartLean/Slop/Valuation/HahnSandwich.lean`); truncating to a finite level of the tower
(`exists_level_ge_mem_nTermSpan`, `DartLean/Slop/Rings/R_100255/HahnTruncation.lean`) and counting ranks over
`ℚ((t))` (`DartLean/Slop/Matrix/HahnMatrixRank.lean`) contradicts `R_100255.rank_certificate`,
which makes `q_J` much larger than any fixed multiple of the tail in tower `J`.  The underlying
obstruction is comparison failure across infinitely many traces: no single trace can do it, since
the traces of the `q_j` are summable.

**Literature.**  Y. C. Jeon, N. K. Kim & Y. Lee, *On fully idempotent rings*, Bull. Korean Math.
Soc. **47** (2010) 715–726, **Proposition 3.2(1)** asserts `MP_6 P_16`.  Its proof asserts
`∏ᵢ(RᵢaᵢRᵢ)² = (RaR)²`, which is false as a set equality, and `not_MP_6_P_16` shows the
proposition itself is false.

**Families that cannot be witnesses** (all have bounded sandwich length): von Neumann regular rings
(`N = 1`, `sandwichLen_one_of_isVonNeumannRegular`); Weyl algebras `Aₙ(k)`, char `0` (`N ≤ 2`,
J. T. Stafford, *Module structure of Weyl algebras*, J. London Math. Soc. (2) **18** (1978)
429–442, Cor. 3.2(b)); simple left Noetherian rings (`N ≤ Kdim R + udim R`, J. T. Stafford,
*Stable structure of noncommutative Noetherian rings II*, J. Algebra **52** (1978), Thm 5.5).
That is why the witness is a non-Noetherian, non-regular simple ring. -/

section Sandwich

variable {R : Type u} [Ring R]

/-- **`SandwichLen a n`**: the element `a` is a sum of `n` *sandwiches* `u · a · r · a · v`.

This is the elementwise, arity-explicit reading of `a ∈ ⟨a R a⟩ = (RaR)²`.  Because the empty
family is allowed and `u = 0` contributes nothing, `SandwichLen a n` really means "at most `n`
summands are needed" (`SandwichLen.mono`). -/
def SandwichLen (a : R) (n : ℕ) : Prop :=
  ∃ u r v : Fin n → R, a = ∑ k, u k * a * r k * a * v k

/-- The two-sided ideal `⟨a R a⟩` generated by the sandwiches, given elementwise as the set of
*finite* sandwich sums — the number of summands is exactly the datum `MP_6` needs to control. -/
def sandwichIdeal (a : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {z : R | ∃ (n : ℕ) (u r v : Fin n → R), z = ∑ k, u k * a * r k * a * v k}
    ⟨0, 0, 0, 0, by simp⟩
    (by
      rintro _ _ ⟨m, u₁, r₁, v₁, rfl⟩ ⟨n, u₂, r₂, v₂, rfl⟩
      exact ⟨m + n, Fin.append u₁ u₂, Fin.append r₁ r₂, Fin.append v₁ v₂, by
        rw [Fin.sum_univ_add]; simp⟩)
    (by
      rintro _ ⟨n, u, r, v, rfl⟩
      exact ⟨n, -u, r, v, by simp⟩)
    (by
      rintro x _ ⟨n, u, r, v, rfl⟩
      exact ⟨n, fun k => x * u k, r, v, by rw [Finset.mul_sum]; simp [mul_assoc]⟩)
    (by
      rintro _ y ⟨n, u, r, v, rfl⟩
      exact ⟨n, u, r, fun k => v k * y, by rw [Finset.sum_mul]; simp [mul_assoc]⟩)

theorem mem_sandwichIdeal {a z : R} :
    z ∈ sandwichIdeal a ↔ ∃ (n : ℕ) (u r v : Fin n → R), z = ∑ k, u k * a * r k * a * v k :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- Every sandwich `a * r * a` lies in `sandwichIdeal a` — the one-term case. -/
theorem mul_mem_sandwichIdeal (a r : R) : a * r * a ∈ sandwichIdeal a :=
  mem_sandwichIdeal.mpr ⟨1, 1, fun _ => r, 1, by simp⟩

/-- `sandwichIdeal a` is the *smallest* two-sided ideal containing `a R a`: an `n`-term sandwich
sum of `a` lies in any two-sided ideal that swallows every `a * r * a`. -/
theorem mem_of_sandwichLen {I : TwoSidedIdeal R} {a : R} (ha : ∀ r : R, a * r * a ∈ I) {n : ℕ}
    (h : SandwichLen a n) : a ∈ I := by
  obtain ⟨u, r, v, hsum⟩ := h
  rw [hsum]
  refine sum_mem fun k _ => ?_
  have : u k * a * r k * a * v k = u k * (a * r k * a) * v k := by simp [mul_assoc]
  rw [this]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (ha (r k)))

/-- Padding with zero summands. -/
theorem SandwichLen.mono {a : R} {n m : ℕ} (h : SandwichLen a n) (hnm : n ≤ m) :
    SandwichLen a m := by
  obtain ⟨u, r, v, hsum⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact ⟨Fin.append u 0, Fin.append r 0, Fin.append v 0, by
    rw [Fin.sum_univ_add]; simpa using hsum⟩

/-- **A von Neumann regular element needs one summand**: `a = 1 · a · x · a · 1`.  This is the
uniform bound `N = 1` that makes every product of regular rings fully semiprime. -/
theorem sandwichLen_one_of_isVonNeumannRegular {a : R} (h : ∃ x : R, a = a * x * a) :
    SandwichLen a 1 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨1, fun _ => x, 1, by simpa using hx⟩

/-- **The elementwise form of `P_16`.**  A ring is fully semiprime exactly when every element is
*some* finite sandwich sum of itself — Courter's "fully idempotent" criterion `a ∈ (RaR)²`
(Jeon–Kim–Lee, *On fully idempotent rings*, Lemma 1.2(5)), with the arity made explicit.

`→` applies the hypothesis to `sandwichIdeal a` (the `⊤` case is free, since `a ∈ ⊤` already
unfolds to a sandwich sum); `←` is `mem_of_sandwichLen`. -/
theorem p16_iff_forall_sandwichLen : P_16 R ↔ ∀ a : R, ∃ n : ℕ, SandwichLen a n := by
  constructor
  · intro h a
    have hmem : a ∈ sandwichIdeal a := by
      by_cases htop : sandwichIdeal a = ⊤
      · rw [htop]; exact TwoSidedIdeal.mem_top _
      · exact (semiprime_quotient_iff _).mp (h _ htop) a (mul_mem_sandwichIdeal a)
    obtain ⟨n, u, r, v, hsum⟩ := mem_sandwichIdeal.mp hmem
    exact ⟨n, u, r, v, hsum⟩
  · intro h I _
    refine (semiprime_quotient_iff I).mpr fun a ha => ?_
    obtain ⟨n, hn⟩ := h a
    exact mem_of_sandwichLen ha hn

end Sandwich

/-- Coordinatewise reading of a sandwich sum in a product ring. -/
theorem SandwichLen.apply {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)] {a : ∀ i, R i} {n : ℕ}
    (h : SandwichLen a n) (i : ι) : SandwichLen (a i) n := by
  obtain ⟨u, r, v, hsum⟩ := h
  refine ⟨fun k => u k i, fun k => r k i, fun k => v k i, ?_⟩
  have := congrFun hsum i
  simpa using this

/-- **The absolute constant that `MP_6 P_16` is asking for**: one `N` that works for *every*
fully semiprime ring and *every* element of it. -/
def UniformSandwichBound (N : ℕ) : Prop :=
  ∀ (S : Type u) (inst : Ring S), @P_16 S inst → ∀ a : S, @SandwichLen S inst a N

/-- **`MP_6 P_16` ⟺ an absolute bound on the number of sandwich summands.**

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000016`).  This equivalence
removes all product/ideal bookkeeping from the cell; `not_MP_6_P_16` refutes the right side.

* `←` : given the bound `N`, choose an `N`-term sandwich witness for `aᵢ` in each coordinate
  (`p16_iff_forall_sandwichLen` is not even needed — the bound is applied directly), transpose the
  three families of coefficients into `∏ᵢRᵢ`, and conclude with `mem_of_sandwichLen`.
* `→` : contrapositive/diagonal.  If no `N` works, pick for each `n` a fully semiprime `Rₙ` and
  `aₙ ∈ Rₙ` with `¬ SandwichLen aₙ n`; then `MP_6` would make `∏ₙRₙ` fully semiprime, so the
  diagonal element `(aₙ)ₙ` would be a sandwich sum of some fixed length `n₀`
  (`p16_iff_forall_sandwichLen`), and reading off coordinate `n₀` (`SandwichLen.apply`)
  contradicts the choice of `a_{n₀}`.

Both directions are constant-free, so the cell is now exactly the ring-theoretic question stated
in the section docstring above. -/
theorem MP_6_P_16_iff_uniformSandwichBound :
    MP_6.{u} P_16 ↔ ∃ N : ℕ, UniformSandwichBound.{u} N := by
  constructor
  · intro hMP
    by_contra hcon
    simp only [UniformSandwichBound, not_exists, not_forall] at hcon
    choose S inst hP a ha using hcon
    classical
    let T : ULift.{u} ℕ → Type u := fun i => S i.down
    let instT : ∀ i, Ring (T i) := fun i => inst i.down
    have hfam : ∀ i, P_16.left (T i) := fun i => hP i.down
    have hprod : P_16 (∀ i, T i) := hMP T hfam
    obtain ⟨n₀, hn₀⟩ := p16_iff_forall_sandwichLen.mp hprod (fun i => a i.down)
    exact ha n₀ (hn₀.apply (ULift.up n₀))
  · rintro ⟨N, hN⟩
    dsimp [MP_6, P_16, RingProperty.left]
    intro ι _ R _ hR I hI
    refine (semiprime_quotient_iff I).mpr fun a ha => ?_
    have hco : ∀ i, SandwichLen (a i) N := fun i => hN (R i) _ (hR i) (a i)
    choose u r v hu using hco
    refine mem_of_sandwichLen ha (n := N)
      ⟨fun k i => u i k, fun k i => r i k, fun k i => v i k, ?_⟩
    funext i
    simpa using hu i

/-! ### Matrix rings (`MP_2`) and Morita invariance (`MP_1`) -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000016`).

Two classical inputs, both packaged away from quotient rings:

* the two-sided ideal lattices of `R` and `Mₙ(R)` are order-isomorphic via `I ↦ Mₙ(I)`
  (Mathlib's `TwoSidedIdeal.orderIsoMatrix`; here `MatrixPrimeIdeal.exists_eq_matrix`), so *every*
  proper ideal of `Mₙ(R)` is `Mₙ(I)` for a proper `I` of `R`;
* `Mₙ(I)` is semiprime whenever `I` is (`MatrixPrimeIdeal.semiprime_matrix`, Lam, *A First Course
  in Noncommutative Rings*, GTM 131, §10; McConnell–Robson, *Noncommutative Noetherian Rings*,
  §1.3): sandwiching the matrix unit `x·E_{j i}` reads off `A i j * x * A i j ∈ I` directly.

`semiprime_quotient_iff` (`P_16/Def.lean`) converts between `P_11` of the quotient and the
elementwise ideal-membership form used above, in both rings. -/
@[dart_metaproperty]
theorem MP_2_P_16 : MP_2 P_16 := by
  dsimp [MP_2, P_16, RingProperty.left]
  intro R _ m hm hR J hJ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨I, rfl, hprop⟩ := MatrixPrimeIdeal.exists_eq_matrix J
  refine (semiprime_quotient_iff _).mpr fun A hA ↦ ?_
  exact MatrixPrimeIdeal.semiprime_matrix I
    ((semiprime_quotient_iff I).mp (hR I (hprop hJ))) A hA

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000016`).

Free from `MP_2_P_16` and `MP_8_P_16` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`.  Conceptually this is the ideal-lattice invariance of Morita equivalence — being
fully semiprime is a condition on the two-sided ideal lattice together with the multiplication,
and both survive. -/
@[dart_metaproperty]
theorem MP_1_P_16 : MP_1 P_16 := MP_1_of_MP_2_and_MP_8 MP_2_P_16 MP_8_P_16

/-! ### `MP_13` (adic completion) is **TRUE** for `P_16` -/

/-- A commutative fully semiprime ring is von Neumann regular: `A ⧸ (x²)` is semiprime, and
`x` is killed by every `x · r · x`, so `x ∈ (x²)`. -/
theorem vnr_of_P_16_comm {A : Type*} [CommRing A] (h : P_16.left A) :
    ∀ x : A, ∃ y, x = x * y * x := by
  intro x
  by_cases htop : Ideal.span {x ^ 2} = ⊤
  · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    exact ⟨y * x, by linear_combination (-x) * hy⟩
  · have hT : (Ideal.span {x ^ 2}).toTwoSided ≠ ⊤ := fun h' => htop (by
      rw [← Ideal.asIdeal_toTwoSided (Ideal.span {x ^ 2}), h']
      ext; simp)
    have hs := h _ hT
    have hx : Ideal.Quotient.mk (Ideal.span {x ^ 2}).toTwoSided.asIdeal x = 0 := by
      refine hs _ fun r => ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.asIdeal_toTwoSided]
      have : x * r * x = r * x ^ 2 := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.asIdeal_toTwoSided] at hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨y, by linear_combination -hy⟩

/-- **`MP_13` is TRUE for `P_16` (fully semiprime).**  DART-unrecorded.  On a commutative ring
`P_16` is von Neumann regularity (`vnr_of_P_16_comm`), so every ideal is idempotent and the
completion is `R ⧸ I`, which is fully semiprime (`MP_4_P_16`).
See `AdicCompletionEngines.MP_13_of_MP_4_of_vnr`. -/
theorem mul_self_eq_of_P_16 {A : Type*} [Ring A] (h : P_16.left A) (I : Ideal A)
    [I.IsTwoSided] (hI : I ≠ ⊤) : I * I = I := by
  refine le_antisymm Ideal.mul_le_right fun a ha => ?_
  have hK : (I * I).toTwoSided ≠ ⊤ := fun h' => hI (eq_top_iff.mpr (by
    have : (I * I) = ⊤ := by rw [← Ideal.asIdeal_toTwoSided (I * I), h']; ext; simp
    rw [← this]; exact Ideal.mul_le_right))
  have hmem := (semiprime_quotient_iff _).mp (h _ hK) a fun r => by
    rw [← TwoSidedIdeal.mem_asIdeal, Ideal.asIdeal_toTwoSided, mul_assoc]
    exact Ideal.mul_mem_mul ha (I.mul_mem_left r ha)
  rwa [← TwoSidedIdeal.mem_asIdeal, Ideal.asIdeal_toTwoSided] at hmem

/-- **`MP_13` is TRUE for `P_16` (fully semiprime).**  DART-unrecorded.  Every two-sided ideal
is idempotent (`mul_self_eq_of_P_16`: `R ⧸ I²` is semiprime and `I` has square zero there), so the
completion is `R ⧸ I` (`MP_13_of_MP_4_of_mul_self`), again fully semiprime (`MP_4_P_16`). -/
@[dart_metaproperty]
theorem MP_13_P_16 : MP_13 P_16 :=
  DartLean.MP_13_of_MP_4_of_mul_self MP_4_P_16 fun hA I _ hI => mul_self_eq_of_P_16 hA I hI


/-! ### `MP_11` (locality) is **TRUE** for `P_16` -/

/-- **`MP_11` is TRUE for `P_16` (fully semiprime).**  DART-unrecorded.  On commutative rings
`P_16` is von Neumann regularity (`vnr_of_P_16_comm` one way, `T_100058` the other), and von
Neumann regularity is local (`MP_11_P_14`). -/
@[dart_metaproperty]
theorem MP_11_P_16 : MP_11 P_16 := by
  intro R _ _ H
  have hR : P_14.left R := MP_11_P_14 fun 𝔭 _ => vnr_of_P_16_comm (H 𝔭)
  exact T_100058 hR

end DartLean
