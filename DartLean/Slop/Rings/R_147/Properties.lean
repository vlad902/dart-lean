module

public import DartLean.Slop.Rings.R_147.Def
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.Rings.R_145.Properties
public import DartLean.Slop.RingProperties.P_142.Meta
public import DartLean.Slop.Valuation.FGCProd
public import DartLean.Slop.Rings.R_145.P_generated
public import DartLean.Slop.Completion.LinearCompactProd
public import DartLean.Slop.Rings.R_145.LinearCompact
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Products.PiFactor
public import DartLean.Slop.RingTheorems.T_100360
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.Slop.Rings.R_145.P_87

@[expose] public section

/-! # `R_147`: ring-property facts

Proofs of `P_m` facts about `R_147` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

section

/-!
### A product of two nontrivial rings has no smallest prime

`not_exists_min_prime_prod`: for nontrivial commutative rings `A`, `B` there is **no** prime
ideal of `A × B` contained in every prime ideal of `A × B`.  Indeed `(1,0)·(0,1) = 0` lies in
any such `P`, so one of the two orthogonal idempotents lies in `P`, hence in the prime
`𝔞 × B` (resp. `A × 𝔟`) for a maximal ideal `𝔞` of `A` (resp. `𝔟` of `B`) — forcing `1 ∈ 𝔞`.

This kills, for any product ring, the "unique minimal prime contained in every prime" clause
shared by DART's `PROP_000167` (torch) and `PROP_000175` (`?`-ring).
-/

namespace DartLean

/-- **A product of two nontrivial commutative rings has no prime contained in every prime.** -/
theorem not_exists_min_prime_prod {A B : Type*} [CommRing A] [CommRing B]
    [Nontrivial A] [Nontrivial B] :
    ¬ ∃ P : Ideal (A × B), P.IsPrime ∧ ∀ Q : Ideal (A × B), Q.IsPrime → P ≤ Q := by
  rintro ⟨P, hP, hmin⟩
  obtain ⟨a, ha⟩ := Ideal.exists_maximal A
  obtain ⟨b, hb⟩ := Ideal.exists_maximal B
  have ha' : a.IsPrime := ha.isPrime
  have hb' : b.IsPrime := hb.isPrime
  have hQ1 : (Ideal.comap (RingHom.fst A B) a).IsPrime := Ideal.comap_isPrime _ _
  have hQ2 : (Ideal.comap (RingHom.snd A B) b).IsPrime := Ideal.comap_isPrime _ _
  have hzero : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by
    simp [Prod.ext_iff]
  rcases hP.mem_or_mem (hzero ▸ P.zero_mem) with h | h
  · have : (1 : A) ∈ a := hmin _ hQ1 h
    exact ha.ne_top (Ideal.eq_top_of_isUnit_mem a this isUnit_one)
  · have : (1 : B) ∈ b := hmin _ hQ2 h
    exact hb.ne_top (Ideal.eq_top_of_isUnit_mem b this isUnit_one)

end DartLean

end

namespace DartLean

section

variable {prm : R_147.Param}

/-- `RING_000147` is commutative (`PROP_000001`). -/
@[dart_ring_property]
theorem P_1_R_147 (prm : R_147.Param) : P_1 (R_147 prm) := by
  dsimp [P_1, R_147]
  infer_instance

end

section

variable {prm : R_147.Param}

/-! ### `RING_000147` (the square of a torch ring) is semilocal

DART's reason: "square of a semilocal ring".  `R_147 = R_145 × R_145`, and
`(A × B) ⧸ J ≅ (A ⧸ J A) × (B ⧸ J B)` is a finite product of Artinian rings
(`SemilocalRefute.P_24_prod`).

Depends, through `R_145`, on `F144_isAlgClosed` — proved in
`DartLean/Slop/Valuation/HahnAlgClosed.lean`. -/

/-- `PROP_000024` (semilocal) holds for `RING_000147`. -/
@[dart_ring_property]
theorem P_24_R_147 (prm : R_147.Param) : P_24 (R_147 prm) := by
  change P_24 (R_145 prm × (R_145 prm))
  exact SemilocalRefute.P_24_prod (P_24_R_145 prm) (P_24_R_145 prm)

end

section

variable {prm : R_147.Param}

/-- **`RING_000147 = R_145 × R_145` is left coherent (`PROP_000087`, DART side `2`)**: `R_145` is,
and the property is stable under finite products (`MP_5_P_87`). -/
@[dart_ring_property]
theorem P_87_left_R_147 (prm : R_147.Param) : P_87.left (R_147 prm) :=
  RingProperty.left_prod_of_MP_5 MP_5_P_87 (P_87_left_R_145 prm) (P_87_left_R_145 prm)

end

section

variable {prm : R_147.Param}

/-- In a product `A × B`, an atom of the ideal lattice comes from an atom of `Ideal A` or of
`Ideal B`. -/
theorem exists_isAtom_of_isAtom_prod {A B : Type*} [Ring A] [Ring B] {I : Ideal (A × B)}
    (hI : IsAtom I) : (∃ J : Ideal A, IsAtom J) ∨ ∃ J : Ideal B, IsAtom J := by
  set e := Ideal.idealProdEquiv (R := A) (S := B)
  have he : IsAtom (e I) := (OrderIso.isAtom_iff e I).mpr hI
  obtain ⟨⟨I₁, I₂⟩, hp⟩ : ∃ p, e I = p := ⟨_, rfl⟩
  rw [hp] at he
  by_cases h₁ : I₁ = ⊥
  · subst h₁
    right
    refine ⟨I₂, fun h₂ => he.1 (by rw [h₂]; rfl), fun J hJ => ?_⟩
    have := he.2 (⊥, J) (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, hJ⟩))
    exact congrArg Prod.snd this
  · left
    refine ⟨I₁, h₁, fun J hJ => ?_⟩
    have hlt : ((I₁, ⊥) : Ideal A × Ideal B) ≤ (I₁, I₂) :=
      Prod.mk_le_mk.mpr ⟨le_rfl, bot_le⟩
    have heq : ((I₁, ⊥) : Ideal A × Ideal B) = (I₁, I₂) := by
      rcases eq_or_lt_of_le hlt with h | h
      · exact h
      · exact absurd (congrArg Prod.fst (he.2 _ h)) h₁
    have := he.2 (J, ⊥) (heq ▸ Prod.lt_iff.mpr (Or.inl ⟨hJ, le_rfl⟩))
    exact congrArg Prod.fst this

/-- **`RING_000147 = R_145 × R_145` has zero (left) socle** (`PROP_000100`, DART side `2`): an
atom of `Ideal (R_145 × R_145)` would yield an atom of `Ideal R_145`, and there is none
(`R_145.not_isAtom`). -/
@[dart_ring_property]
theorem not_P_100_left_R_147 (prm : R_147.Param) : ¬ P_100.left (R_147 prm) := by
  intro h
  apply h
  change Ring.socle (R_145 prm × (R_145 prm)) = ⊥
  rw [socle_eq_sSup_atoms]
  have : {p : Ideal (R_145 prm × (R_145 prm)) | IsAtom p} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => by
      rcases exists_isAtom_of_isAtom_prod hp with ⟨J, hJ⟩ | ⟨J, hJ⟩
      · exact R_145.not_isAtom J hJ
      · exact R_145.not_isAtom J hJ
  rw [this, sSup_empty]

end

section

variable {prm : R_147.Param}

/-- **`RING_000147 = R_145 × R_145` is universally Japanese (`PROP_000139`)**: `R_145` is,
and the property is stable under finite products (`MP_5_P_139`). -/
@[dart_ring_property]
theorem P_139_R_147 (prm : R_147.Param) : P_139 (R_147 prm) :=
  RingProperty.left_prod_of_MP_5 MP_5_P_139 (P_139_R_145 prm) (P_139_R_145 prm)

end

section

variable {prm : R_147.Param}

/-- **`RING_000147 = R_145 × R_145` is J-0 (`PROP_000142`)**: `R_145` is,
and the property is stable under finite products (`MP_5_P_142`). -/
@[dart_ring_property]
theorem P_142_R_147 (prm : R_147.Param) : P_142 (R_147 prm) :=
  RingProperty.left_prod_of_MP_5 MP_5_P_142 (P_142_R_145 prm) (P_142_R_145 prm)

end

section

variable {prm : R_147.Param}

/-- `RING_000147 = R_145 × R_145` is **not a torch ring** (`PROP_000167 = false`): clause (2)
of `Torch.IsTorch` asks for a prime contained in every prime, and a product of two nontrivial
rings has none. -/
@[dart_ring_property]
theorem not_P_167_R_147 (prm : R_147.Param) : ¬ P_167 (R_147 prm) := by
  intro h
  obtain ⟨_, _, hex, _⟩ := h
  obtain ⟨P, hPprime, hPmin, _⟩ := hex
  exact not_exists_min_prime_prod (A := R_145 prm) (B := R_145 prm) ⟨P, hPprime, hPmin⟩

end

noncomputable section

variable {prm : R_147.Param}

/-- `RING_000147 × PROP_000168`: **the square of a torch ring is FGC.**

DART's recorded reason verbatim: *"FGC is stable under finite products"* — the general theorem is
`IsFGCRing.prod` (`DartLean/Slop/Valuation/FGCProd.lean`), and the parent fact is
`P_168_R_145`.

`F144_isAlgClosed` is proved in `DartLean/Slop/Valuation/HahnAlgClosed.lean`. -/
@[dart_ring_property]
theorem P_168_R_147 (prm : R_147.Param) : P_168 (R_147 prm) := by
  obtain ⟨hc, h⟩ := P_168_R_145 prm
  exact ⟨CommMagma.to_isCommutative, IsFGCRing.prod h h⟩

end

noncomputable section

variable {prm : R_147.Param}

/-- `RING_000147 × PROP_000170 = false`: the square of a torch ring is **not linearly compact**.

This is DART's own two-step reason, *"the ring it is a square of is not linearly compact, and
l.c. is inherited by [direct factors]"*: `IsLinearlyCompact.of_prodRing_left` (Zelinsky Prop. 2
for the projection `R_145 × R_145 ↠ R_145`) reduces to `R_145_not_isLinearlyCompact`, which in
turn reduces along `R_145 ↠ R_144` to the fact that a linearly compact commutative domain is
local while `R_144` has two maximal ideals. -/
@[dart_ring_property]
theorem not_P_170_left_R_147 (prm : R_147.Param) : ¬ P_170.left (R_147 prm) := fun h =>
  R_145_not_isLinearlyCompact (IsLinearlyCompact.of_prodRing_left h)

@[dart_ring_property]
theorem not_P_170_right_R_147 (prm : R_147.Param) : ¬ P_170.right (R_147 prm) := fun h =>
  not_P_170_left_R_147 prm ((RingProperty.left_iff_right_of_isMulCommutative (P := P_170)
    CommMagma.to_isCommutative).mpr h)

end

section

variable {prm : R_147.Param}

/-- `RING_000147 = R_145 × R_145` is **not a `?`-ring** (`PROP_000175 = false`): a product of two
nontrivial rings has no prime ideal contained in every prime ideal, which is clause (2) of
`PROP_000175`. -/
@[dart_ring_property]
theorem not_P_175_R_147 (prm : R_147.Param) : ¬ P_175 (R_147 prm) := by
  intro h
  obtain ⟨_, _, hex, _⟩ := h
  obtain ⟨P, _, hPprime, hPmin, _⟩ := hex
  exact not_exists_min_prime_prod (A := R_145 prm) (B := R_145 prm) ⟨P, hPprime, hPmin⟩

end

section

variable {prm : R_147.Param}

/-- **`RING_000147 = R_145 × R_145` is not left semi-Noetherian** (`PROP_000176`, DART side `2`):
`R_145` is a ?-ring (`P_175_R_145`), hence not semi-Noetherian (`T_100360`), and semi-Noetherian
passes to corner rings (`MP_7_P_176`), in particular to the factor `R_145` of the product. -/
@[dart_ring_property]
theorem not_P_176_left_R_147 (prm : R_147.Param) : ¬ P_176.left (R_147 prm) := by
  intro h
  have hpi : P_176.left (∀ i, ringPairFam (R_145 prm) (R_145 prm) i) :=
    P_176.well_defined (RingEquiv.piFinTwo (ringPairFam (R_145 prm) (R_145 prm))).symm h
  exact (T_100360 (P_175_R_145 prm)).1 (PiFactor.left_factor_of_MP_7 _ MP_7_P_176 0 hpi)

end

end DartLean
