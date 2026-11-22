module

public import DartLean.Slop.Rings.R_105.Def
public import DartLean.Slop.Products.UltraproductPIDUniversallyJapanese
public import DartLean.Slop.Rings.R_104.Properties
public import DartLean.Slop.FPF.PiPIDFPF

@[expose] public section

/-! # `R_105`: ring-property facts

Proofs of `P_m` facts about `R_105` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `PROP_000001` (commutative) holds for `RING_000105`: `Ẑ = ∏_p ℤ_p` is a product of the
commutative rings `ℤ_p`, and products are commutative coordinatewise. -/
@[dart_ring_property]
theorem P_1_R_105 : P_1 R_105 := by
  change IsMulCommutative R_105
  infer_instance

end

section

/-- `RING_000105` is semiregular: it is a product of the local rings `ℤ_p`; local rings are
semiperfect (`T_96`), hence semiregular (`T_102`), and semiregularity is closed under products
(`MP_6_P_50`). -/
@[dart_ring_property]
theorem P_50_R_105 : P_50 R_105 :=
  MP_6_P_50 (ι := Nat.Primes) (fun p => PadicInt (p : ℕ)) fun _ =>
    T_102 (T_96 (show IsLocalRing (PadicInt _) from inferInstance))

end

section

/-- **`RING_000105 = Ẑ = ∏_p ℤ_p` is left FPF** (`PROP_000079`): every `ℤ_p` is a DVR, hence a
PID, and a product of PIDs is FPF — every finitely generated faithful module even maps onto the
ring (`PiPIDFPF.P_79_left_pi`; Faith–Page's product theorem for commutative FPF rings). -/
@[dart_ring_property]
theorem P_79_left_R_105 : P_79.left R_105 :=
  PiPIDFPF.P_79_left_pi (A := fun p : Nat.Primes => PadicInt (p : ℕ))

/-- `R_105` is commutative, so it is right FPF as well. -/
@[dart_ring_property]
theorem P_79_right_R_105 : P_79.right R_105 :=
  RingProperty.right_of_isMulCommutative ⟨⟨mul_comm⟩⟩ P_79_left_R_105

end

section

namespace R_105

/-- A non-principal ultrafilter on the primes. -/
noncomputable def Uf : Ultrafilter Nat.Primes := Filter.hyperfilter Nat.Primes

theorem tail_mem_Uf (n : ℕ) : {p : Nat.Primes | n ≤ (p : ℕ)} ∈ Uf := by
  have hfin : ({p : Nat.Primes | (p : ℕ) < n}).Finite :=
    (Set.finite_Iio n).preimage Subtype.coe_injective.injOn
  have h := hfin.compl_mem_hyperfilter
  have he : ({p : Nat.Primes | (p : ℕ) < n}ᶜ) = {p : Nat.Primes | n ≤ (p : ℕ)} := by
    ext p; simp
  rwa [he] at h

end R_105

/-- **`RING_000105 = Ẑ = ∏_p ℤ_p` is not J-1** (`PROP_000141`).  For a non-principal ultrafilter
`𝒰` on the primes, the nil-germ prime `I_𝒰` is a regular point (field stalk), but every basic
open `D(f)` around it contains the prime `Q_f = {a | ∀ n, n·(v_p(f_p)+1) ≤ v_p(a_p) 𝒰-a.e.}`,
whose stalk is not Noetherian (`PiPrimeOrderJ1.not_isOpen_regularLocus` with `π_p = p`). -/
@[dart_ring_property]
theorem not_P_141_R_105 : ¬ P_141 R_105 := by
  rintro ⟨_, hopen⟩
  change IsOpen (regularLocus (∀ p : Nat.Primes, PadicInt (p : ℕ))) at hopen
  exact PiPrimeOrderJ1.not_isOpen_regularLocus (A := fun p : Nat.Primes => PadicInt (p : ℕ))
    (π := fun p => ((p : ℕ) : PadicInt (p : ℕ))) (𝒰 := R_105.Uf) (h := fun p => (p : ℕ))
    (fun _ => PadicInt.prime_p) (fun _ _ ha => FiniteMultiplicity.of_prime_left PadicInt.prime_p ha)
    R_105.tail_mem_Uf hopen

end

section

/-- **`RING_000105 = Ẑ = ∏_p ℤ_p` is not catenary** (`PROP_000131`).  For a non-principal
ultrafilter `𝒰` on the primes, the primes `Q_e = {a | ∀ n, n·e_p ≤ v_p(a_p) 𝒰-a.e.}` of the
ultraproduct valuation ring `∏_𝒰 ℤ_p` give `Q_h < Q_1` (`h_p = p`) with no saturated chain
between them: `Q_1` (the convex subgroup `ℤ ⊆ *ℤ`) has no lower cover above the nil-germ
(`PiValCat.not_isCatenaryOrder`). -/
@[dart_ring_property]
theorem not_P_131_R_105 : ¬ P_131 R_105 := by
  rintro ⟨_, hcat⟩
  change IsCatenaryOrder (PrimeSpectrum (∀ p : Nat.Primes, PadicInt (p : ℕ))) at hcat
  obtain ⟨p, q, hpq, h⟩ := PiValCat.not_isCatenaryOrder
    (A := fun p : Nat.Primes => PadicInt (p : ℕ))
    (π := fun p => ((p : ℕ) : PadicInt (p : ℕ))) (𝒰 := R_105.Uf) (h := fun p => (p : ℕ))
    (fun _ => PadicInt.prime_p) (fun _ _ ha => FiniteMultiplicity.of_prime_left PadicInt.prime_p ha)
    (fun _ a b => ValuationRing.dvd_total a b) R_105.tail_mem_Uf
  exact not_isCatenaryOrder_of_noCover hpq h hcat

end

section

/-- **`RING_000105 = Ẑ = ∏_p ℤ_p` is universally Japanese** (`PROP_000139`): a product of
characteristic-zero PIDs (`UltraN2.P_139_pi`).  Every prime contains the nil-germ of an
ultrafilter `𝒰`, and `∏_𝒰 ℤ_p` is an N-2 (Łoś) Bézout domain, hence universally Japanese by
Lyu's Theorem 4. -/
@[dart_ring_property]
theorem P_139_R_105 : P_139 R_105 :=
  UltraN2.P_139_pi (fun p : Nat.Primes => PadicInt (p : ℕ))

end

section

/-- **`RING_000105 = Ẑ = ∏_p ℤ_p` is J-0 (`PROP_000142`).**  J-0 passes to arbitrary products
(`MP_6_P_142`), and each `ℤ_p` is a DVR, hence a regular ring with regular locus everything. -/
@[dart_ring_property]
theorem P_142_R_105 : P_142 R_105 := by
  have : Nonempty Nat.Primes := ⟨⟨2, Nat.prime_two⟩⟩
  exact (MP_6_P_142 (fun p : Nat.Primes => PadicInt (p : ℕ)) fun _ =>
    P_142_left_of_isRegularRing _)

end

section

/-- `RING_000105` is left semi-Noetherian: it is a product of the Noetherian rings `ℤ_p`
(`T_562`), and semi-Noetherianity is closed under products (`MP_6_P_176`). -/
@[dart_ring_property]
theorem P_176_left_R_105 : P_176.left R_105 :=
  MP_6_P_176 (ι := Nat.Primes) (fun p => PadicInt (p : ℕ)) fun _ =>
    T_562 (show IsNoetherianRing (PadicInt _) from inferInstance)

end

end DartLean
